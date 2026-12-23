package verifier

import (
	"bytes"
	"go/ast"
	"go/constant"
	"go/printer"
	"go/token"
	"go/types"
	"slices"
	"sort"
	"strings"

	"github.com/cheetahbyte/proof/internal/loader"
	"github.com/cheetahbyte/proof/internal/smt"
)

// MutantStatus says whether the proofs noticed a planted bug.
type MutantStatus int

const (
	MutantCaught       MutantStatus = iota
	MutantMissed                    // every proof still passes
	MutantInconclusive              // the solver gave up or the change is not supported
	MutantHarmless                  // proven to behave exactly like the original
)

// Mutant is one bug planted in production code reached by a proof.
type Mutant struct {
	Pos        token.Position
	Func       string
	From, To   string
	Status     MutantStatus
	CaughtBy   string      // proof that failed
	Difference *Difference // for missed bugs, an input that shows the change, if one was found

	decl  *ast.FuncDecl
	apply func() (undo func())
}

// MutationReport is the outcome of Mutate for one package.
type MutationReport struct {
	Baseline []*ProofResult // proofs on the unchanged code
	Mutants  []*Mutant      // empty if a baseline proof does not pass
}

// Mutate plants small bugs one at a time and checks whether some proof fails.
// It edits the loaded syntax tree in place and restores it; files are not touched.
func (v *Verifier) Mutate(pkg *loader.LoadedPackage, filter func(string) bool) *MutationReport {
	report := &MutationReport{Baseline: v.VerifyPackage(pkg, filter)}
	proofs := make(map[string]*ast.FuncDecl)
	for _, fn := range pkg.Proofs {
		proofs[fn.Name.Name] = fn
	}
	var decls []*ast.FuncDecl
	for _, res := range report.Baseline {
		if !res.Passed {
			return report
		}
		for decl := range res.reached {
			file := pkg.Fset.Position(decl.Pos()).Filename
			if !strings.HasSuffix(file, "_test.go") && !slices.Contains(decls, decl) {
				decls = append(decls, decl)
			}
		}
	}
	sort.Slice(decls, func(i, j int) bool { return decls[i].Pos() < decls[j].Pos() })
	fastest := slices.Clone(report.Baseline)
	sort.SliceStable(fastest, func(i, j int) bool { return fastest[i].Duration < fastest[j].Duration })

	for _, decl := range decls {
		m := &mutator{pkg: pkg, decl: decl}
		ast.Inspect(decl.Body, m.visit)
		for _, mut := range m.mutants {
			v.runMutant(pkg, mut, fastest, proofs)
			if mut.Status == MutantMissed {
				var harmless bool
				if mut.Difference, harmless = v.compare(pkg, mut); harmless {
					mut.Status = MutantHarmless
				}
			}
			report.Mutants = append(report.Mutants, mut)
		}
	}
	return report
}

func (v *Verifier) runMutant(pkg *loader.LoadedPackage, mut *Mutant, baseline []*ProofResult, proofs map[string]*ast.FuncDecl) {
	defer mut.apply()()
	mut.Status = MutantMissed
	for _, base := range baseline {
		if !base.reached[mut.decl] {
			continue
		}
		res := v.VerifyFunc(pkg, proofs[base.Name])
		switch {
		case res.Passed:
		case res.refuted():
			mut.Status, mut.CaughtBy = MutantCaught, res.Name
			return
		default:
			mut.Status = MutantInconclusive
		}
	}
}

// refuted reports a definite failure, as opposed to an error or a solver timeout.
func (r *ProofResult) refuted() bool {
	if r.Err != nil {
		return false
	}
	return r.Vacuous || slices.ContainsFunc(r.Outcomes, func(o CheckOutcome) bool {
		return !o.Passed && o.Status != smt.StatusUnknown
	})
}

type mutator struct {
	pkg     *loader.LoadedPackage
	decl    *ast.FuncDecl
	mutants []*Mutant
}

func (m *mutator) source(n ast.Node) string {
	var buf bytes.Buffer
	if err := printer.Fprint(&buf, m.pkg.Fset, n); err != nil {
		return ""
	}
	return strings.Join(strings.Fields(buf.String()), " ")
}

func (m *mutator) add(n ast.Node, from, to string, apply func() func()) {
	m.mutants = append(m.mutants, &Mutant{
		Pos: m.pkg.Fset.Position(n.Pos()), Func: m.decl.Name.Name,
		From: from, To: to, decl: m.decl, apply: apply,
	})
}

// swap plants a bug by overwriting one field of the syntax tree.
func swap[T any](p *T, val T) func() func() {
	return func() func() {
		old := *p
		*p = val
		return func() { *p = old }
	}
}

// setConst makes the verifier see e as a constant.
func (m *mutator) setConst(e ast.Expr, val constant.Value) func() func() {
	return func() func() {
		old := m.pkg.Info.Types[e]
		tv := old
		tv.Value = val
		m.pkg.Info.Types[e] = tv
		return func() { m.pkg.Info.Types[e] = old }
	}
}

var opMutations = map[token.Token]token.Token{
	token.LSS: token.LEQ, token.LEQ: token.LSS, token.GTR: token.GEQ, token.GEQ: token.GTR,
	token.EQL: token.NEQ, token.NEQ: token.EQL, token.LAND: token.LOR, token.LOR: token.LAND,
	token.ADD: token.SUB, token.SUB: token.ADD, token.MUL: token.ADD,
	token.ADD_ASSIGN: token.SUB_ASSIGN, token.SUB_ASSIGN: token.ADD_ASSIGN,
	token.INC: token.DEC, token.DEC: token.INC,
}

func (m *mutator) visit(n ast.Node) bool {
	info := m.pkg.Info
	if e, ok := n.(ast.Expr); ok && info.Types[e].Value != nil {
		return false // evaluated at compile time, so changes inside have no effect
	}
	switch n := n.(type) {
	case *ast.FuncLit:
		return false

	case *ast.BinaryExpr:
		m.mutateBinary(n)

	case *ast.UnaryExpr:
		if n.Op == token.NOT {
			m.add(n, m.source(n), m.source(n.X), swap(&n.Op, token.ADD)) // the verifier treats unary + as identity
		}

	case *ast.IfStmt:
		m.never(n.Cond, "if ")

	case *ast.SwitchStmt:
		if n.Tag == nil {
			for _, s := range n.Body.List {
				for _, cond := range s.(*ast.CaseClause).List {
					m.never(cond, "case ")
				}
			}
		}

	case *ast.BlockStmt:
		m.removeStmts(n.List)
	case *ast.CaseClause:
		m.removeStmts(n.Body)

	case *ast.AssignStmt:
		if op, ok := opMutations[n.Tok]; ok {
			from := m.source(n)
			m.add(n, from, strings.Replace(from, n.Tok.String(), op.String(), 1), swap(&n.Tok, op))
		}
	case *ast.IncDecStmt:
		from, op := m.source(n), opMutations[n.Tok]
		m.add(n, from, m.source(n.X)+op.String(), swap(&n.Tok, op))

	case *ast.ReturnStmt:
		m.mutateReturn(n)

	case *ast.CompositeLit:
		m.mutateFields(n)

	case *ast.Ident:
		m.swapSentinel(n)
	}
	return true
}

func (m *mutator) never(cond ast.Expr, prefix string) {
	if m.pkg.Info.Types[cond].Value == nil {
		m.add(cond, prefix+m.source(cond), prefix+"false", m.setConst(cond, constant.MakeBool(false)))
	}
}

func (m *mutator) mutateBinary(n *ast.BinaryExpr) {
	op, ok := opMutations[n.Op]
	operand := m.pkg.Info.Types[n.X].Type
	if isStringType(operand) && n.Op != token.EQL && n.Op != token.NEQ || !ok {
		return
	}
	x, y := m.source(n.X), m.source(n.Y)
	from := x + " " + n.Op.String() + " " + y
	m.add(n, from, x+" "+op.String()+" "+y, swap(&n.Op, op))

	// Changing the operator moves a constant bound one way; also move it the other way.
	delta := int64(0)
	switch n.Op {
	case token.LSS, token.GEQ:
		delta = -1
	case token.GTR, token.LEQ:
		delta = 1
	}
	tv := m.pkg.Info.Types[n.Y]
	sort, isInt := machineSort(operand)
	if delta == 0 || tv.Value == nil || !isInt {
		return
	}
	val := constant.BinaryOp(constant.ToInt(tv.Value), token.ADD, constant.MakeInt64(delta))
	if k, exact := constant.Int64Val(val); !exact || !sort.Fits(k) {
		return
	}
	suffix := "+1"
	if delta < 0 {
		suffix = "-1"
	}
	m.add(n, from, x+" "+n.Op.String()+" "+y+suffix, m.setConst(n.Y, val))
}

func (m *mutator) removeStmts(list []ast.Stmt) {
	for i, s := range list {
		switch s := s.(type) {
		case *ast.AssignStmt:
			if s.Tok == token.DEFINE {
				continue
			}
			if id, ok := s.Lhs[0].(*ast.Ident); ok && id.Name == "_" {
				continue
			}
		case *ast.IncDecStmt, *ast.ExprStmt:
		default:
			continue
		}
		m.add(s, m.source(s), "(removed)", swap[ast.Stmt](&list[i], &ast.EmptyStmt{Semicolon: s.Pos()}))
	}
}

func (m *mutator) mutateReturn(n *ast.ReturnStmt) {
	results := m.pkg.Info.Defs[m.decl.Name].Type().(*types.Signature).Results()
	if len(n.Results) != results.Len() {
		return
	}
	for i, r := range n.Results {
		tv := m.pkg.Info.Types[r]
		switch {
		case isErrorType(results.At(i).Type()) && !tv.IsNil():
			with := slices.Clone(n.Results)
			with[i] = &ast.Ident{NamePos: r.Pos(), Name: "nil"}
			m.add(n, m.source(n), m.source(&ast.ReturnStmt{Results: with}), swap(&n.Results, with))
		case tv.Value != nil && tv.Value.Kind() == constant.Bool:
			flipped := constant.MakeBool(!constant.BoolVal(tv.Value))
			m.add(r, "return "+m.source(r), "return "+flipped.String(), m.setConst(r, flipped))
		}
	}
}

func (m *mutator) mutateFields(n *ast.CompositeLit) {
	if _, ok := m.pkg.Info.Types[n].Type.Underlying().(*types.Struct); !ok {
		return
	}
	for i, elt := range n.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			continue
		}
		tv := m.pkg.Info.Types[kv.Value]
		if tv.Value == nil {
			without := slices.Delete(slices.Clone(n.Elts), i, i+1)
			m.add(kv, m.source(kv), m.source(kv.Key)+" not set", swap(&n.Elts, without))
			if b, ok := tv.Type.Underlying().(*types.Basic); ok && b.Info()&types.IsBoolean != 0 {
				m.add(kv, m.source(kv), m.source(kv.Key)+": true", m.setConst(kv.Value, constant.MakeBool(true)))
			}
		}
	}
}

// swapSentinel replaces a package-level error with another one from its package.
func (m *mutator) swapSentinel(id *ast.Ident) {
	obj, ok := m.pkg.Info.Uses[id].(*types.Var)
	if !ok || m.pkg.Globals[obj] == nil || !isErrorType(obj.Type()) {
		return
	}
	var others []*types.Var
	for v := range m.pkg.Globals {
		if v != obj && v.Pkg() == obj.Pkg() && isErrorType(v.Type()) && !m.pkg.Mutated[v] && v.Name() != "_" {
			others = append(others, v)
		}
	}
	if len(others) == 0 {
		return
	}
	sort.Slice(others, func(i, j int) bool { return others[i].Pos() < others[j].Pos() })
	other := others[0]
	for _, v := range others {
		if v.Pos() > obj.Pos() {
			other = v
			break
		}
	}
	m.add(id, obj.Name(), other.Name(), func() func() {
		m.pkg.Info.Uses[id] = other
		return func() { m.pkg.Info.Uses[id] = obj }
	})
}
