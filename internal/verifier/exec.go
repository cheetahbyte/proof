package verifier

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/constant"
	"go/printer"
	"go/token"
	"go/types"
	"maps"
	"math/big"
	"reflect"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/cheetahbyte/proof/internal/loader"
	"github.com/cheetahbyte/proof/internal/smt"
)

// Verifier symbolically executes Proof* functions and checks obligations with Z3.
type Verifier struct {
	cfg    Config
	solver *smt.Solver
}

// New creates a new Verifier with the given configuration.
func New(cfg Config) *Verifier {
	cfg.defaults()
	return &Verifier{
		cfg:    cfg,
		solver: smt.NewSolver(cfg.SolverBinary, cfg.Timeout),
	}
}

// VerifyPackage verifies all Proof* functions in pkg matching filter (if non-empty).
func (v *Verifier) VerifyPackage(pkg *loader.LoadedPackage, filter func(name string) bool) []*ProofResult {
	var results []*ProofResult
	for _, fn := range pkg.Proofs {
		if filter != nil && !filter(fn.Name.Name) {
			continue
		}
		results = append(results, v.VerifyFunc(pkg, fn))
	}
	return results
}

// VerifyFunc verifies a single Proof* function declaration.
func (v *Verifier) VerifyFunc(pkg *loader.LoadedPackage, fn *ast.FuncDecl) *ProofResult {
	start := time.Now()
	res := &ProofResult{
		Package: pkg.Name,
		Name:    fn.Name.Name,
		Pos:     pkg.Fset.Position(fn.Pos()),
		Passed:  true,
		reached: make(map[*ast.FuncDecl]bool),
	}

	ctx := v.newCtx(pkg)
	ctx.reached = res.reached

	st := newState()
	// Allocate fresh symbolic inputs for every parameter of Proof*.
	if fn.Type.Params != nil {
		for _, field := range fn.Type.Params.List {
			if len(field.Names) == 0 {
				continue
			}
			for _, ident := range field.Names {
				obj, ok := pkg.Info.Defs[ident].(*types.Var)
				if !ok {
					continue
				}
				val, err := ctx.freshSymbolic(ident.Name, ident.Name, obj.Type())
				if err != nil {
					res.Passed = false
					res.Err = fmt.Errorf("parameter %s: %w", ident.Name, err)
					res.Duration = time.Since(start)
					return res
				}
				ctx.bind(st, obj, val)
			}
		}
	}

	// Register covers up front so that one no path ever reaches still fails.
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok {
			if callee, _ := ctx.resolveCallee(call.Fun); isPrimitive(callee) && callee.Name() == "Cover" {
				ctx.addObligation(OblCover, call.Pos(), ctx.nodeSource(call.Args[0]), smt.BoolConst(false))
			}
		}
		return true
	})

	finalStates, err := ctx.execBlock(fn.Body, []*state{st})
	if err != nil {
		res.Passed = false
		res.Err = err
		res.Duration = time.Since(start)
		return res
	}

	fail := func(err error) *ProofResult {
		res.Passed = false
		res.Err = err
		res.Duration = time.Since(start)
		return res
	}

	ctx.describeStrings()
	checks := make([]*smt.CheckResult, len(ctx.obligations))
	errs := make([]error, len(ctx.obligations))
	var wg sync.WaitGroup
	for i, ob := range ctx.obligations {
		wg.Add(1)
		go func() {
			defer wg.Done()
			checks[i], errs[i] = ctx.checkSat(smt.Or(ob.Cases...))
		}()
	}
	wg.Wait()

	for i, ob := range ctx.obligations {
		chk := checks[i]
		if errs[i] != nil {
			return fail(errs[i])
		}
		want := smt.StatusUnsat
		if ob.Kind == OblCover {
			res.Covers++
			want = smt.StatusSat
		} else {
			res.Assertions++
		}
		outcome := CheckOutcome{Obligation: ob, Status: chk.Status, Passed: chk.Status == want}
		if chk.Status == smt.StatusSat {
			outcome.Counterexample = chk.Model
		}
		if v.cfg.DumpSMT {
			outcome.SMTScript = chk.Script
		}
		res.Passed = res.Passed && outcome.Passed
		res.Outcomes = append(res.Outcomes, outcome)
	}

	// If everything held but no input reaches the end, the proof says nothing.
	if res.Passed {
		var ends []smt.Expr
		for _, s := range finalStates {
			ends = append(ends, s.pc)
		}
		chk, err := ctx.checkSat(smt.Or(ends...))
		if err != nil {
			return fail(err)
		}
		if chk.Status == smt.StatusUnsat {
			res.Vacuous = true
			res.Passed = false
		}
	}

	res.Duration = time.Since(start)
	return res
}

const (
	maxCallDepth = 32
	maxPaths     = 1 << 12
)

type oblKey struct {
	kind ObligationKind
	pos  token.Pos
	msg  string
}

type execCtx struct {
	v                *Verifier
	pkg              *loader.LoadedPackage
	decls            []smt.Decl
	assumptions      []smt.Expr // facts about inputs, asserted in every query
	obligations      []Obligation
	oblIdx           map[oblKey]int
	used             map[string]int
	shared           map[string]string // term -> defined name
	callStack        []*ast.FuncDecl
	sentinels        map[*types.Var]Value
	lastError        int
	wraps            []wrapped
	strs             stringModel
	reached          map[*ast.FuncDecl]bool
	created          []createdError
	times            map[string]bool // names of time inputs
	nondeterministic bool            // used Any, Assume or time.Now, so two runs are not comparable
}

func (v *Verifier) newCtx(pkg *loader.LoadedPackage) *execCtx {
	return &execCtx{
		v:         v,
		pkg:       pkg,
		used:      make(map[string]int),
		shared:    make(map[string]string),
		oblIdx:    make(map[oblKey]int),
		sentinels: make(map[*types.Var]Value),
		strs:      newStringModel(),
		reached:   make(map[*ast.FuncDecl]bool),
		times:     make(map[string]bool),
	}
}

func (c *execCtx) errorf(pos token.Pos, format string, args ...any) error {
	return fmt.Errorf("%s: %w", c.pkg.Fset.Position(pos), fmt.Errorf(format, args...))
}

// uniqueName prefixes inputs so Go names cannot clash with SMT-LIB symbols such as "and".
func (c *execCtx) uniqueName(base string) string {
	name := "v_" + strings.Map(func(r rune) rune {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			return r
		}
		return '_'
	}, base)
	n := c.used[name]
	c.used[name] = n + 1
	if n > 0 {
		name = fmt.Sprintf("%s!%d", name, n)
	}
	return name
}

// uniqueDisplay numbers repeated symbolic values from the same source line.
func (c *execCtx) uniqueDisplay(display string) string {
	c.used[display]++
	if n := c.used[display]; n > 1 {
		return fmt.Sprintf("%s#%d", display, n)
	}
	return display
}

var intSorts = map[types.BasicKind]smt.Sort{
	types.Int: smt.BVSort(64, true), types.Int64: smt.BVSort(64, true), types.UntypedInt: smt.BVSort(64, true),
	types.Int8: smt.BVSort(8, true), types.Int16: smt.BVSort(16, true),
	types.Int32: smt.BVSort(32, true), types.UntypedRune: smt.BVSort(32, true),
	types.Uint: smt.BVSort(64, false), types.Uint64: smt.BVSort(64, false), types.Uintptr: smt.BVSort(64, false),
	types.Uint8: smt.BVSort(8, false), types.Uint16: smt.BVSort(16, false), types.Uint32: smt.BVSort(32, false),
}

// machineSort returns the fixed-width sort of an integer type, regardless of MathInts.
func machineSort(t types.Type) (smt.Sort, bool) {
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return smt.Sort{}, false
	}
	s, ok := intSorts[b.Kind()]
	return s, ok
}

func (c *execCtx) goTypeToSort(t types.Type) (smt.Sort, bool) {
	if b, ok := t.Underlying().(*types.Basic); ok && b.Info()&types.IsBoolean != 0 {
		return smt.BoolSort(), true
	}
	s, ok := machineSort(t)
	if ok && c.v.cfg.MathInts {
		return smt.IntSort(), true
	}
	return s, ok
}

func (c *execCtx) freshSymbolic(smtBase, display string, t types.Type) (Value, error) {
	if sort, ok := c.goTypeToSort(t); ok {
		name := c.uniqueName(smtBase)
		c.decls = append(c.decls, smt.Decl{
			Name:        name,
			DisplayName: display,
			Sort:        sort,
		})
		x := smt.Var(name, sort)
		if ms, isInt := machineSort(t); isInt && c.v.cfg.MathInts && !ms.Signed {
			nonNeg, err := smt.BinaryOp(">=", x, smt.Int64Const(0, sort))
			if err != nil {
				return Value{}, err
			}
			c.assumptions = append(c.assumptions, nonNeg)
		}
		return Value{Kind: ValScalar, Type: t, Expr: x}, nil
	}
	if isStringType(t) {
		return c.freshString(smtBase, display, t), nil
	}
	if isTimeType(t) {
		return c.freshTime(smtBase, display, t)
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		fields := make(map[string]Value, u.NumFields())
		for i := 0; i < u.NumFields(); i++ {
			f := u.Field(i)
			fv, err := c.freshSymbolic(smtBase+"_"+f.Name(), display+"."+f.Name(), f.Type())
			if err != nil {
				return Value{}, err
			}
			fields[f.Name()] = fv
		}
		return Value{Kind: ValStruct, Type: t, Fields: fields}, nil
	case *types.Array:
		n := int(u.Len())
		elems := make([]Value, n)
		for i := 0; i < n; i++ {
			ev, err := c.freshSymbolic(fmt.Sprintf("%s_%d", smtBase, i), fmt.Sprintf("%s[%d]", display, i), u.Elem())
			if err != nil {
				return Value{}, err
			}
			elems[i] = ev
		}
		return Value{Kind: ValArray, Type: t, Elems: elems}, nil
	default:
		return Value{}, fmt.Errorf("unsupported symbolic type %s", t.String())
	}
}

func (c *execCtx) zeroValue(t types.Type) (Value, error) {
	if sort, ok := c.goTypeToSort(t); ok {
		if sort.Kind == smt.SortBool {
			return Value{Kind: ValScalar, Type: t, Expr: smt.BoolConst(false)}, nil
		}
		return Value{Kind: ValScalar, Type: t, Expr: smt.Int64Const(0, sort)}, nil
	}
	if isStringType(t) {
		return Value{Kind: ValString, Type: t, Expr: stringID(0)}, nil
	}
	if isErrorType(t) {
		return errorValue(0), nil
	}
	if isTimeType(t) {
		return Value{Kind: ValTime, Type: t, Expr: smt.Int64Const(0, c.timeSort())}, nil
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		fields := make(map[string]Value, u.NumFields())
		for i := 0; i < u.NumFields(); i++ {
			f := u.Field(i)
			fv, err := c.zeroValue(f.Type())
			if err != nil {
				return Value{}, err
			}
			fields[f.Name()] = fv
		}
		return Value{Kind: ValStruct, Type: t, Fields: fields}, nil
	case *types.Array:
		n := int(u.Len())
		elems := make([]Value, n)
		for i := 0; i < n; i++ {
			ev, err := c.zeroValue(u.Elem())
			if err != nil {
				return Value{}, err
			}
			elems[i] = ev
		}
		return Value{Kind: ValArray, Type: t, Elems: elems}, nil
	case *types.Pointer:
		return Value{Kind: ValNil, Type: t}, nil
	default:
		return Value{}, fmt.Errorf("unsupported zero value for type %s", t.String())
	}
}

func (c *execCtx) nodeSource(n ast.Node) string {
	var buf bytes.Buffer
	if err := printer.Fprint(&buf, c.pkg.Fset, n); err != nil {
		return ""
	}
	return buf.String()
}

// addObligation records that the obligation is violated (or, for covers, witnessed) when cond holds.
func (c *execCtx) addObligation(kind ObligationKind, pos token.Pos, msg string, cond smt.Expr) {
	key := oblKey{kind, pos, msg}
	i, ok := c.oblIdx[key]
	if !ok {
		i = len(c.obligations)
		c.oblIdx[key] = i
		c.obligations = append(c.obligations, Obligation{Kind: kind, Pos: c.pkg.Fset.Position(pos), Message: msg})
	}
	c.obligations[i].Cases = append(c.obligations[i].Cases, cond)
}

// require adds a safety check; execution continues only where it holds, as Go would have panicked.
func (c *execCtx) require(st *state, pos token.Pos, msg string, cond smt.Expr) {
	if b, ok := cond.BoolVal(); ok && b {
		return
	}
	c.addObligation(OblSafety, pos, msg, smt.And(st.pc, smt.Not(cond)))
	st.pc = smt.And(st.pc, cond)
}

func (c *execCtx) checkSat(cond smt.Expr) (*smt.CheckResult, error) {
	return c.v.solver.CheckSat(c.decls, append(slices.Clone(c.assumptions), cond))
}

func (c *execCtx) feasible(st *state) (bool, error) {
	chk, err := c.checkSat(st.pc)
	if err != nil {
		return false, err
	}
	return chk.Status != smt.StatusUnsat, nil
}

// branch splits st on cond, dropping sides that are constant-false.
func branch(st *state, cond smt.Expr) (yes, no *state) {
	if b, ok := cond.BoolVal(); ok {
		if b {
			return st, nil
		}
		return nil, st
	}
	yes, no = st.clone(), st
	yes.pc = smt.And(st.pc, cond)
	no.pc = smt.And(st.pc, smt.Not(cond))
	return yes, no
}

func (c *execCtx) execBlock(block *ast.BlockStmt, states []*state) ([]*state, error) {
	cur := states
	for _, stmt := range block.List {
		var err error
		cur, err = c.execStmt(stmt, cur)
		if err != nil {
			return nil, err
		}
	}
	return cur, nil
}

func (c *execCtx) execStmt(stmt ast.Stmt, states []*state) ([]*state, error) {
	var out []*state
	for _, st := range states {
		if !st.active() {
			out = append(out, st)
			continue
		}
		next, err := c.execStmtOne(stmt, st)
		if err != nil {
			return nil, err
		}
		out = append(out, next...)
	}
	out = c.mergeStates(out)
	if len(out) > maxPaths {
		return nil, c.errorf(stmt.Pos(), "too many paths (more than %d); tighten preconditions or lower the unwinding bound", maxPaths)
	}
	return out, nil
}

func (c *execCtx) execStmtOne(stmt ast.Stmt, st *state) ([]*state, error) {
	switch s := stmt.(type) {
	case *ast.EmptyStmt:
		return []*state{st}, nil

	case *ast.BlockStmt:
		return c.execBlock(s, []*state{st})

	case *ast.ExprStmt:
		_, next, err := c.evalExpr(s.X, st)
		return next, err

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR { // consts and types need no execution
			return []*state{st}, nil
		}
		cur := []*state{st}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			var nextCur []*state
			for _, cst := range cur {
				if !cst.active() {
					nextCur = append(nextCur, cst)
					continue
				}
				if len(vs.Values) == 0 {
					for _, name := range vs.Names {
						if name.Name == "_" {
							continue
						}
						vObj := c.pkg.Info.Defs[name].(*types.Var)
						zv, err := c.zeroValue(vObj.Type())
						if err != nil {
							return nil, err
						}
						c.bind(cst, vObj, zv)
					}
					nextCur = append(nextCur, cst)
				} else {
					vals, statesAfter, err := c.evalExprList(vs.Values, cst)
					if err != nil {
						return nil, err
					}
					for i, ns := range statesAfter {
						for j, name := range vs.Names {
							if name.Name == "_" {
								continue
							}
							vObj := c.pkg.Info.Defs[name].(*types.Var)
							c.bind(ns, vObj, vals[i][j])
						}
						nextCur = append(nextCur, ns)
					}
				}
			}
			cur = nextCur
		}
		return cur, nil

	case *ast.AssignStmt:
		return c.execAssign(s, st)

	case *ast.IncDecStmt:
		op := "+"
		if s.Tok == token.DEC {
			op = "-"
		}
		return c.execUpdate(s, s.X, op, nil, st)

	case *ast.IfStmt:
		cur := []*state{st}
		if s.Init != nil {
			var err error
			cur, err = c.execStmt(s.Init, cur)
			if err != nil {
				return nil, err
			}
		}
		var out []*state
		for _, cst := range cur {
			if !cst.active() {
				out = append(out, cst)
				continue
			}
			condVals, condStates, err := c.evalExpr(s.Cond, cst)
			if err != nil {
				return nil, err
			}
			for i, cs := range condStates {
				yes, no := branch(cs, condVals[i].Expr)
				if yes != nil {
					thenOut, err := c.execBlock(s.Body, []*state{yes})
					if err != nil {
						return nil, err
					}
					out = append(out, thenOut...)
				}
				if no != nil && s.Else != nil {
					elseOut, err := c.execStmt(s.Else, []*state{no})
					if err != nil {
						return nil, err
					}
					out = append(out, elseOut...)
				} else if no != nil {
					out = append(out, no)
				}
			}
		}
		return out, nil

	case *ast.SwitchStmt:
		return c.execSwitch(s, st)

	case *ast.ForStmt:
		return c.execFor(s, st)

	case *ast.RangeStmt:
		return c.execRange(s, st)

	case *ast.BranchStmt:
		if s.Label != nil {
			return nil, fmt.Errorf("%s: labeled %s is not supported", c.pkg.Fset.Position(s.Pos()), s.Tok)
		}
		switch s.Tok {
		case token.BREAK:
			st.broke = true
		case token.CONTINUE:
			st.continued = true
		default: // a valid fallthrough is consumed by execSwitch
			return nil, c.errorf(s.Pos(), "%s is not supported", s.Tok)
		}
		return []*state{st}, nil

	case *ast.ReturnStmt:
		if len(s.Results) == 0 {
			st.returned = true
			return []*state{st}, nil
		}
		vals, statesAfter, err := c.evalExprList(s.Results, st)
		if err != nil {
			return nil, err
		}
		for i, ns := range statesAfter {
			ns.returned = true
			ns.retVals = vals[i]
		}
		return statesAfter, nil

	default:
		return nil, fmt.Errorf("%s: unsupported statement %T", c.pkg.Fset.Position(stmt.Pos()), stmt)
	}
}

// execUpdate runs `lhs op= rhs`; a nil rhs means the constant 1.
func (c *execCtx) execUpdate(node ast.Stmt, lhs ast.Expr, op string, rhs ast.Expr, st *state) ([]*state, error) {
	targets, err := c.locate(lhs, st)
	if err != nil {
		return nil, err
	}
	var out []*state
	for _, t := range targets {
		old, err := t.st.load(t.loc)
		if err != nil {
			return nil, c.errorf(node.Pos(), "%w", err)
		}
		var rhsVals []Value
		states := []*state{t.st}
		if rhs == nil {
			rhsVals = []Value{{Kind: ValScalar, Type: old.Type, Expr: smt.Int64Const(1, old.Expr.Sort())}}
		} else if rhsVals, states, err = c.evalExpr(rhs, t.st); err != nil {
			return nil, err
		}
		for i, s := range states {
			val, err := c.applyBinary(op, node.Pos(), node, old, rhsVals[i], s)
			if err != nil {
				return nil, err
			}
			if err := c.store(s, t.loc, val); err != nil {
				return nil, c.errorf(node.Pos(), "%w", err)
			}
			out = append(out, s)
		}
	}
	return out, nil
}

func (c *execCtx) execAssign(s *ast.AssignStmt, st *state) ([]*state, error) {
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		return c.execUpdate(s, s.Lhs[0], strings.TrimSuffix(s.Tok.String(), "="), s.Rhs[0], st)
	}

	// Go resolves index and pointer operands on the left before assigning anything.
	type target struct {
		define *types.Var
		loc    loc
		blank  bool
	}
	type pending struct {
		targets []target
		st      *state
	}
	cur := []pending{{st: st}}
	for _, lhs := range s.Lhs {
		id, isIdent := lhs.(*ast.Ident)
		def, _ := c.pkg.Info.Defs[id].(*types.Var)
		var next []pending
		for _, p := range cur {
			targets := p.targets[:len(p.targets):len(p.targets)]
			if isIdent && (id.Name == "_" || def != nil) {
				next = append(next, pending{append(targets, target{define: def, blank: id.Name == "_"}), p.st})
				continue
			}
			ls, err := c.locate(lhs, p.st)
			if err != nil {
				return nil, err
			}
			for _, l := range ls {
				next = append(next, pending{append(targets[:len(targets):len(targets)], target{loc: l.loc}), l.st})
			}
		}
		cur = next
	}

	var out []*state
	for _, p := range cur {
		rhs, states, err := c.evalExprList(s.Rhs, p.st)
		if err != nil {
			return nil, err
		}
		for i, ns := range states {
			if len(rhs[i]) != len(s.Lhs) {
				return nil, c.errorf(s.Pos(), "assignment arity mismatch (%d lhs vs %d rhs)", len(s.Lhs), len(rhs[i]))
			}
			for j, t := range p.targets {
				switch {
				case t.blank:
				case t.define != nil:
					c.bind(ns, t.define, rhs[i][j])
				default:
					if err := c.store(ns, t.loc, rhs[i][j]); err != nil {
						return nil, c.errorf(s.Pos(), "%w", err)
					}
				}
			}
			out = append(out, ns)
		}
	}
	return out, nil
}

func (c *execCtx) execSwitch(s *ast.SwitchStmt, st *state) ([]*state, error) {
	cur := []*state{st}
	if s.Init != nil {
		var err error
		cur, err = c.execStmt(s.Init, cur)
		if err != nil {
			return nil, err
		}
	}
	if s.Tag != nil {
		if err := c.rejectInterface(s.Tag); err != nil {
			return nil, err
		}
	}
	clauses := make([]*ast.CaseClause, len(s.Body.List))
	for i, stmt := range s.Body.List {
		clauses[i] = stmt.(*ast.CaseClause)
	}

	var out []*state
	runFrom := func(i int, states []*state) error {
		for {
			body := clauses[i].Body
			falls := false
			if n := len(body); n > 0 {
				if br, ok := body[n-1].(*ast.BranchStmt); ok && br.Tok == token.FALLTHROUGH {
					body, falls = body[:n-1], true
				}
			}
			done, err := c.execStmts(body, states)
			if err != nil {
				return err
			}
			states = nil
			for _, d := range done {
				if falls && d.active() {
					states = append(states, d)
					continue
				}
				d.broke = false
				out = append(out, d)
			}
			if len(states) == 0 {
				return nil
			}
			i++
		}
	}

	type tagged struct {
		tag Value
		st  *state
	}
	for _, cst := range cur {
		rem := []tagged{{Value{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: smt.BoolConst(true)}, cst}}
		if s.Tag != nil {
			vals, states, err := c.evalExpr(s.Tag, cst)
			if err != nil {
				return nil, err
			}
			rem = nil
			for i, ts := range states {
				rem = append(rem, tagged{vals[i], ts})
			}
		}
		defaultIdx := -1
		for ci, cc := range clauses {
			if cc.List == nil {
				defaultIdx = ci
				continue
			}
			var taken []*state
			for _, ce := range cc.List {
				if err := c.rejectInterface(ce); err != nil {
					return nil, err
				}
				var next []tagged
				for _, r := range rem {
					vals, states, err := c.evalExpr(ce, r.st)
					if err != nil {
						return nil, err
					}
					for i, cs := range states {
						eq, err := c.applyBinary("==", ce.Pos(), ce, r.tag, vals[i], cs)
						if err != nil {
							return nil, err
						}
						yes, no := branch(cs, eq.Expr)
						if yes != nil {
							taken = append(taken, yes)
						}
						if no != nil {
							next = append(next, tagged{r.tag, no})
						}
					}
				}
				rem = next
			}
			if err := runFrom(ci, taken); err != nil {
				return nil, err
			}
		}
		var rest []*state
		for _, r := range rem {
			rest = append(rest, r.st)
		}
		if defaultIdx < 0 {
			out = append(out, rest...)
		} else if err := runFrom(defaultIdx, rest); err != nil {
			return nil, err
		}
	}
	return out, nil
}

func (c *execCtx) execStmts(stmts []ast.Stmt, states []*state) ([]*state, error) {
	cur := states
	for _, st := range stmts {
		var err error
		cur, err = c.execStmt(st, cur)
		if err != nil {
			return nil, err
		}
	}
	return cur, nil
}

func (c *execCtx) execFor(s *ast.ForStmt, st *state) ([]*state, error) {
	cur := []*state{st}
	var loopVars []*types.Var
	if s.Init != nil {
		var err error
		cur, err = c.execStmt(s.Init, cur)
		if err != nil {
			return nil, err
		}
		if as, ok := s.Init.(*ast.AssignStmt); ok && as.Tok == token.DEFINE {
			for _, lhs := range as.Lhs {
				if v, ok := c.pkg.Info.Defs[lhs.(*ast.Ident)].(*types.Var); ok && v.Name() != "_" {
					loopVars = append(loopVars, v)
				}
			}
		}
	}

	var exited []*state
	for iter := 0; len(cur) > 0; iter++ {
		enter := cur
		if s.Cond != nil {
			enter = nil
			for _, cst := range cur {
				vals, states, err := c.evalExpr(s.Cond, cst)
				if err != nil {
					return nil, err
				}
				for i, cs := range states {
					yes, no := branch(cs, vals[i].Expr)
					if yes != nil {
						enter = append(enter, yes)
					}
					if no != nil {
						exited = append(exited, no)
					}
				}
			}
		}
		if iter == c.v.cfg.MaxUnwind {
			c.exceedUnwind(s.Pos(), enter)
			break
		}
		next, done, err := c.execLoopBody(s.Body, enter)
		if err != nil {
			return nil, err
		}
		exited = append(exited, done...)

		// Since Go 1.22 each iteration has its own copy of the loop variables.
		for _, ns := range next {
			for _, v := range loopVars {
				ns.env[v] = ns.alloc(ns.heap[ns.env[v]])
			}
		}
		if s.Post != nil {
			if next, err = c.execStmt(s.Post, next); err != nil {
				return nil, err
			}
		}
		cur = next
	}
	return exited, nil
}

func (c *execCtx) execLoopBody(body *ast.BlockStmt, states []*state) (next, exited []*state, err error) {
	after, err := c.execBlock(body, states)
	if err != nil {
		return nil, nil, err
	}
	for _, bs := range after {
		if bs.returned || bs.terminated || bs.broke {
			bs.broke = false
			exited = append(exited, bs)
			continue
		}
		bs.continued = false
		next = append(next, bs)
	}
	return c.mergeStates(next), exited, nil
}

func (c *execCtx) exceedUnwind(pos token.Pos, states []*state) {
	for _, s := range states {
		c.addObligation(OblUnwind, pos, fmt.Sprintf("loop may exceed %d iterations (raise the unwinding bound or tighten preconditions)", c.v.cfg.MaxUnwind), s.pc)
	}
}

// execRange unrolls `for k, v := range x` over integers and arrays.
func (c *execCtx) execRange(s *ast.RangeStmt, st *state) ([]*state, error) {
	xType := c.pkg.Info.Types[s.X].Type
	_, isInt := machineSort(xType)
	_, isArray := xType.Underlying().(*types.Array)
	if !isInt && !isArray {
		return nil, c.errorf(s.Pos(), "range over %s is not supported", xType)
	}
	xVals, xStates, err := c.evalExpr(s.X, st)
	if err != nil {
		return nil, err
	}

	assign := func(states []*state, lhs ast.Expr, val Value) ([]*state, error) {
		id, isIdent := lhs.(*ast.Ident)
		if lhs == nil || isIdent && id.Name == "_" {
			return states, nil
		}
		var out []*state
		for _, cs := range states {
			if def, ok := c.pkg.Info.Defs[id].(*types.Var); isIdent && ok {
				c.bind(cs, def, val)
				out = append(out, cs)
				continue
			}
			ls, err := c.locate(lhs, cs)
			if err != nil {
				return nil, err
			}
			for _, l := range ls {
				if err := c.store(l.st, l.loc, val); err != nil {
					return nil, c.errorf(s.Pos(), "%w", err)
				}
				out = append(out, l.st)
			}
		}
		return out, nil
	}

	var exited []*state
	for xi, xs := range xStates {
		x := xVals[xi]
		keyType := types.Type(types.Typ[types.Int])
		if isInt {
			keyType = x.Type
		}
		sort, _ := c.goTypeToSort(keyType)
		cur := []*state{xs}
		for k := 0; len(cur) > 0; k++ {
			if isArray && k == len(x.Elems) {
				exited = append(exited, cur...)
				break
			}
			enter := cur
			if isInt {
				more := smt.BoolConst(false)
				if sort.Fits(int64(k)) {
					if more, err = smt.BinaryOp("<", smt.Int64Const(int64(k), sort), x.Expr); err != nil {
						return nil, c.errorf(s.Pos(), "%w", err)
					}
				}
				enter = nil
				for _, cs := range cur {
					yes, no := branch(cs, more)
					if yes != nil {
						enter = append(enter, yes)
					}
					if no != nil {
						exited = append(exited, no)
					}
				}
				if k == c.v.cfg.MaxUnwind {
					c.exceedUnwind(s.Pos(), enter)
					break
				}
			}
			key := Value{Kind: ValScalar, Type: keyType, Expr: smt.Int64Const(int64(k), sort)}
			if enter, err = assign(enter, s.Key, key); err != nil {
				return nil, err
			}
			if isArray {
				if enter, err = assign(enter, s.Value, x.Elems[k]); err != nil {
					return nil, err
				}
			}
			next, done, err := c.execLoopBody(s.Body, enter)
			if err != nil {
				return nil, err
			}
			exited = append(exited, done...)
			cur = next
		}
	}
	return exited, nil
}

func (c *execCtx) evalExprList(exprs []ast.Expr, st *state) ([][]Value, []*state, error) {
	if len(exprs) == 1 {
		vals, states, err := c.evalExpr(exprs[0], st)
		if err != nil {
			return nil, nil, err
		}
		outVals := make([][]Value, len(vals))
		for i, v := range vals {
			if v.Kind == ValTuple {
				outVals[i] = v.Items
			} else {
				outVals[i] = []Value{v}
			}
		}
		return outVals, states, nil
	}

	type acc struct {
		vals []Value
		st   *state
	}
	cur := []acc{{st: st}}
	for _, e := range exprs {
		var next []acc
		for _, a := range cur {
			vs, ss, err := c.evalExpr(e, a.st)
			if err != nil {
				return nil, nil, err
			}
			for i := range ss {
				combined := append(append([]Value{}, a.vals...), vs[i])
				next = append(next, acc{vals: combined, st: ss[i]})
			}
		}
		cur = next
	}
	outVals := make([][]Value, len(cur))
	outStates := make([]*state, len(cur))
	for i, a := range cur {
		outVals[i] = a.vals
		outStates[i] = a.st
	}
	return outVals, outStates, nil
}

func (c *execCtx) evalExpr(expr ast.Expr, st *state) ([]Value, []*state, error) {
	// If go/types already evaluated this expression to a compile-time constant, use it directly.
	if tv, ok := c.pkg.Info.Types[expr]; ok && tv.Value != nil {
		val, err := c.constToValue(tv.Value, tv.Type)
		if err == nil {
			return []Value{val}, []*state{st}, nil
		}
	}

	switch e := expr.(type) {
	case *ast.ParenExpr:
		return c.evalExpr(e.X, st)

	case *ast.Ident:
		if e.Name == "true" {
			return []Value{{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: smt.BoolConst(true)}}, []*state{st}, nil
		}
		if e.Name == "false" {
			return []Value{{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: smt.BoolConst(false)}}, []*state{st}, nil
		}
		if e.Name == "nil" {
			return []Value{{Kind: ValNil}}, []*state{st}, nil
		}
		obj := c.pkg.Info.Uses[e]
		switch o := obj.(type) {
		case *types.Var:
			addr, ok := st.env[o]
			if !ok {
				v, err := c.sentinel(e, o)
				if err != nil {
					return nil, nil, err
				}
				return []Value{v}, []*state{st}, nil
			}
			return []Value{st.heap[addr]}, []*state{st}, nil
		case *types.Const:
			v, err := c.constToValue(o.Val(), o.Type())
			if err != nil {
				return nil, nil, err
			}
			return []Value{v}, []*state{st}, nil
		default:
			return nil, nil, fmt.Errorf("%s: unsupported identifier %s (%T)", c.pkg.Fset.Position(e.Pos()), e.Name, obj)
		}

	case *ast.UnaryExpr:
		if e.Op == token.AND {
			ls, err := c.locate(e.X, st)
			if err != nil {
				return nil, nil, err
			}
			t := c.pkg.Info.Types[e].Type
			vals := make([]Value, len(ls))
			states := make([]*state, len(ls))
			for i, l := range ls {
				vals[i], states[i] = ptrTo(l.loc, t), l.st
			}
			return vals, states, nil
		}
		vals, states, err := c.evalExpr(e.X, st)
		if err != nil {
			return nil, nil, err
		}
		outVals := make([]Value, len(vals))
		for i, v := range vals {
			if e.Op == token.SUB && c.v.cfg.CheckOverflow {
				zero := smt.Int64Const(0, v.Expr.Sort())
				if noOv, ok := smt.NoOverflow("-", zero, v.Expr); ok {
					c.addObligation(OblSafety, e.Pos(), fmt.Sprintf("arithmetic overflow in %s", c.nodeSource(e)), smt.And(states[i].pc, smt.Not(noOv)))
				}
			}
			res, err := smt.UnaryOp(e.Op.String(), v.Expr)
			if err != nil {
				return nil, nil, fmt.Errorf("%s: %w", c.pkg.Fset.Position(e.Pos()), err)
			}
			outVals[i] = Value{Kind: ValScalar, Type: v.Type, Expr: res}
		}
		return outVals, states, nil

	case *ast.StarExpr:
		return c.loadAll(e, st)

	case *ast.BinaryExpr:
		return c.evalBinary(e, st)

	case *ast.SelectorExpr:
		// Package-qualified constant or variable (e.g. math.MaxInt64).
		if obj, ok := c.pkg.Info.Uses[e.Sel]; ok {
			if co, isConst := obj.(*types.Const); isConst {
				v, err := c.constToValue(co.Val(), co.Type())
				if err != nil {
					return nil, nil, err
				}
				return []Value{v}, []*state{st}, nil
			}
		}
		if v, isVar := c.pkg.Info.Uses[e.Sel].(*types.Var); isVar && !v.IsField() {
			val, err := c.sentinel(e.Sel, v)
			if err != nil {
				return nil, nil, err
			}
			return []Value{val}, []*state{st}, nil
		}
		sel, ok := c.pkg.Info.Selections[e]
		if !ok || sel.Kind() != types.FieldVal {
			return nil, nil, c.errorf(e.Pos(), "unsupported selector %s", c.nodeSource(e))
		}
		return c.loadAll(e, st)

	case *ast.IndexExpr:
		return c.loadAll(e, st)

	case *ast.CompositeLit:
		return c.evalCompositeLit(e, st)

	case *ast.CallExpr:
		return c.evalCall(e, st)

	default:
		return nil, nil, fmt.Errorf("%s: unsupported expression %T", c.pkg.Fset.Position(expr.Pos()), expr)
	}
}

// loadAll reads a location. Selections on non-addressable values (such as call
// results) are read from a temporary.
func (c *execCtx) loadAll(expr ast.Expr, st *state) ([]Value, []*state, error) {
	ls, err := c.locate(expr, st)
	if err != nil {
		return nil, nil, err
	}
	vals := make([]Value, len(ls))
	states := make([]*state, len(ls))
	for i, l := range ls {
		if vals[i], err = l.st.load(l.loc); err != nil {
			return nil, nil, c.errorf(expr.Pos(), "%w", err)
		}
		states[i] = l.st
	}
	return vals, states, nil
}

// rejectInterface refuses comparisons whose dynamic types are not modelled.
func (c *execCtx) rejectInterface(e ast.Expr) error {
	t := c.pkg.Info.Types[e].Type
	if _, isParam := types.Unalias(t).(*types.TypeParam); t != nil && !isParam && types.IsInterface(t) && !isErrorType(t) {
		return c.errorf(e.Pos(), "comparing interface values is not supported")
	}
	return nil
}

func (c *execCtx) evalBinary(e *ast.BinaryExpr, st *state) ([]Value, []*state, error) {
	for _, x := range []ast.Expr{e.X, e.Y} {
		if err := c.rejectInterface(x); err != nil {
			return nil, nil, err
		}
	}
	lhsVals, states1, err := c.evalExpr(e.X, st)
	if err != nil {
		return nil, nil, err
	}
	var outVals []Value
	var outStates []*state

	for i, s1 := range states1 {
		lhs := lhsVals[i]
		// Short-circuit && and || so RHS obligations (like div-by-zero) are guarded.
		if e.Op == token.LAND || e.Op == token.LOR {
			if b, isConst := lhs.Expr.BoolVal(); isConst {
				if (e.Op == token.LAND && !b) || (e.Op == token.LOR && b) {
					outVals = append(outVals, lhs)
					outStates = append(outStates, s1)
					continue
				}
				rhsVals, states2, err := c.evalExpr(e.Y, s1)
				if err != nil {
					return nil, nil, err
				}
				outVals = append(outVals, rhsVals...)
				outStates = append(outStates, states2...)
				continue
			}

			saved := s1.pc
			evalWhen, skipWhen := lhs.Expr, smt.Not(lhs.Expr)
			if e.Op == token.LOR {
				evalWhen, skipWhen = skipWhen, evalWhen
			}
			rhsSt := s1.clone()
			rhsSt.pc = smt.And(saved, evalWhen)
			entryPC := rhsSt.pc
			rhsVals, states2, err := c.evalExpr(e.Y, rhsSt)
			if err != nil {
				return nil, nil, err
			}
			// Calls return new states, so an unchanged state had no effects and needs no fork.
			if len(states2) == 1 && states2[0] == rhsSt {
				if rhsSt.pc.SMT() == entryPC.SMT() {
					rhsSt.pc = saved
				} else {
					rhsSt.pc = smt.And(saved, smt.Or(skipWhen, rhsSt.pc))
				}
				comb, err := smt.BinaryOp(e.Op.String(), lhs.Expr, rhsVals[0].Expr)
				if err != nil {
					return nil, nil, err
				}
				outVals = append(outVals, Value{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: comb})
				outStates = append(outStates, rhsSt)
				continue
			}
			s1.pc = smt.And(saved, skipWhen)
			skipped := Value{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: smt.BoolConst(e.Op == token.LOR)}
			vals, states := c.mergeResults(append([]Value{skipped}, rhsVals...), append([]*state{s1}, states2...))
			outVals = append(outVals, vals...)
			outStates = append(outStates, states...)
			continue
		}

		rhsVals, states2, err := c.evalExpr(e.Y, s1)
		if err != nil {
			return nil, nil, err
		}
		for j, s2 := range states2 {
			val, err := c.applyBinary(e.Op.String(), e.Pos(), e, lhs, rhsVals[j], s2)
			if err != nil {
				return nil, nil, err
			}
			outVals = append(outVals, val)
			outStates = append(outStates, s2)
		}
	}
	return outVals, outStates, nil
}

func (c *execCtx) applyBinary(op string, pos token.Pos, node ast.Node, lhs, rhs Value, st *state) (Value, error) {
	if op == "!=" {
		eq, err := c.applyBinary("==", pos, node, lhs, rhs, st)
		eq.Expr = smt.Not(eq.Expr)
		return eq, err
	}
	if op == "==" && lhs.Kind != ValScalar {
		isPtr := func(v Value) bool { return v.Kind == ValPtr || v.Kind == ValNil }
		var eq smt.Expr
		var pairs [][2]Value
		isErr := func(v Value) bool { return v.Kind == ValError || v.Kind == ValBoxed }
		switch {
		case isErr(lhs) || isErr(rhs):
			var ok bool
			if eq, ok = errorEq(coerce(lhs, errorType), coerce(rhs, errorType)); !ok {
				return Value{}, c.errorf(pos, "comparing errors not created by errors.New or fmt.Errorf is not supported in %s", c.nodeSource(node))
			}
		case lhs.Kind == ValString && rhs.Kind == ValString:
			eq = smt.Eq(lhs.Expr, rhs.Expr)
		case lhs.Kind == ValTime && rhs.Kind == ValTime:
			return Value{}, c.errorf(pos, "comparing time.Time with == also compares location and monotonic clock; use Equal")
		case isPtr(lhs) && isPtr(rhs):
			eq = ptrEq(lhs, rhs)
		case lhs.Kind == ValStruct && rhs.Kind == ValStruct:
			for _, name := range fieldNames(lhs) {
				if name != "_" {
					pairs = append(pairs, [2]Value{lhs.Fields[name], rhs.Fields[name]})
				}
			}
			eq = smt.BoolConst(true)
		case lhs.Kind == ValArray && rhs.Kind == ValArray:
			for i := range lhs.Elems {
				pairs = append(pairs, [2]Value{lhs.Elems[i], rhs.Elems[i]})
			}
			eq = smt.BoolConst(true)
		default:
			return Value{}, c.errorf(pos, "unsupported comparison in %s", c.nodeSource(node))
		}
		for _, p := range pairs {
			v, err := c.applyBinary("==", pos, node, p[0], p[1], st)
			if err != nil {
				return Value{}, err
			}
			eq = smt.And(eq, v.Expr)
		}
		return Value{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: eq}, nil
	}

	if lhs.Kind != ValScalar || rhs.Kind != ValScalar {
		return Value{}, c.errorf(pos, "unsupported operands in %s", c.nodeSource(node))
	}

	// Division/remainder by zero safety check.
	if op == "/" || op == "%" {
		zero := smt.Int64Const(0, rhs.Expr.Sort())
		c.require(st, pos, fmt.Sprintf("division by zero in %s", c.nodeSource(node)), smt.Neq(rhs.Expr, zero))
	}
	if (op == "<<" || op == ">>") && rhs.Expr.Sort().Signed {
		nonNeg, err := smt.BinaryOp(">=", rhs.Expr, smt.Int64Const(0, rhs.Expr.Sort()))
		if err != nil {
			return Value{}, c.errorf(pos, "%w", err)
		}
		c.require(st, pos, fmt.Sprintf("negative shift count in %s", c.nodeSource(node)), nonNeg)
	}

	if c.v.cfg.CheckOverflow {
		if noOv, ok := smt.NoOverflow(op, lhs.Expr, rhs.Expr); ok {
			c.addObligation(OblSafety, pos, fmt.Sprintf("arithmetic overflow in %s", c.nodeSource(node)), smt.And(st.pc, smt.Not(noOv)))
		}
	}

	resExpr, err := smt.BinaryOp(op, lhs.Expr, rhs.Expr)
	if err != nil {
		return Value{}, fmt.Errorf("%s: %w", c.pkg.Fset.Position(pos), err)
	}
	resType := lhs.Type
	if resExpr.Sort().Kind == smt.SortBool {
		resType = types.Typ[types.Bool]
	}
	return Value{Kind: ValScalar, Type: resType, Expr: resExpr}, nil
}

func (c *execCtx) evalCompositeLit(e *ast.CompositeLit, st *state) ([]Value, []*state, error) {
	t := c.pkg.Info.Types[e].Type
	zv, err := c.zeroValue(t)
	if err != nil {
		return nil, nil, fmt.Errorf("%s: %w", c.pkg.Fset.Position(e.Pos()), err)
	}
	switch u := t.Underlying().(type) {
	case *types.Struct:
		curVals := []Value{zv}
		curStates := []*state{st}
		for idx, elt := range e.Elts {
			var fieldName string
			var valExpr ast.Expr
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				fieldName = kv.Key.(*ast.Ident).Name
				valExpr = kv.Value
			} else {
				fieldName = u.Field(idx).Name()
				valExpr = elt
			}
			var nextVals []Value
			var nextStates []*state
			for i, cst := range curStates {
				vs, ss, err := c.evalExpr(valExpr, cst)
				if err != nil {
					return nil, nil, err
				}
				for j, ns := range ss {
					cv := curVals[i].withField(fieldName, coerce(vs[j], curVals[i].Fields[fieldName].Type))
					nextVals = append(nextVals, cv)
					nextStates = append(nextStates, ns)
				}
			}
			curVals = nextVals
			curStates = nextStates
		}
		return curVals, curStates, nil

	case *types.Array:
		curVals := []Value{zv}
		curStates := []*state{st}
		nextIdx := 0
		for _, elt := range e.Elts {
			elemIdx := nextIdx
			valExpr := elt
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				tv := c.pkg.Info.Types[kv.Key]
				k64, _ := constant.Int64Val(tv.Value)
				elemIdx = int(k64)
				valExpr = kv.Value
			}
			nextIdx = elemIdx + 1
			var nextVals []Value
			var nextStates []*state
			for i, cst := range curStates {
				vs, ss, err := c.evalExpr(valExpr, cst)
				if err != nil {
					return nil, nil, err
				}
				for j, ns := range ss {
					cv := curVals[i]
					cv.Elems = append([]Value(nil), cv.Elems...)
					cv.Elems[elemIdx] = coerce(vs[j], cv.Elems[elemIdx].Type)
					nextVals = append(nextVals, cv)
					nextStates = append(nextStates, ns)
				}
			}
			curVals = nextVals
			curStates = nextStates
		}
		return curVals, curStates, nil

	default:
		return nil, nil, fmt.Errorf("%s: unsupported composite literal type %s", c.pkg.Fset.Position(e.Pos()), t)
	}
}

func (c *execCtx) evalCall(call *ast.CallExpr, st *state) ([]Value, []*state, error) {
	// 1. Type conversion: T(x)
	if tv, ok := c.pkg.Info.Types[call.Fun]; ok && tv.IsType() {
		dstType := tv.Type
		if isStringType(dstType) && isStringType(c.pkg.Info.Types[call.Args[0]].Type) {
			vals, states, err := c.evalExpr(call.Args[0], st)
			if err != nil {
				return nil, nil, err
			}
			out := make([]Value, len(vals))
			for i, v := range vals {
				v.Type = dstType
				out[i] = v
			}
			return out, states, nil
		}
		dstSort, ok := c.goTypeToSort(dstType)
		if !ok {
			return nil, nil, fmt.Errorf("%s: unsupported type conversion to %s", c.pkg.Fset.Position(call.Pos()), dstType)
		}
		argVals, states, err := c.evalExpr(call.Args[0], st)
		if err != nil {
			return nil, nil, err
		}
		srcSort, _ := machineSort(c.pkg.Info.Types[call.Args[0]].Type)
		if dst, isInt := machineSort(dstType); isInt && c.v.cfg.MathInts && !contains(dst, srcSort) {
			return nil, nil, c.errorf(call.Pos(), "conversion %s can lose information and is not supported with mathematical integers", c.nodeSource(call))
		}
		out := make([]Value, len(argVals))
		for i, v := range argVals {
			if v.Kind != ValScalar {
				return nil, nil, c.errorf(call.Pos(), "unsupported conversion %s", c.nodeSource(call))
			}
			out[i] = Value{
				Kind: ValScalar,
				Type: dstType,
				Expr: smt.CastBV(v.Expr, dstSort),
			}
		}
		return out, states, nil
	}

	// 2. Builtin functions (panic, min, max, len, cap)
	if id, ok := call.Fun.(*ast.Ident); ok {
		if b, isBuiltin := c.pkg.Info.Uses[id].(*types.Builtin); isBuiltin {
			return c.evalBuiltin(b.Name(), call, st)
		}
	}

	// 3. Resolve callee *types.Func (direct call, package call, method call, generic instantiation).
	calleeFunc, recvExpr := c.resolveCallee(call.Fun)
	if calleeFunc == nil {
		return nil, nil, fmt.Errorf("%s: cannot resolve function call %s", c.pkg.Fset.Position(call.Pos()), c.nodeSource(call.Fun))
	}

	// 4. Intercept `proof` package primitives!
	if isPrimitive(calleeFunc) {
		switch calleeFunc.Name() {
		case "Requires", "Assume":
			c.nondeterministic = true
			argVals, states, err := c.evalExpr(call.Args[0], st)
			if err != nil {
				return nil, nil, err
			}
			for i, ns := range states {
				ns.pc = smt.And(ns.pc, argVals[i].Expr)
			}
			return make([]Value, len(states)), states, nil

		case "Assert":
			argVals, states, err := c.evalExpr(call.Args[0], st)
			if err != nil {
				return nil, nil, err
			}
			msg := c.nodeSource(call.Args[0])
			for i, ns := range states {
				c.addObligation(OblAssert, call.Pos(), msg, smt.And(ns.pc, smt.Not(argVals[i].Expr)))
			}
			return make([]Value, len(states)), states, nil

		case "Cover":
			argVals, states, err := c.evalExpr(call.Args[0], st)
			if err != nil {
				return nil, nil, err
			}
			msg := c.nodeSource(call.Args[0])
			for i, ns := range states {
				c.addObligation(OblCover, call.Pos(), msg, smt.And(ns.pc, argVals[i].Expr))
			}
			return make([]Value, len(states)), states, nil

		case "Any":
			c.nondeterministic = true
			retType := c.pkg.Info.Types[call].Type
			display := fmt.Sprintf("any@%d", c.pkg.Fset.Position(call.Pos()).Line)
			val, err := c.freshSymbolic("any", c.uniqueDisplay(display), retType)
			if err != nil {
				return nil, nil, err
			}
			return []Value{val}, []*state{st}, nil
		}
	}

	if vals, states, handled, err := c.evalStd(call, calleeFunc, recvExpr, st); handled {
		return vals, states, err
	}

	// 5. Inline user-defined function or method!
	decl, ok := c.pkg.Funcs[calleeFunc.Origin()]
	if !ok {
		return nil, nil, fmt.Errorf("%s: function %s has no available body to verify", c.pkg.Fset.Position(call.Pos()), calleeFunc.FullName())
	}
	if calleeFunc.Type().(*types.Signature).Variadic() {
		return nil, nil, c.errorf(call.Pos(), "variadic function %s is not supported", calleeFunc.Name())
	}

	curStates := []*state{st}
	var recvVals []Value
	if recvExpr != nil {
		var err error
		recvVals, curStates, err = c.evalReceiver(call.Fun, recvExpr, calleeFunc, st)
		if err != nil {
			return nil, nil, err
		}
	}

	var outVals []Value
	var outStates []*state

	for ri, cs := range curStates {
		var recvVal *Value
		if recvVals != nil {
			recvVal = &recvVals[ri]
		}
		var argLists [][]Value
		var argStates []*state
		if len(call.Args) == 0 {
			argLists = [][]Value{{}}
			argStates = []*state{cs}
		} else {
			var err error
			argLists, argStates, err = c.evalExprList(call.Args, cs)
			if err != nil {
				return nil, nil, err
			}
		}

		for ai, as := range argStates {
			ok, err := c.enterCall(call.Pos(), decl, as)
			if err != nil {
				return nil, nil, err
			}
			if !ok {
				continue
			}
			retVals, retStates, err := c.inlineCall(decl, recvVal, argLists[ai], as)
			if err != nil {
				return nil, nil, err
			}
			outVals = append(outVals, retVals...)
			outStates = append(outStates, retStates...)
		}
	}

	return outVals, outStates, nil
}

// evalReceiver evaluates a method receiver, following embedded fields and
// taking the address or dereferencing as the method requires.
func (c *execCtx) evalReceiver(fun, recv ast.Expr, callee *types.Func, st *state) ([]Value, []*state, error) {
	sel := c.pkg.Info.Selections[ast.Unparen(fun).(*ast.SelectorExpr)]
	if sel.Kind() != types.MethodVal {
		return nil, nil, c.errorf(fun.Pos(), "method expressions are not supported")
	}
	recvType := callee.Type().(*types.Signature).Recv().Type()
	embedded := sel.Index()[:len(sel.Index())-1]
	wantPtr := isPointer(recvType)
	t := c.pkg.Info.Types[recv].Type

	if len(embedded) == 0 && wantPtr == isPointer(t) {
		return c.evalExpr(recv, st)
	}
	ls, err := c.locateBase(recv, st)
	if err != nil {
		return nil, nil, err
	}
	fieldType := elemType(t)
	if ls, err = c.walkFields(recv.Pos(), ls, fieldType, embedded); err != nil {
		return nil, nil, err
	}
	for _, i := range embedded {
		fieldType = elemType(fieldType).Underlying().(*types.Struct).Field(i).Type()
	}
	holdsPtr := len(embedded) > 0 && isPointer(fieldType)

	var vals []Value
	var states []*state
	for _, l := range ls {
		v := ptrTo(l.loc, recvType)
		if holdsPtr || !wantPtr {
			if v, err = l.st.load(l.loc); err != nil {
				return nil, nil, c.errorf(recv.Pos(), "%w", err)
			}
		}
		if holdsPtr && !wantPtr {
			target, ok, err := c.deref(recv.Pos(), v, l.st)
			if err != nil {
				return nil, nil, err
			}
			if !ok {
				continue
			}
			if v, err = l.st.load(target); err != nil {
				return nil, nil, c.errorf(recv.Pos(), "%w", err)
			}
		}
		vals = append(vals, v)
		states = append(states, l.st)
	}
	return vals, states, nil
}

// enterCall reports whether st may call decl. Recursive calls are pruned by
// the solver so that recursion guarded by preconditions terminates.
func (c *execCtx) enterCall(pos token.Pos, decl *ast.FuncDecl, st *state) (bool, error) {
	if !slices.Contains(c.callStack, decl) {
		return true, nil
	}
	if ok, err := c.feasible(st); err != nil || !ok {
		return false, err
	}
	if len(c.callStack) >= maxCallDepth {
		c.addObligation(OblUnwind, pos, fmt.Sprintf("recursion may exceed depth %d", maxCallDepth), st.pc)
		return false, nil
	}
	return true, nil
}

func (c *execCtx) inlineCall(decl *ast.FuncDecl, recvVal *Value, args []Value, callerState *state) ([]Value, []*state, error) {
	c.reached[decl] = true
	c.callStack = append(c.callStack, decl)
	defer func() { c.callStack = c.callStack[:len(c.callStack)-1] }()

	// Save caller's lexical environment and control-flow flags; share heap & pc.
	savedEnv := callerState.env
	calleeState := callerState.clone()
	calleeState.env = make(map[*types.Var]int)
	calleeState.returned = false
	calleeState.retVals = nil
	calleeState.broke = false
	calleeState.continued = false

	// Bind receiver if present.
	if decl.Recv != nil && recvVal != nil {
		for _, field := range decl.Recv.List {
			for _, name := range field.Names {
				if obj, ok := c.pkg.Info.Defs[name].(*types.Var); ok {
					c.bind(calleeState, obj, *recvVal)
				}
			}
		}
	}

	// Bind parameters.
	argIdx := 0
	if decl.Type.Params != nil {
		for _, field := range decl.Type.Params.List {
			if len(field.Names) == 0 {
				argIdx++
				continue
			}
			for _, name := range field.Names {
				if obj, ok := c.pkg.Info.Defs[name].(*types.Var); ok {
					c.bind(calleeState, obj, args[argIdx])
				}
				argIdx++
			}
		}
	}

	// Bind named return parameters to zero values.
	var namedReturns []*types.Var
	if decl.Type.Results != nil {
		for _, field := range decl.Type.Results.List {
			for _, name := range field.Names {
				if obj, ok := c.pkg.Info.Defs[name].(*types.Var); ok {
					zv, err := c.zeroValue(obj.Type())
					if err != nil {
						return nil, nil, err
					}
					c.bind(calleeState, obj, zv)
					namedReturns = append(namedReturns, obj)
				}
			}
		}
	}

	endStates, err := c.execBlock(decl.Body, []*state{calleeState})
	if err != nil {
		return nil, nil, err
	}

	var outVals []Value
	var outStates []*state
	for _, es := range endStates {
		if es.terminated {
			continue
		}
		var rv Value
		if len(es.retVals) == 1 {
			rv = es.retVals[0]
		} else if len(es.retVals) > 1 {
			rv = Value{Kind: ValTuple, Items: es.retVals}
		} else if len(namedReturns) > 0 {
			items := make([]Value, len(namedReturns))
			for i, nr := range namedReturns {
				items[i] = es.heap[es.env[nr]]
			}
			if len(items) == 1 {
				rv = items[0]
			} else {
				rv = Value{Kind: ValTuple, Items: items}
			}
		}

		results := c.pkg.Info.Defs[decl.Name].Type().(*types.Signature).Results()
		if rv.Kind == ValTuple {
			items := make([]Value, len(rv.Items))
			for i, it := range rv.Items {
				items[i] = coerce(it, results.At(i).Type())
			}
			rv.Items = items
		} else if results.Len() == 1 {
			rv = coerce(rv, results.At(0).Type())
		}

		// Restore caller's lexical environment while keeping updated heap & pc.
		ns := es
		ns.env = maps.Clone(savedEnv)
		ns.returned = false
		ns.retVals = nil
		ns.broke = false
		ns.continued = false

		outVals = append(outVals, rv)
		outStates = append(outStates, ns)
	}

	outVals, outStates = c.mergeResults(outVals, outStates)
	return outVals, outStates, nil
}

// contains reports whether every value of src is representable in dst.
func contains(dst, src smt.Sort) bool {
	dlo, dhi := dst.Range()
	slo, shi := src.Range()
	return dlo.Cmp(slo) <= 0 && dhi.Cmp(shi) >= 0
}

// proofPath is the import path of the root package, derived so renaming the module keeps working.
var proofPath = strings.TrimSuffix(reflect.TypeFor[Verifier]().PkgPath(), "/internal/verifier")

func isPrimitive(fn *types.Func) bool {
	return fn != nil && fn.Pkg() != nil && fn.Pkg().Path() == proofPath
}

func (c *execCtx) resolveCallee(fun ast.Expr) (*types.Func, ast.Expr) {
	switch f := ast.Unparen(fun).(type) {
	case *ast.Ident:
		if fn, ok := c.pkg.Info.Uses[f].(*types.Func); ok {
			return fn, nil
		}
	case *ast.IndexExpr:
		// Generic instantiation like proof.Any[int]
		return c.resolveCallee(f.X)
	case *ast.IndexListExpr:
		return c.resolveCallee(f.X)
	case *ast.SelectorExpr:
		if sel, ok := c.pkg.Info.Selections[f]; ok {
			if fn, ok := sel.Obj().(*types.Func); ok {
				return fn, f.X
			}
		}
		if fn, ok := c.pkg.Info.Uses[f.Sel].(*types.Func); ok {
			return fn, nil
		}
	}
	return nil, nil
}

func (c *execCtx) evalBuiltin(name string, call *ast.CallExpr, st *state) ([]Value, []*state, error) {
	switch name {
	case "panic":
		c.addObligation(OblSafety, call.Pos(), fmt.Sprintf("reachable %s", c.nodeSource(call)), st.pc)
		st.terminated = true
		return []Value{{}}, []*state{st}, nil

	case "len", "cap":
		vals, states, err := c.evalExpr(call.Args[0], st)
		if err != nil {
			return nil, nil, err
		}
		sort, _ := c.goTypeToSort(types.Typ[types.Int])
		out := make([]Value, len(vals))
		for i, v := range vals {
			if v.Kind == ValString {
				out[i] = Value{Kind: ValScalar, Type: types.Typ[types.Int], Expr: c.unaryString("len", v.Expr)}
				continue
			}
			if v.Kind != ValArray {
				return nil, nil, fmt.Errorf("%s: %s() only supported on strings and fixed-size arrays", c.pkg.Fset.Position(call.Pos()), name)
			}
			out[i] = Value{Kind: ValScalar, Type: types.Typ[types.Int], Expr: smt.Int64Const(int64(len(v.Elems)), sort)}
		}
		return out, states, nil

	case "min", "max":
		argLists, states, err := c.evalExprList(call.Args, st)
		if err != nil {
			return nil, nil, err
		}
		op := "<"
		if name == "max" {
			op = ">"
		}
		out := make([]Value, len(states))
		for i, args := range argLists {
			acc := args[0]
			for _, a := range args {
				if a.Kind != ValScalar {
					return nil, nil, c.errorf(call.Pos(), "%s is only supported on integers", name)
				}
			}
			for _, next := range args[1:] {
				cmp, err := smt.BinaryOp(op, next.Expr, acc.Expr)
				if err != nil {
					return nil, nil, err
				}
				acc = Value{Kind: ValScalar, Type: acc.Type, Expr: smt.Ite(cmp, next.Expr, acc.Expr)}
			}
			out[i] = acc
		}
		return out, states, nil

	default:
		return nil, nil, fmt.Errorf("%s: unsupported builtin %s", c.pkg.Fset.Position(call.Pos()), name)
	}
}

func (c *execCtx) constToValue(val constant.Value, t types.Type) (Value, error) {
	if val.Kind() == constant.String && isStringType(t) {
		return Value{Kind: ValString, Type: t, Expr: c.stringConst(constant.StringVal(val))}, nil
	}
	sort, ok := c.goTypeToSort(t)
	if !ok {
		return Value{}, fmt.Errorf("unsupported constant type %s", t)
	}
	if sort.Kind != smt.SortBool {
		val = constant.ToInt(val)
	}
	switch val.Kind() {
	case constant.Bool:
		return Value{Kind: ValScalar, Type: t, Expr: smt.BoolConst(constant.BoolVal(val))}, nil
	case constant.Int:
		bi, ok := new(big.Int).SetString(val.ExactString(), 10)
		if !ok {
			i64, _ := constant.Int64Val(val)
			bi = big.NewInt(i64)
		}
		return Value{Kind: ValScalar, Type: t, Expr: smt.IntConst(bi, sort)}, nil
	default:
		return Value{}, fmt.Errorf("unsupported constant kind %v", val.Kind())
	}
}
