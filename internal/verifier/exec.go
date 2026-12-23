package verifier

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/constant"
	"go/printer"
	"go/token"
	"go/types"
	"math/big"
	"strings"
	"time"

	"proof/internal/loader"
	"proof/internal/smt"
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
		solver: smt.NewSolver(cfg.SolverBinary),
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
	}

	ctx := &execCtx{
		v:    v,
		pkg:  pkg,
		res:  res,
		used: make(map[string]int),
	}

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
				st.bind(obj, val)
			}
		}
	}

	finalStates, err := ctx.execBlock(fn.Body, []*state{st})
	if err != nil {
		res.Passed = false
		res.Err = err
		res.Duration = time.Since(start)
		return res
	}

	// Check vacuity: if preconditions/assumptions made every path unsatisfiable, warn!
	if len(ctx.obligations) > 0 || len(finalStates) > 0 {
		var pcs []smt.Expr
		for _, s := range finalStates {
			pcs = append(pcs, s.pc)
		}
		for _, ob := range ctx.obligations {
			pcs = append(pcs, ob.PathCond)
		}
		anyPath := smt.Or(pcs...)
		vacCheck, err := v.solver.CheckSat(ctx.decls, []smt.Expr{anyPath})
		if err == nil && vacCheck.Status == smt.StatusUnsat {
			res.Vacuous = true
		}
	}

	// Solve each verification obligation with Z3.
	for _, ob := range ctx.obligations {
		switch ob.Kind {
		case OblAssert, OblSafety:
			res.Assertions++
			// Prove: PathCond => Cond, i.e., check UNSAT of (PathCond && !Cond).
			query := smt.And(ob.PathCond, smt.Not(ob.Cond))
			chk, err := v.solver.CheckSat(ctx.decls, []smt.Expr{query})
			if err != nil {
				res.Passed = false
				res.Err = err
				res.Duration = time.Since(start)
				return res
			}
			outcome := CheckOutcome{
				Obligation: ob,
				Status:     chk.Status,
				Passed:     chk.Status == smt.StatusUnsat,
			}
			if chk.Status == smt.StatusSat {
				outcome.Counterexample = chk.Model
			}
			if v.cfg.DumpSMT {
				outcome.SMTScript = chk.Script
			}
			if !outcome.Passed {
				res.Passed = false
			}
			res.Outcomes = append(res.Outcomes, outcome)

		case OblCover:
			res.Covers++
			// Prove reachability: check SAT of (PathCond && Cond).
			query := smt.And(ob.PathCond, ob.Cond)
			chk, err := v.solver.CheckSat(ctx.decls, []smt.Expr{query})
			if err != nil {
				res.Passed = false
				res.Err = err
				res.Duration = time.Since(start)
				return res
			}
			outcome := CheckOutcome{
				Obligation: ob,
				Status:     chk.Status,
				Passed:     chk.Status == smt.StatusSat,
			}
			if chk.Status == smt.StatusSat {
				outcome.Counterexample = chk.Model
			}
			if v.cfg.DumpSMT {
				outcome.SMTScript = chk.Script
			}
			if !outcome.Passed {
				res.Passed = false
			}
			res.Outcomes = append(res.Outcomes, outcome)
		}
	}

	res.Duration = time.Since(start)
	return res
}

type execCtx struct {
	v           *Verifier
	pkg         *loader.LoadedPackage
	res         *ProofResult
	decls       []smt.Decl
	obligations []Obligation
	used        map[string]int
	callDepth   int
}

func (c *execCtx) uniqueName(base string) string {
	sanitized := strings.Map(func(r rune) rune {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || (r >= '0' && r <= '9') || r == '_' {
			return r
		}
		return '_'
	}, base)
	if sanitized == "" {
		sanitized = "v"
	}
	if sanitized[0] >= '0' && sanitized[0] <= '9' {
		sanitized = "v_" + sanitized
	}
	n := c.used[sanitized]
	c.used[sanitized] = n + 1
	if n == 0 {
		return sanitized
	}
	return fmt.Sprintf("%s_%d", sanitized, n)
}

func (c *execCtx) goTypeToSort(t types.Type) (smt.Sort, bool) {
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return smt.Sort{}, false
	}
	switch b.Kind() {
	case types.Bool, types.UntypedBool:
		return smt.BoolSort(), true
	case types.Int, types.Int64, types.UntypedInt:
		if c.v.cfg.MathInts {
			return smt.IntSort(), true
		}
		return smt.BVSort(64, true), true
	case types.Int8:
		if c.v.cfg.MathInts {
			return smt.IntSort(), true
		}
		return smt.BVSort(8, true), true
	case types.Int16:
		if c.v.cfg.MathInts {
			return smt.IntSort(), true
		}
		return smt.BVSort(16, true), true
	case types.Int32:
		if c.v.cfg.MathInts {
			return smt.IntSort(), true
		}
		return smt.BVSort(32, true), true
	case types.Uint, types.Uint64, types.Uintptr:
		if c.v.cfg.MathInts {
			return smt.IntSort(), true
		}
		return smt.BVSort(64, false), true
	case types.Uint8:
		if c.v.cfg.MathInts {
			return smt.IntSort(), true
		}
		return smt.BVSort(8, false), true
	case types.Uint16:
		if c.v.cfg.MathInts {
			return smt.IntSort(), true
		}
		return smt.BVSort(16, false), true
	case types.Uint32:
		if c.v.cfg.MathInts {
			return smt.IntSort(), true
		}
		return smt.BVSort(32, false), true
	default:
		return smt.Sort{}, false
	}
}

func (c *execCtx) freshSymbolic(smtBase, display string, t types.Type) (Value, error) {
	if sort, ok := c.goTypeToSort(t); ok {
		name := c.uniqueName(smtBase)
		c.decls = append(c.decls, smt.Decl{
			Name:        name,
			DisplayName: display,
			Sort:        sort,
		})
		return Value{
			Kind: ValScalar,
			Type: t,
			Expr: smt.Var(name, sort),
		}, nil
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

func (c *execCtx) addObligation(kind ObligationKind, pos token.Pos, msg string, pc, cond smt.Expr) {
	c.obligations = append(c.obligations, Obligation{
		Kind:     kind,
		Pos:      c.pkg.Fset.Position(pos),
		Message:  msg,
		PathCond: pc,
		Cond:     cond,
	})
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
		if !ok || gd.Tok != token.VAR {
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
						cst.bind(vObj, zv)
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
							ns.bind(vObj, vals[i][j].clone())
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
		op := token.ADD
		if s.Tok == token.DEC {
			op = token.SUB
		}
		lhsVal, statesAfter, err := c.evalExpr(s.X, st)
		if err != nil {
			return nil, err
		}
		var out []*state
		for i, ns := range statesAfter {
			one := smt.Int64Const(1, lhsVal[i].Expr.Sort())
			opStr := "+"
			if op == token.SUB {
				opStr = "-"
			}
			if c.v.cfg.CheckOverflow {
				if noOv, ok := smt.NoOverflow(opStr, lhsVal[i].Expr, one); ok {
					c.addObligation(OblSafety, s.Pos(), fmt.Sprintf("overflow in %s", c.nodeSource(s)), ns.pc, noOv)
				}
			}
			resExpr, err := smt.BinaryOp(opStr, lhsVal[i].Expr, one)
			if err != nil {
				return nil, err
			}
			newVal := Value{Kind: ValScalar, Type: lhsVal[i].Type, Expr: resExpr}
			if err := c.assignLHS(s.X, newVal, ns); err != nil {
				return nil, err
			}
			out = append(out, ns)
		}
		return out, nil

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
				cond := condVals[i].Expr
				if b, isConst := cond.BoolVal(); isConst {
					if b {
						thenOut, err := c.execBlock(s.Body, []*state{cs})
						if err != nil {
							return nil, err
						}
						out = append(out, thenOut...)
					} else if s.Else != nil {
						elseOut, err := c.execStmt(s.Else, []*state{cs})
						if err != nil {
							return nil, err
						}
						out = append(out, elseOut...)
					} else {
						out = append(out, cs)
					}
					continue
				}

				// Fork into then and else paths.
				thenState := cs.clone()
				thenState.pc = smt.And(thenState.pc, cond)
				thenOut, err := c.execBlock(s.Body, []*state{thenState})
				if err != nil {
					return nil, err
				}
				out = append(out, thenOut...)

				elseState := cs.clone()
				elseState.pc = smt.And(elseState.pc, smt.Not(cond))
				if s.Else != nil {
					elseOut, err := c.execStmt(s.Else, []*state{elseState})
					if err != nil {
						return nil, err
					}
					out = append(out, elseOut...)
				} else {
					out = append(out, elseState)
				}
			}
		}
		return out, nil

	case *ast.SwitchStmt:
		return c.execSwitch(s, st)

	case *ast.ForStmt:
		return c.execFor(s, st)

	case *ast.BranchStmt:
		if s.Label != nil {
			return nil, fmt.Errorf("%s: labeled %s is not supported", c.pkg.Fset.Position(s.Pos()), s.Tok)
		}
		switch s.Tok {
		case token.BREAK:
			st.broke = true
		case token.CONTINUE:
			st.continued = true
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

func (c *execCtx) execAssign(s *ast.AssignStmt, st *state) ([]*state, error) {
	// Compound assignments (+=, -=, etc.)
	if s.Tok != token.ASSIGN && s.Tok != token.DEFINE {
		opStr := strings.TrimSuffix(s.Tok.String(), "=")
		lhsVals, states1, err := c.evalExpr(s.Lhs[0], st)
		if err != nil {
			return nil, err
		}
		var out []*state
		for i, s1 := range states1 {
			rhsVals, states2, err := c.evalExpr(s.Rhs[0], s1)
			if err != nil {
				return nil, err
			}
			for j, s2 := range states2 {
				resVal, err := c.applyBinary(opStr, s.Pos(), s, lhsVals[i], rhsVals[j], s2)
				if err != nil {
					return nil, err
				}
				if err := c.assignLHS(s.Lhs[0], resVal, s2); err != nil {
					return nil, err
				}
				out = append(out, s2)
			}
		}
		return out, nil
	}

	rhsValsList, statesAfter, err := c.evalExprList(s.Rhs, st)
	if err != nil {
		return nil, err
	}
	for i, ns := range statesAfter {
		rhsVals := rhsValsList[i]
		if len(rhsVals) != len(s.Lhs) {
			return nil, fmt.Errorf("%s: assignment arity mismatch (%d lhs vs %d rhs)", c.pkg.Fset.Position(s.Pos()), len(s.Lhs), len(rhsVals))
		}
		for j, lhs := range s.Lhs {
			if id, ok := lhs.(*ast.Ident); ok && id.Name == "_" {
				continue
			}
			if s.Tok == token.DEFINE {
				id := lhs.(*ast.Ident)
				if obj, ok := c.pkg.Info.Defs[id].(*types.Var); ok {
					ns.bind(obj, rhsVals[j].clone())
					continue
				}
			}
			if err := c.assignLHS(lhs, rhsVals[j].clone(), ns); err != nil {
				return nil, err
			}
		}
	}
	return statesAfter, nil
}

func (c *execCtx) assignLHS(lhs ast.Expr, val Value, st *state) error {
	switch e := lhs.(type) {
	case *ast.Ident:
		if e.Name == "_" {
			return nil
		}
		if obj, ok := c.pkg.Info.Uses[e].(*types.Var); ok {
			st.setVar(obj, val)
			return nil
		}
		if obj, ok := c.pkg.Info.Defs[e].(*types.Var); ok {
			st.setVar(obj, val)
			return nil
		}
		return fmt.Errorf("cannot assign to identifier %s", e.Name)

	case *ast.StarExpr:
		ptrVals, _, err := c.evalExpr(e.X, st)
		if err != nil {
			return err
		}
		if len(ptrVals) != 1 || ptrVals[0].Kind != ValPtr {
			return fmt.Errorf("cannot dereference non-pointer on LHS")
		}
		st.heap[ptrVals[0].Addr] = val
		return nil

	case *ast.SelectorExpr:
		addr, err := c.lvalueAddr(e.X, st)
		if err != nil {
			return err
		}
		base := st.heap[addr]
		if base.Kind == ValPtr {
			addr = base.Addr
			base = st.heap[addr]
		}
		if base.Kind != ValStruct {
			return fmt.Errorf("field assignment on non-struct")
		}
		updated := base.clone()
		updated.Fields[e.Sel.Name] = val
		st.heap[addr] = updated
		return nil

	case *ast.IndexExpr:
		addr, err := c.lvalueAddr(e.X, st)
		if err != nil {
			return err
		}
		base := st.heap[addr]
		if base.Kind != ValArray {
			return fmt.Errorf("index assignment only supported on arrays")
		}
		idxVals, _, err := c.evalExpr(e.Index, st)
		if err != nil {
			return err
		}
		idx := idxVals[0].Expr
		n := int64(len(base.Elems))
		c.checkArrayBounds(e.Pos(), idx, n, st.pc)
		updated := base.clone()
		for i := 0; i < len(updated.Elems); i++ {
			cond := smt.Eq(idx, smt.Int64Const(int64(i), idx.Sort()))
			updated.Elems[i] = iteValue(cond, val, updated.Elems[i])
		}
		st.heap[addr] = updated
		return nil

	default:
		return fmt.Errorf("%s: unsupported assignment target %T", c.pkg.Fset.Position(lhs.Pos()), lhs)
	}
}

func (c *execCtx) lvalueAddr(expr ast.Expr, st *state) (int, error) {
	switch e := expr.(type) {
	case *ast.Ident:
		if obj, ok := c.pkg.Info.Uses[e].(*types.Var); ok {
			if addr, exists := st.env[obj]; exists {
				return addr, nil
			}
		}
		return 0, fmt.Errorf("cannot take address of %s", e.Name)
	case *ast.StarExpr:
		vals, _, err := c.evalExpr(e.X, st)
		if err != nil {
			return 0, err
		}
		if len(vals) == 1 && vals[0].Kind == ValPtr {
			return vals[0].Addr, nil
		}
		return 0, fmt.Errorf("dereference of non-pointer")
	case *ast.ParenExpr:
		return c.lvalueAddr(e.X, st)
	default:
		vals, _, err := c.evalExpr(expr, st)
		if err != nil {
			return 0, err
		}
		if len(vals) == 1 {
			return st.alloc(vals[0]), nil
		}
		return 0, fmt.Errorf("cannot take address of %T", expr)
	}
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
	var out []*state
	for _, cst := range cur {
		if !cst.active() {
			out = append(out, cst)
			continue
		}
		var tagVals []Value
		var tagStates []*state
		if s.Tag != nil {
			var err error
			tagVals, tagStates, err = c.evalExpr(s.Tag, cst)
			if err != nil {
				return nil, err
			}
		} else {
			tagVals = []Value{{Kind: ValScalar, Expr: smt.BoolConst(true)}}
			tagStates = []*state{cst}
		}

		for ti, ts := range tagStates {
			tagVal := tagVals[ti]
			rem := ts.clone()
			var defaultClause *ast.CaseClause

			for _, stmt := range s.Body.List {
				cc := stmt.(*ast.CaseClause)
				if cc.List == nil {
					defaultClause = cc
					continue
				}
				var matchExprs []smt.Expr
				for _, ce := range cc.List {
					cv, _, err := c.evalExpr(ce, rem)
					if err != nil {
						return nil, err
					}
					eqVal, err := c.applyBinary("==", ce.Pos(), ce, tagVal, cv[0], rem)
					if err != nil {
						return nil, err
					}
					matchExprs = append(matchExprs, eqVal.Expr)
				}
				caseCond := smt.Or(matchExprs...)

				taken := rem.clone()
				taken.pc = smt.And(taken.pc, caseCond)
				bodyOut, err := c.execStmts(cc.Body, []*state{taken})
				if err != nil {
					return nil, err
				}
				for _, bs := range bodyOut {
					bs.broke = false
					out = append(out, bs)
				}

				rem.pc = smt.And(rem.pc, smt.Not(caseCond))
			}

			if defaultClause != nil {
				defOut, err := c.execStmts(defaultClause.Body, []*state{rem})
				if err != nil {
					return nil, err
				}
				for _, ds := range defOut {
					ds.broke = false
					out = append(out, ds)
				}
			} else {
				out = append(out, rem)
			}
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
	if s.Init != nil {
		var err error
		cur, err = c.execStmt(s.Init, cur)
		if err != nil {
			return nil, err
		}
	}

	var exited []*state
	for iter := 0; iter < c.v.cfg.MaxUnwind; iter++ {
		if len(cur) == 0 {
			break
		}
		var enterBody []*state
		for _, cst := range cur {
			if !cst.active() {
				exited = append(exited, cst)
				continue
			}
			if s.Cond == nil {
				enterBody = append(enterBody, cst)
				continue
			}
			condVals, condStates, err := c.evalExpr(s.Cond, cst)
			if err != nil {
				return nil, err
			}
			for i, cs := range condStates {
				cond := condVals[i].Expr
				if b, isConst := cond.BoolVal(); isConst {
					if b {
						enterBody = append(enterBody, cs)
					} else {
						exited = append(exited, cs)
					}
					continue
				}
				// Fork: loop continues vs loop exits.
				contSt := cs.clone()
				contSt.pc = smt.And(contSt.pc, cond)
				enterBody = append(enterBody, contSt)

				exitSt := cs.clone()
				exitSt.pc = smt.And(exitSt.pc, smt.Not(cond))
				exited = append(exited, exitSt)
			}
		}

		if len(enterBody) == 0 {
			cur = nil
			break
		}

		afterBody, err := c.execBlock(s.Body, enterBody)
		if err != nil {
			return nil, err
		}

		var nextIter []*state
		for _, bs := range afterBody {
			if bs.returned || bs.terminated {
				exited = append(exited, bs)
				continue
			}
			if bs.broke {
				bs.broke = false
				exited = append(exited, bs)
				continue
			}
			if bs.continued {
				bs.continued = false
			}
			nextIter = append(nextIter, bs)
		}

		if s.Post != nil && len(nextIter) > 0 {
			nextIter, err = c.execStmt(s.Post, nextIter)
			if err != nil {
				return nil, err
			}
		}
		cur = nextIter
	}

	// Any states still in `cur` exceeded MaxUnwind.
	if len(cur) > 0 {
		c.res.UnwindExceeded = true
		for _, rem := range cur {
			if s.Cond != nil {
				condVals, condStates, err := c.evalExpr(s.Cond, rem)
				if err != nil {
					return nil, err
				}
				for i, cs := range condStates {
					cs.pc = smt.And(cs.pc, smt.Not(condVals[i].Expr))
					exited = append(exited, cs)
				}
			}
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
			v, err := st.getVar(o)
			if err != nil {
				return nil, nil, fmt.Errorf("%s: %w", c.pkg.Fset.Position(e.Pos()), err)
			}
			return []Value{v}, []*state{st}, nil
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
			addr, err := c.lvalueAddr(e.X, st)
			if err != nil {
				return nil, nil, err
			}
			t := c.pkg.Info.Types[e].Type
			return []Value{{Kind: ValPtr, Type: t, Addr: addr}}, []*state{st}, nil
		}
		vals, states, err := c.evalExpr(e.X, st)
		if err != nil {
			return nil, nil, err
		}
		outVals := make([]Value, len(vals))
		for i, v := range vals {
			res, err := smt.UnaryOp(e.Op.String(), v.Expr)
			if err != nil {
				return nil, nil, fmt.Errorf("%s: %w", c.pkg.Fset.Position(e.Pos()), err)
			}
			outVals[i] = Value{Kind: ValScalar, Type: v.Type, Expr: res}
		}
		return outVals, states, nil

	case *ast.StarExpr:
		vals, states, err := c.evalExpr(e.X, st)
		if err != nil {
			return nil, nil, err
		}
		outVals := make([]Value, len(vals))
		for i, v := range vals {
			if v.Kind != ValPtr {
				return nil, nil, fmt.Errorf("%s: dereference of non-pointer", c.pkg.Fset.Position(e.Pos()))
			}
			outVals[i] = states[i].heap[v.Addr]
		}
		return outVals, states, nil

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
		vals, states, err := c.evalExpr(e.X, st)
		if err != nil {
			return nil, nil, err
		}
		outVals := make([]Value, len(vals))
		for i, v := range vals {
			if v.Kind == ValPtr {
				v = states[i].heap[v.Addr]
			}
			if v.Kind != ValStruct {
				return nil, nil, fmt.Errorf("%s: field selection .%s on non-struct", c.pkg.Fset.Position(e.Pos()), e.Sel.Name)
			}
			fv, ok := v.Fields[e.Sel.Name]
			if !ok {
				return nil, nil, fmt.Errorf("%s: struct has no field %s", c.pkg.Fset.Position(e.Pos()), e.Sel.Name)
			}
			outVals[i] = fv
		}
		return outVals, states, nil

	case *ast.IndexExpr:
		baseVals, states1, err := c.evalExpr(e.X, st)
		if err != nil {
			return nil, nil, err
		}
		var outVals []Value
		var outStates []*state
		for i, s1 := range states1 {
			idxVals, states2, err := c.evalExpr(e.Index, s1)
			if err != nil {
				return nil, nil, err
			}
			for j, s2 := range states2 {
				base := baseVals[i]
				if base.Kind != ValArray {
					return nil, nil, fmt.Errorf("%s: indexing only supported on fixed-size arrays", c.pkg.Fset.Position(e.Pos()))
				}
				idx := idxVals[j].Expr
				c.checkArrayBounds(e.Pos(), idx, int64(len(base.Elems)), s2.pc)
				res := base.Elems[0]
				for k := 1; k < len(base.Elems); k++ {
					cond := smt.Eq(idx, smt.Int64Const(int64(k), idx.Sort()))
					res = iteValue(cond, base.Elems[k], res)
				}
				outVals = append(outVals, res)
				outStates = append(outStates, s2)
			}
		}
		return outVals, outStates, nil

	case *ast.CompositeLit:
		return c.evalCompositeLit(e, st)

	case *ast.CallExpr:
		return c.evalCall(e, st)

	default:
		return nil, nil, fmt.Errorf("%s: unsupported expression %T", c.pkg.Fset.Position(expr.Pos()), expr)
	}
}

func (c *execCtx) evalBinary(e *ast.BinaryExpr, st *state) ([]Value, []*state, error) {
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

			savedPC := s1.pc
			if e.Op == token.LAND {
				s1.pc = smt.And(savedPC, lhs.Expr)
			} else {
				s1.pc = smt.And(savedPC, smt.Not(lhs.Expr))
			}
			rhsVals, states2, err := c.evalExpr(e.Y, s1)
			if err != nil {
				return nil, nil, err
			}
			for j, s2 := range states2 {
				s2.pc = savedPC
				comb, err := smt.BinaryOp(e.Op.String(), lhs.Expr, rhsVals[j].Expr)
				if err != nil {
					return nil, nil, err
				}
				outVals = append(outVals, Value{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: comb})
				outStates = append(outStates, s2)
			}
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
	// Struct equality/inequality.
	if lhs.Kind == ValStruct && rhs.Kind == ValStruct && (op == "==" || op == "!=") {
		var eqs []smt.Expr
		for k, lv := range lhs.Fields {
			rv := rhs.Fields[k]
			feq, err := c.applyBinary("==", pos, node, lv, rv, st)
			if err != nil {
				return Value{}, err
			}
			eqs = append(eqs, feq.Expr)
		}
		allEq := smt.And(eqs...)
		if op == "!=" {
			allEq = smt.Not(allEq)
		}
		return Value{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: allEq}, nil
	}

	if lhs.Kind != ValScalar || rhs.Kind != ValScalar {
		return Value{}, fmt.Errorf("%s: unsupported binary op %s on %v and %v", c.pkg.Fset.Position(pos), op, lhs.Kind, rhs.Kind)
	}

	// Division/remainder by zero safety check.
	if op == "/" || op == "%" {
		zero := smt.Int64Const(0, rhs.Expr.Sort())
		c.addObligation(OblSafety, pos, fmt.Sprintf("division by zero in %s", c.nodeSource(node)), st.pc, smt.Neq(rhs.Expr, zero))
	}

	// Optional overflow check for +, -, *.
	if c.v.cfg.CheckOverflow && (op == "+" || op == "-" || op == "*") {
		if noOv, ok := smt.NoOverflow(op, lhs.Expr, rhs.Expr); ok {
			c.addObligation(OblSafety, pos, fmt.Sprintf("arithmetic overflow in %s", c.nodeSource(node)), st.pc, noOv)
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
					cv := curVals[i].clone()
					cv.Fields[fieldName] = vs[j]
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
		for idx, elt := range e.Elts {
			elemIdx := idx
			valExpr := elt
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				tv := c.pkg.Info.Types[kv.Key]
				k64, _ := constant.Int64Val(tv.Value)
				elemIdx = int(k64)
				valExpr = kv.Value
			}
			var nextVals []Value
			var nextStates []*state
			for i, cst := range curStates {
				vs, ss, err := c.evalExpr(valExpr, cst)
				if err != nil {
					return nil, nil, err
				}
				for j, ns := range ss {
					cv := curVals[i].clone()
					cv.Elems[elemIdx] = vs[j]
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
		dstSort, ok := c.goTypeToSort(dstType)
		if !ok {
			return nil, nil, fmt.Errorf("%s: unsupported type conversion to %s", c.pkg.Fset.Position(call.Pos()), dstType)
		}
		argVals, states, err := c.evalExpr(call.Args[0], st)
		if err != nil {
			return nil, nil, err
		}
		out := make([]Value, len(argVals))
		for i, v := range argVals {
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
	if calleeFunc.Pkg() != nil && calleeFunc.Pkg().Name() == "proof" {
		switch calleeFunc.Name() {
		case "Requires", "Assume":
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
				c.addObligation(OblAssert, call.Pos(), msg, ns.pc, argVals[i].Expr)
			}
			return make([]Value, len(states)), states, nil

		case "Cover":
			argVals, states, err := c.evalExpr(call.Args[0], st)
			if err != nil {
				return nil, nil, err
			}
			msg := c.nodeSource(call.Args[0])
			for i, ns := range states {
				c.addObligation(OblCover, call.Pos(), msg, ns.pc, argVals[i].Expr)
			}
			return make([]Value, len(states)), states, nil

		case "Any":
			retType := c.pkg.Info.Types[call].Type
			val, err := c.freshSymbolic("any", fmt.Sprintf("any@%d", c.pkg.Fset.Position(call.Pos()).Line), retType)
			if err != nil {
				return nil, nil, err
			}
			return []Value{val}, []*state{st}, nil
		}
	}

	// 5. Inline user-defined function or method!
	decl, ok := c.pkg.Funcs[calleeFunc]
	if !ok {
		return nil, nil, fmt.Errorf("%s: function %s has no available body to verify", c.pkg.Fset.Position(call.Pos()), calleeFunc.FullName())
	}
	if c.callDepth >= 32 {
		return nil, nil, fmt.Errorf("%s: maximum call depth exceeded calling %s", c.pkg.Fset.Position(call.Pos()), calleeFunc.Name())
	}

	// Evaluate receiver (if method) and arguments.
	var recvVal *Value
	curStates := []*state{st}
	var recvVals []Value
	if recvExpr != nil {
		sig := calleeFunc.Type().(*types.Signature)
		wantPtr := false
		if _, isPtr := sig.Recv().Type().(*types.Pointer); isPtr {
			wantPtr = true
		}
		exprType := c.pkg.Info.Types[recvExpr].Type
		_, hasPtr := exprType.(*types.Pointer)

		if wantPtr && !hasPtr {
			addr, err := c.lvalueAddr(recvExpr, st)
			if err != nil {
				return nil, nil, err
			}
			recvVals = []Value{{Kind: ValPtr, Type: sig.Recv().Type(), Addr: addr}}
		} else {
			var err error
			recvVals, curStates, err = c.evalExpr(recvExpr, st)
			if err != nil {
				return nil, nil, err
			}
			if !wantPtr && hasPtr {
				for i := range recvVals {
					recvVals[i] = curStates[i].heap[recvVals[i].Addr]
				}
			}
		}
	}

	var outVals []Value
	var outStates []*state

	for ri, cs := range curStates {
		if recvVals != nil {
			rv := recvVals[ri]
			recvVal = &rv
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

func (c *execCtx) inlineCall(decl *ast.FuncDecl, recvVal *Value, args []Value, callerState *state) ([]Value, []*state, error) {
	c.callDepth++
	defer func() { c.callDepth-- }()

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
					calleeState.bind(obj, recvVal.clone())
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
					calleeState.bind(obj, args[argIdx].clone())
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
					calleeState.bind(obj, zv)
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
				v, _ := es.getVar(nr)
				items[i] = v
			}
			if len(items) == 1 {
				rv = items[0]
			} else {
				rv = Value{Kind: ValTuple, Items: items}
			}
		}

		// Restore caller's lexical environment while keeping updated heap & pc.
		ns := es.clone()
		ns.env = make(map[*types.Var]int, len(savedEnv))
		for k, v := range savedEnv {
			ns.env[k] = v
		}
		ns.returned = false
		ns.retVals = nil
		ns.broke = false
		ns.continued = false

		outVals = append(outVals, rv)
		outStates = append(outStates, ns)
	}

	return outVals, outStates, nil
}

func (c *execCtx) resolveCallee(fun ast.Expr) (*types.Func, ast.Expr) {
	switch f := fun.(type) {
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
		c.addObligation(OblSafety, call.Pos(), fmt.Sprintf("reachable %s", c.nodeSource(call)), st.pc, smt.BoolConst(false))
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
			if v.Kind != ValArray {
				return nil, nil, fmt.Errorf("%s: %s() only supported on fixed-size arrays", c.pkg.Fset.Position(call.Pos()), name)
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

func (c *execCtx) checkArrayBounds(pos token.Pos, idx smt.Expr, length int64, pc smt.Expr) {
	zero := smt.Int64Const(0, idx.Sort())
	n := smt.Int64Const(length, idx.Sort())
	ge0, _ := smt.BinaryOp(">=", idx, zero)
	ltN, _ := smt.BinaryOp("<", idx, n)
	c.addObligation(OblSafety, pos, fmt.Sprintf("array index out of bounds (len=%d)", length), pc, smt.And(ge0, ltN))
}

func (c *execCtx) constToValue(val constant.Value, t types.Type) (Value, error) {
	sort, ok := c.goTypeToSort(t)
	if !ok {
		return Value{}, fmt.Errorf("unsupported constant type %s", t)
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

func iteValue(cond smt.Expr, thenV, elseV Value) Value {
	switch thenV.Kind {
	case ValScalar:
		return Value{Kind: ValScalar, Type: thenV.Type, Expr: smt.Ite(cond, thenV.Expr, elseV.Expr)}
	case ValStruct:
		fields := make(map[string]Value, len(thenV.Fields))
		for k, tv := range thenV.Fields {
			fields[k] = iteValue(cond, tv, elseV.Fields[k])
		}
		return Value{Kind: ValStruct, Type: thenV.Type, Fields: fields}
	case ValArray:
		elems := make([]Value, len(thenV.Elems))
		for i := range thenV.Elems {
			elems[i] = iteValue(cond, thenV.Elems[i], elseV.Elems[i])
		}
		return Value{Kind: ValArray, Type: thenV.Type, Elems: elems}
	default:
		return thenV
	}
}
