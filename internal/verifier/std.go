package verifier

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/types"
	"math/big"
	"strings"
	"time"

	"github.com/cheetahbyte/proof/internal/smt"
)

// Errors are identities: 0 is nil and every errors.New or fmt.Errorf result is a distinct
// constant. Other concrete types stored in an error become ValBoxed, about
// which only non-nilness is known.
var errorSort = smt.BVSort(64, false)

var errorType = types.Universe.Lookup("error").Type()

func isErrorType(t types.Type) bool { return t != nil && types.Identical(t, errorType) }

func errorValue(id int) Value {
	return Value{Kind: ValError, Type: errorType, Expr: smt.Int64Const(int64(id), errorSort)}
}

func (c *execCtx) newError() Value {
	c.lastError++
	return errorValue(c.lastError)
}

// coerce applies the implicit conversion of storing v in a location of type t.
// Typing nil here keeps a nil pointer inside an error distinct from a nil error.
func coerce(v Value, t types.Type) Value {
	if t == nil {
		return v
	}
	untypedNil := v.Kind == ValNil && v.Type == nil
	if isErrorType(t) {
		switch {
		case v.Kind == ValError || v.Kind == ValBoxed:
			return v
		case untypedNil:
			return errorValue(0)
		}
		return Value{Kind: ValBoxed, Type: t}
	}
	if untypedNil {
		v.Type = t
	}
	return v
}

// sentinel evaluates a package-level error that is only ever set by errors.New.
func (c *execCtx) sentinel(id *ast.Ident, obj *types.Var) (Value, error) {
	init := c.pkg.Globals[obj]
	call, _ := init.(*ast.CallExpr)
	if !isErrorType(obj.Type()) || call == nil {
		return Value{}, c.errorf(id.Pos(), "%s is not a local variable (the only supported package-level variables are errors set by errors.New)", id.Name)
	}
	if fn, _ := c.resolveCallee(call.Fun); fn == nil || fn.FullName() != "errors.New" {
		return Value{}, c.errorf(id.Pos(), "package-level error %s is not initialized with errors.New", id.Name)
	}
	if c.pkg.Mutated[obj] {
		return Value{}, c.errorf(id.Pos(), "package-level error %s is reassigned or has its address taken", id.Name)
	}
	v, ok := c.sentinels[obj]
	if !ok {
		v = c.newError()
		c.sentinels[obj] = v
	}
	return v, nil
}

func isTimeType(t types.Type) bool {
	n, ok := types.Unalias(t).(*types.Named)
	return ok && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == "time" && n.Obj().Name() == "Time"
}

// timeSort holds nanoseconds since the zero time, which overflow 64 bits.
func (c *execCtx) timeSort() smt.Sort {
	if c.v.cfg.MathInts {
		return smt.IntSort()
	}
	return smt.BVSort(128, true)
}

// maxInstant keeps inputs within 2^62 seconds of the zero time, where Go's own arithmetic cannot wrap.
var maxInstant = new(big.Int).Mul(new(big.Int).Lsh(big.NewInt(1), 62), big.NewInt(int64(time.Second)))

func (c *execCtx) freshTime(smtBase, display string, t types.Type) (Value, error) {
	sort := c.timeSort()
	name := c.uniqueName(smtBase)
	c.decls = append(c.decls, smt.Decl{Name: name, DisplayName: display, Sort: sort, Format: formatInstant})
	c.times[name] = true
	x := smt.Var(name, sort)
	lo, err := smt.BinaryOp(">=", x, smt.IntConst(new(big.Int).Neg(maxInstant), sort))
	if err != nil {
		return Value{}, err
	}
	hi, err := smt.BinaryOp("<=", x, smt.IntConst(maxInstant, sort))
	if err != nil {
		return Value{}, err
	}
	c.assumptions = append(c.assumptions, lo, hi)
	return Value{Kind: ValTime, Type: t, Expr: x}, nil
}

func formatInstant(raw string) string {
	ns, ok := new(big.Int).SetString(raw, 10)
	if !ok {
		return raw
	}
	sec, rem := new(big.Int).DivMod(ns, big.NewInt(int64(time.Second)), new(big.Int))
	const maxDisplay = 9998 * 365 * 24 * 60 * 60
	if ns.Sign() < 0 || sec.Cmp(big.NewInt(maxDisplay)) > 0 {
		return fmt.Sprintf("time.Time{} %+dns", ns)
	}
	return time.Unix(time.Time{}.Unix()+sec.Int64(), rem.Int64()).UTC().Format(time.RFC3339Nano)
}

// evalStd models the supported standard library functions.
func (c *execCtx) evalStd(call *ast.CallExpr, callee *types.Func, recv ast.Expr, st *state) (vals []Value, states []*state, handled bool, err error) {
	if callee.Pkg() == nil {
		return nil, nil, false, nil
	}
	name := callee.FullName()
	switch name {
	case "time.Now": // any instant: successive readings are not assumed to be ordered
		c.nondeterministic = true
		line := c.pkg.Fset.Position(call.Pos()).Line
		v, err := c.freshTime("now", c.uniqueDisplay(fmt.Sprintf("now@%d", line)), callee.Type().(*types.Signature).Results().At(0).Type())
		return []Value{v}, []*state{st}, true, err

	case "errors.New", "fmt.Errorf", "errors.Is",
		"(time.Time).Before", "(time.Time).After", "(time.Time).Equal", "(time.Time).Compare",
		"(time.Time).IsZero", "(time.Time).Add", "(time.Time).Sub":
	default:
		if unaryStringFuncs[name] == nil && binaryStringFuncs[name] == nil {
			return nil, nil, false, nil
		}
	}
	if call.Ellipsis.IsValid() {
		return nil, nil, true, c.errorf(call.Pos(), "passing a slice with ... is not supported")
	}

	recvVals, recvStates := []Value{{}}, []*state{st}
	if recv != nil {
		if recvVals, recvStates, err = c.evalReceiver(call.Fun, recv, callee, st); err != nil {
			return nil, nil, true, err
		}
	}
	for i, rs := range recvStates {
		argLists, argStates := [][]Value{nil}, []*state{rs}
		if len(call.Args) > 0 {
			if argLists, argStates, err = c.evalExprList(call.Args, rs); err != nil {
				return nil, nil, true, err
			}
		}
		for j, as := range argStates {
			var v Value
			if name == "fmt.Errorf" {
				v, err = c.newErrorf(call, argLists[j])
			} else {
				v, err = c.applyStd(name, recvVals[i], argLists[j])
			}
			if err != nil {
				return nil, nil, true, c.errorf(call.Pos(), "%s: %w", c.nodeSource(call), err)
			}
			if name == "errors.New" || name == "fmt.Errorf" {
				c.created = append(c.created, createdError{c.lastError, call.Pos(), argLists[j]})
			}
			vals = append(vals, v)
			states = append(states, as)
		}
	}
	return vals, states, true, nil
}

func (c *execCtx) applyStd(name string, recv Value, args []Value) (Value, error) {
	boolean := func(e smt.Expr, err error) (Value, error) {
		return Value{Kind: ValScalar, Type: types.Typ[types.Bool], Expr: e}, err
	}
	if unaryStringFuncs[name] != nil {
		res := c.unaryString(name, args[0].Expr)
		if res.Sort() == stringSort {
			return Value{Kind: ValString, Type: types.Typ[types.String], Expr: res}, nil
		}
		return boolean(res, nil)
	}
	if binaryStringFuncs[name] != nil {
		return boolean(c.binaryString(name, args[0].Expr, args[1].Expr), nil)
	}
	if name == "errors.New" {
		return c.newError(), nil
	}
	if name == "errors.Is" {
		a, b := coerce(args[0], errorType), coerce(args[1], errorType)
		if a.Kind != ValError || b.Kind != ValError {
			return Value{}, fmt.Errorf("only errors created by errors.New or fmt.Errorf are supported")
		}
		return boolean(c.errorIs(a.Expr, b.Expr), nil)
	}

	t := recv.Expr
	sort := c.timeSort()
	switch name {
	case "(time.Time).Before":
		return boolean(smt.BinaryOp("<", t, args[0].Expr))
	case "(time.Time).After":
		return boolean(smt.BinaryOp(">", t, args[0].Expr))
	case "(time.Time).Equal":
		return boolean(smt.Eq(t, args[0].Expr), nil)
	case "(time.Time).IsZero":
		return boolean(smt.Eq(t, smt.Int64Const(0, sort)), nil)
	case "(time.Time).Add":
		sum, err := smt.BinaryOp("+", t, smt.CastBV(args[0].Expr, sort))
		return Value{Kind: ValTime, Type: recv.Type, Expr: sum}, err
	}

	intSort, _ := c.goTypeToSort(types.Typ[types.Int64])
	if name == "(time.Time).Compare" {
		lt, err := smt.BinaryOp("<", t, args[0].Expr)
		num := func(v int64) smt.Expr { return smt.Int64Const(v, intSort) }
		return Value{Kind: ValScalar, Type: types.Typ[types.Int],
			Expr: smt.Ite(lt, num(-1), smt.Ite(smt.Eq(t, args[0].Expr), num(0), num(1)))}, err
	}

	// Sub saturates at the limits of Duration.
	diff, err := smt.BinaryOp("-", t, args[0].Expr)
	if err != nil {
		return Value{}, err
	}
	lo, hi := smt.BVSort(64, true).Range()
	under, err := smt.BinaryOp("<", diff, smt.IntConst(lo, sort))
	if err != nil {
		return Value{}, err
	}
	over, err := smt.BinaryOp(">", diff, smt.IntConst(hi, sort))
	return Value{Kind: ValScalar, Type: types.Typ[types.Int64],
		Expr: smt.Ite(under, smt.IntConst(lo, intSort), smt.Ite(over, smt.IntConst(hi, intSort), smt.CastBV(diff, intSort)))}, err
}

// wrapped records what the error with identity id, created by fmt.Errorf, wraps.
type wrapped struct {
	id   int
	errs []smt.Expr
}

// errorIs follows wrapping. Errors only wrap older ones, so each wrapper needs
// just the results of the wrappers before it.
func (c *execCtx) errorIs(err, target smt.Expr) smt.Expr {
	matches := make([]smt.Expr, 0, len(c.wraps))
	is := func(e smt.Expr) smt.Expr {
		res := smt.Eq(e, target)
		for i, m := range matches {
			res = smt.Or(res, smt.And(smt.Eq(e, errorValue(c.wraps[i].id).Expr), m))
		}
		return c.shareExpr(res)
	}
	for _, w := range c.wraps {
		m := smt.BoolConst(false)
		for _, e := range w.errs {
			m = smt.Or(m, is(e))
		}
		matches = append(matches, m)
	}
	nilTarget := smt.Eq(target, smt.Int64Const(0, errorSort))
	return smt.Ite(nilTarget, smt.Eq(err, target), is(err))
}

// newErrorf models fmt.Errorf: a new error that wraps its %w operands.
func (c *execCtx) newErrorf(call *ast.CallExpr, args []Value) (Value, error) {
	tv := c.pkg.Info.Types[call.Args[0]]
	if tv.Value == nil {
		return Value{}, fmt.Errorf("the format must be a constant")
	}
	verbs, operands, err := wrapVerbs(constant.StringVal(tv.Value))
	if err != nil {
		return Value{}, err
	}
	if operands != len(args)-1 {
		return Value{}, fmt.Errorf("format expects %d operands, got %d", operands, len(args)-1)
	}
	var errs []smt.Expr
	for _, i := range verbs {
		v := args[i+1]
		if v.Kind == ValNil && v.Type == nil {
			v = errorValue(0)
		}
		if v.Kind != ValError {
			return Value{}, fmt.Errorf("%%w is only supported for errors created by errors.New or fmt.Errorf")
		}
		errs = append(errs, c.shareExpr(v.Expr))
	}
	res := c.newError()
	if len(errs) > 0 {
		c.wraps = append(c.wraps, wrapped{c.lastError, errs})
	}
	return res, nil
}

// wrapVerbs returns the operand indices of %w verbs and the operand count.
func wrapVerbs(format string) (wraps []int, operands int, err error) {
	for i := 0; i < len(format); i++ {
		if format[i] != '%' {
			continue
		}
		i++
		for i < len(format) && strings.IndexByte("+-# 0123456789.", format[i]) >= 0 {
			i++
		}
		if i == len(format) || format[i] == '*' || format[i] == '[' {
			return nil, 0, fmt.Errorf("unsupported format %q", format)
		}
		switch format[i] {
		case '%':
			continue
		case 'w':
			wraps = append(wraps, operands)
		}
		operands++
	}
	return wraps, operands, nil
}

// errorEq compares two error values; ok is false if the result is not modelled.
func errorEq(a, b Value) (eq smt.Expr, ok bool) {
	if a.Kind == ValError && b.Kind == ValError {
		return smt.Eq(a.Expr, b.Expr), true
	}
	isNil := func(v Value) bool {
		if v.Kind != ValError {
			return false
		}
		same, known := smt.Eq(v.Expr, smt.Int64Const(0, errorSort)).BoolVal()
		return known && same
	}
	if a.Kind == ValBoxed && isNil(b) || b.Kind == ValBoxed && isNil(a) {
		return smt.BoolConst(false), true
	}
	return smt.Expr{}, false
}
