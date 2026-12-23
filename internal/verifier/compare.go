package verifier

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"math/big"
	"slices"
	"strings"
	"time"

	"github.com/cheetahbyte/proof/internal/loader"
	"github.com/cheetahbyte/proof/internal/smt"
)

// Difference is an input on which a changed function behaves differently.
type Difference struct {
	Inputs            []string // "name = value"
	Original, Changed []string // only the results that differ
}

// compare looks for an input that tells mut apart from the original function.
// harmless is true only if it is proven that there is none.
func (v *Verifier) compare(pkg *loader.LoadedPackage, mut *Mutant) (diff *Difference, harmless bool) {
	pointers := 0
	for _, p := range params(pkg, mut.decl) {
		if isPointer(p.typ) {
			pointers++
		}
	}
	variants := []bool{false}
	if pointers > 0 {
		variants = append(variants, true)
	}
	harmless = pointers <= 1 // aliasing between several pointers is not explored
	for _, nilPointers := range variants {
		d, same := v.compareVariant(pkg, mut, nilPointers)
		if d != nil {
			return d, false
		}
		harmless = harmless && same
	}
	return nil, harmless
}

type param struct {
	name string
	typ  types.Type
}

// params lists the receiver, if any, followed by the parameters.
func params(pkg *loader.LoadedPackage, decl *ast.FuncDecl) []param {
	sig := pkg.Info.Defs[decl.Name].Type().(*types.Signature)
	var out []param
	if sig.Recv() != nil {
		out = append(out, param{sig.Recv().Name(), sig.Recv().Type()})
	}
	for i := range sig.Params().Len() {
		out = append(out, param{sig.Params().At(i).Name(), sig.Params().At(i).Type()})
	}
	return out
}

type run struct {
	vals    []Value
	states  []*state
	panics  smt.Expr
	unwound smt.Expr
}

type comparison struct {
	*execCtx
	firstNew int // heap cells above this were allocated by the function
	split    int // c.created[:split] belong to the original run
	pairs    map[[2]int]smt.Expr
	unknown  bool // some value could not be compared
}

func (v *Verifier) compareVariant(pkg *loader.LoadedPackage, mut *Mutant, nilPointers bool) (*Difference, bool) {
	c := &comparison{execCtx: v.newCtx(pkg), pairs: make(map[[2]int]smt.Expr)}
	init := newState()
	type cell struct {
		name string
		addr int
	}
	var cells []cell
	var args []Value
	for i, p := range params(pkg, mut.decl) {
		if p.name == "" || p.name == "_" {
			p.name = fmt.Sprintf("arg%d", i)
		}
		if !isPointer(p.typ) {
			val, err := c.freshSymbolic(p.name, p.name, p.typ)
			if err != nil {
				return nil, false
			}
			args = append(args, val)
			continue
		}
		if nilPointers {
			args = append(args, Value{Kind: ValNil, Type: p.typ})
			continue
		}
		val, err := c.freshSymbolic(p.name, p.name, elemType(p.typ))
		if err != nil {
			return nil, false
		}
		addr := init.alloc(val)
		cells = append(cells, cell{p.name, addr})
		args = append(args, ptrTo(loc{addr: addr}, p.typ))
	}
	c.firstNew = *init.nextAddr

	var recv *Value
	if mut.decl.Recv != nil {
		recv, args = &args[0], args[1:]
	}
	original, err := c.runFunc(mut.decl, recv, args, init)
	if err != nil {
		return nil, false
	}
	c.split = len(c.created)
	undo := mut.apply()
	changed, err := c.runFunc(mut.decl, recv, args, init)
	undo()
	if err != nil || c.nondeterministic {
		return nil, false
	}

	differs := smt.Or(
		smt.And(original.panics, smt.Not(changed.panics)),
		smt.And(changed.panics, smt.Not(original.panics)))
	for i, a := range original.states {
		for j, b := range changed.states {
			same := c.same(original.vals[i], changed.vals[j])
			for _, cl := range cells {
				same = smt.And(same, c.same(a.heap[cl.addr], b.heap[cl.addr]))
			}
			differs = smt.Or(differs, smt.And(a.pc, b.pc, smt.Not(same)))
		}
	}
	if c.unknown {
		return nil, false
	}
	unwound := c.shareExpr(smt.Or(original.unwound, changed.unwound))
	differs = c.shareExpr(smt.And(differs, smt.Not(unwound)))

	// Name the outcomes so the solver reports them along with the inputs.
	nOutputs := 0
	output := func(label string, e smt.Expr, format func(string) string) {
		nOutputs++
		c.decls = append(c.decls, smt.Decl{Name: fmt.Sprintf("out!%d", nOutputs), DisplayName: label, Sort: e.Sort(), Def: e.SMT(), Format: format})
	}
	var labels []string
	for side, r := range []run{original, changed} {
		var order []string
		merged := make(map[string]leaf)
		for i, st := range r.states {
			leaves := c.resultLeaves(mut.decl, r.vals[i])
			for _, cl := range cells {
				leaves = append(leaves, c.leaves(cl.name, st.heap[cl.addr])...)
			}
			for _, l := range leaves {
				old, ok := merged[l.label]
				if !ok {
					order = append(order, l.label)
				} else if old.expr.Sort() == l.expr.Sort() {
					l.expr = c.shareExpr(smt.Ite(st.pc, l.expr, old.expr))
				}
				merged[l.label] = l
			}
		}
		for _, label := range order {
			output(fmt.Sprintf("%d|%s", side, label), merged[label].expr, merged[label].format)
			if !slices.Contains(labels, label) {
				labels = append(labels, label)
			}
		}
		output(fmt.Sprintf("%d|panics", side), r.panics, nil)
	}
	c.describeStrings()

	model, status := c.readableModel(differs)
	switch status {
	case smt.StatusSat:
		return describe(c.decls, model, labels), false
	case smt.StatusUnsat:
		chk, err := c.checkSat(unwound)
		return nil, err == nil && chk.Status == smt.StatusUnsat
	}
	return nil, false
}

func (c *comparison) runFunc(decl *ast.FuncDecl, recv *Value, args []Value, init *state) (run, error) {
	c.obligations, c.oblIdx = nil, make(map[oblKey]int)
	vals, states, err := c.inlineCall(decl, recv, args, init.clone())
	r := run{vals: vals, states: states, panics: smt.BoolConst(false), unwound: smt.BoolConst(false)}
	for _, ob := range c.obligations {
		switch ob.Kind {
		case OblSafety:
			r.panics = smt.Or(append([]smt.Expr{r.panics}, ob.Cases...)...)
		case OblUnwind:
			r.unwound = smt.Or(append([]smt.Expr{r.unwound}, ob.Cases...)...)
		}
	}
	r.panics, r.unwound = c.shareExpr(r.panics), c.shareExpr(r.unwound)
	return r, err
}

// same compares a value from the original run with one from the changed run.
func (c *comparison) same(a, b Value) smt.Expr {
	isPtr := func(v Value) bool { return v.Kind == ValPtr || v.Kind == ValNil }
	eq := smt.BoolConst(true)
	switch {
	case isPtr(a) && isPtr(b):
		if a.Kind == ValPtr && b.Kind == ValPtr && (a.Addr > c.firstNew || b.Addr > c.firstNew) {
			c.unknown = true // new allocations have no common identity
		}
		return ptrEq(a, b)
	case a.Kind != b.Kind || a.Kind == ValBoxed:
		c.unknown = true
	case a.Kind == ValError:
		return c.sameError(a.Expr, b.Expr, c.split, len(c.created))
	case a.Kind == ValStruct:
		for _, name := range fieldNames(a) {
			eq = smt.And(eq, c.same(a.Fields[name], b.Fields[name]))
		}
	case a.Kind == ValArray:
		for i := range a.Elems {
			eq = smt.And(eq, c.same(a.Elems[i], b.Elems[i]))
		}
	case a.Kind == ValTuple:
		for i := range a.Items {
			eq = smt.And(eq, c.same(a.Items[i], b.Items[i]))
		}
	default:
		return smt.Eq(a.Expr, b.Expr)
	}
	return eq
}

// sameError treats errors created by the same call with the same operands as
// equal, since each run creates its own. Operands are older than the error, so
// the bounds shrink and the recursion ends.
func (c *comparison) sameError(a, b smt.Expr, maxA, maxB int) smt.Expr {
	res := smt.Eq(a, b)
	for i := 0; i < maxA; i++ {
		for j := c.split; j < maxB; j++ {
			x, y := c.created[i], c.created[j]
			here := smt.And(smt.Eq(a, errorValue(x.id).Expr), smt.Eq(b, errorValue(y.id).Expr))
			if possible, ok := here.BoolVal(); x.pos != y.pos || ok && !possible {
				continue
			}
			key := [2]int{i, j}
			args, ok := c.pairs[key]
			if !ok {
				args = smt.BoolConst(true)
				for k := range x.args {
					if x.args[k].Kind == ValError && y.args[k].Kind == ValError {
						args = smt.And(args, c.sameError(x.args[k].Expr, y.args[k].Expr, i, j))
					} else {
						args = smt.And(args, c.same(x.args[k], y.args[k]))
					}
				}
				args = c.shareExpr(args)
				c.pairs[key] = args
			}
			res = smt.Or(res, smt.And(here, args))
		}
	}
	return c.shareExpr(res)
}

type leaf struct {
	label  string
	expr   smt.Expr
	format func(string) string
}

func (c *comparison) resultLeaves(decl *ast.FuncDecl, v Value) []leaf {
	results := c.pkg.Info.Defs[decl.Name].Type().(*types.Signature).Results()
	items := []Value{v}
	if results.Len() == 0 {
		return nil
	} else if results.Len() > 1 {
		items = v.Items
	}
	var out []leaf
	used := make(map[string]int)
	for i, item := range items {
		r := results.At(i)
		label := r.Name()
		if label == "" || label == "_" {
			label = types.TypeString(r.Type(), func(*types.Package) string { return "" })
			if _, basic := r.Type().(*types.Basic); basic {
				label = "result"
			}
		}
		if used[label]++; used[label] > 1 {
			label = fmt.Sprintf("%s#%d", label, used[label])
		}
		out = append(out, c.leaves(label, item)...)
	}
	return out
}

func (c *comparison) leaves(label string, v Value) []leaf {
	var out []leaf
	switch v.Kind {
	case ValScalar:
		out = append(out, leaf{label, v.Expr, nil})
	case ValString:
		out = append(out, leaf{label, v.Expr, c.formatString})
	case ValTime:
		out = append(out, leaf{label, v.Expr, formatInstant})
	case ValError:
		out = append(out, leaf{label, v.Expr, c.formatError})
	case ValPtr, ValNil:
		out = append(out, leaf{label + " == nil", smt.BoolConst(v.Kind == ValNil), nil})
	case ValStruct:
		for _, name := range fieldNames(v) {
			out = append(out, c.leaves(label+"."+name, v.Fields[name])...)
		}
	case ValArray:
		for i, e := range v.Elems {
			out = append(out, c.leaves(fmt.Sprintf("%s[%d]", label, i), e)...)
		}
	}
	return out
}

func (c *comparison) formatError(raw string) string {
	nameOf := func(e smt.Expr) string {
		for obj, v := range c.sentinels {
			if eq, ok := smt.Eq(e, v.Expr).BoolVal(); ok && eq {
				return obj.Name()
			}
		}
		return ""
	}
	id, ok := new(big.Int).SetString(raw, 10)
	if !ok {
		return raw
	}
	if id.Sign() == 0 {
		return "nil"
	}
	if name := nameOf(smt.IntConst(id, errorSort)); name != "" {
		return name
	}
	for _, e := range c.created {
		if id.Cmp(big.NewInt(int64(e.id))) != 0 {
			continue
		}
		text := fmt.Sprintf("error from line %d", c.pkg.Fset.Position(e.pos).Line)
		for _, w := range c.wraps {
			for _, inner := range w.errs {
				if name := nameOf(inner); w.id == e.id && name != "" {
					text += " wrapping " + name
				}
			}
		}
		return text
	}
	return "some error"
}

// readableModel prefers small numbers, round times and ordinary strings, which
// are easier to understand than the arbitrary values a solver picks.
func (c *comparison) readableModel(cond smt.Expr) (map[string]string, smt.Status) {
	numbers, times, text := smt.BoolConst(true), smt.BoolConst(true), smt.BoolConst(true)
	between := func(x smt.Expr, lo, hi int64) smt.Expr {
		return smt.And(mustOp(">=", x, smt.Int64Const(lo, x.Sort())), mustOp("<=", x, smt.Int64Const(hi, x.Sort())))
	}
	noon := big.NewInt(time.Date(2026, 1, 1, 12, 0, 0, 0, time.UTC).Unix() - time.Time{}.Unix())
	for _, d := range slices.Clone(c.decls) {
		x := smt.Var(d.Name, d.Sort)
		switch {
		case d.Def != "" || len(d.Params) > 0 || d.Sort.Kind == smt.SortBool:
		case slices.ContainsFunc(c.strs.inputs, func(in smt.Decl) bool { return in.Name == d.Name }):
			text = smt.And(text, mustOp(">=", x, stringID(len(c.strs.consts))), between(c.unaryString("len", x), 1, 100))
		case c.times[d.Name]:
			var choices []smt.Expr
			for offset := range int64(3) {
				sec := new(big.Int).Add(noon, big.NewInt(offset))
				choices = append(choices, smt.Eq(x, smt.IntConst(sec.Mul(sec, big.NewInt(int64(time.Second))), d.Sort)))
			}
			times = smt.And(times, smt.Or(choices...))
		default:
			numbers = smt.And(numbers, between(x, 0, 100))
		}
	}
	for _, prefer := range []smt.Expr{smt.And(numbers, times, text), smt.And(numbers, times), times} {
		if chk, err := c.checkSat(smt.And(cond, prefer)); err == nil && chk.Status == smt.StatusSat {
			return chk.Model, chk.Status
		}
	}
	chk, err := c.checkSat(cond)
	if err != nil {
		return nil, smt.StatusUnknown
	}
	return chk.Model, chk.Status
}

func describe(decls []smt.Decl, model map[string]string, labels []string) *Difference {
	d := &Difference{}
	for _, in := range decls {
		val, ok := model[in.DisplayName]
		if !ok || strings.HasPrefix(in.Name, "out!") || strings.HasPrefix(val, "some string") {
			continue
		}
		d.Inputs = append(d.Inputs, in.DisplayName+" = "+val)
	}
	a, b := model["0|panics"] == "true", model["1|panics"] == "true"
	for _, label := range labels {
		x, y := model["0|"+label], model["1|"+label]
		if x == y && !a && !b {
			continue
		}
		if !a {
			d.Original = append(d.Original, label+" = "+x)
		}
		if !b {
			d.Changed = append(d.Changed, label+" = "+y)
		}
	}
	if a {
		d.Original = []string{"panics"}
	}
	if b {
		d.Changed = []string{"panics"}
	}
	return d
}

// createdError records an errors.New or fmt.Errorf call.
type createdError struct {
	id   int
	pos  token.Pos
	args []Value
}
