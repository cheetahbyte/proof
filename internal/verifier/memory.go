package verifier

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"

	"github.com/cheetahbyte/proof/internal/smt"
)

// Heap values are immutable: every write rebuilds the spine it touches, so
// states and values can be copied shallowly.

// step selects a struct field (by name) or an array element (by 64-bit index).
type step struct {
	field string
	idx   smt.Expr
}

func (s step) isField() bool { return s.field != "" }

// loc is a storage location: a heap cell plus a path into it.
type loc struct {
	addr int
	path []step
}

func (l loc) extend(s step) loc {
	return loc{addr: l.addr, path: append(l.path[:len(l.path):len(l.path)], s)}
}

func (v Value) loc() loc { return loc{addr: v.Addr, path: v.Path} }

func ptrTo(l loc, t types.Type) Value {
	return Value{Kind: ValPtr, Type: t, Addr: l.addr, Path: l.path}
}

func project(v Value, s step) (Value, error) {
	if s.isField() {
		fv, ok := v.Fields[s.field]
		if v.Kind != ValStruct || !ok {
			return Value{}, fmt.Errorf("value has no field %s", s.field)
		}
		return fv, nil
	}
	if v.Kind != ValArray || len(v.Elems) == 0 {
		return Value{}, fmt.Errorf("cannot index this value")
	}
	res := v.Elems[len(v.Elems)-1]
	for k := len(v.Elems) - 2; k >= 0; k-- {
		var err error
		res, err = iteValue(smt.Eq(s.idx, indexConst(k)), v.Elems[k], res)
		if err != nil {
			return Value{}, err
		}
	}
	return res, nil
}

func updated(base Value, path []step, val Value) (Value, error) {
	if len(path) == 0 {
		return coerce(val, base.Type), nil
	}
	s, rest := path[0], path[1:]
	if s.isField() {
		old, err := project(base, s)
		if err != nil {
			return Value{}, err
		}
		nv, err := updated(old, rest, val)
		if err != nil {
			return Value{}, err
		}
		return base.withField(s.field, nv), nil
	}
	if base.Kind != ValArray {
		return Value{}, fmt.Errorf("cannot index this value")
	}
	elems := make([]Value, len(base.Elems))
	for k, old := range base.Elems {
		nv, err := updated(old, rest, val)
		if err != nil {
			return Value{}, err
		}
		if elems[k], err = iteValue(smt.Eq(s.idx, indexConst(k)), nv, old); err != nil {
			return Value{}, err
		}
	}
	base.Elems = elems
	return base, nil
}

func (v Value) withField(name string, fv Value) Value {
	fields := make(map[string]Value, len(v.Fields))
	for k, old := range v.Fields {
		fields[k] = old
	}
	fields[name] = fv
	v.Fields = fields
	return v
}

func (s *state) load(l loc) (Value, error) {
	v := s.heap[l.addr]
	for _, st := range l.path {
		var err error
		if v, err = project(v, st); err != nil {
			return Value{}, err
		}
	}
	return v, nil
}

func (c *execCtx) store(st *state, l loc, val Value) error {
	nv, err := updated(st.heap[l.addr], l.path, c.share(val))
	if err != nil {
		return err
	}
	st.heap[l.addr] = c.share(nv)
	return nil
}

func (c *execCtx) bind(st *state, v *types.Var, val Value) {
	st.env[v] = st.alloc(c.share(coerce(val, v.Type())))
}

const shareThreshold = 200

// share names large terms, since expressions are strings and reuse would
// otherwise grow scripts exponentially.
func (c *execCtx) share(v Value) Value {
	switch v.Kind {
	case ValScalar, ValError, ValTime, ValString:
		v.Expr = c.shareExpr(v.Expr)
	case ValStruct:
		fields := make(map[string]Value, len(v.Fields))
		for _, name := range fieldNames(v) {
			fields[name] = c.share(v.Fields[name])
		}
		v.Fields = fields
	case ValArray:
		elems := make([]Value, len(v.Elems))
		for i, e := range v.Elems {
			elems[i] = c.share(e)
		}
		v.Elems = elems
	case ValTuple:
		items := make([]Value, len(v.Items))
		for i, it := range v.Items {
			items[i] = c.share(it)
		}
		v.Items = items
	}
	return v
}

func (c *execCtx) shareExpr(e smt.Expr) smt.Expr {
	if len(e.SMT()) <= shareThreshold {
		return e
	}
	name, ok := c.shared[e.SMT()]
	if !ok {
		name = fmt.Sprintf("d!%d", len(c.shared))
		c.shared[e.SMT()] = name
		c.decls = append(c.decls, smt.Decl{Name: name, Sort: e.Sort(), Def: e.SMT()})
	}
	return smt.Var(name, e.Sort())
}

func fieldNames(v Value) []string {
	st := v.Type.Underlying().(*types.Struct)
	names := make([]string, st.NumFields())
	for i := range names {
		names[i] = st.Field(i).Name()
	}
	return names
}

// Indices are compared at 64 bits so lengths beyond a narrow index type do not wrap.
var indexSort = smt.BVSort(64, true)

func indexConst(k int) smt.Expr { return smt.Int64Const(int64(k), indexSort) }

// boundedIndex checks idx against [0, n) and normalizes it to indexSort.
func (c *execCtx) boundedIndex(pos token.Pos, idx smt.Expr, n int, st *state) smt.Expr {
	sort := idx.Sort()
	if sort.Kind == smt.SortBV {
		sort = smt.BVSort(64, sort.Signed)
		idx = smt.CastBV(idx, sort)
	}
	ge0, _ := smt.BinaryOp(">=", idx, smt.Int64Const(0, sort))
	ltN, _ := smt.BinaryOp("<", idx, smt.Int64Const(int64(n), sort))
	c.require(st, pos, fmt.Sprintf("array index out of bounds (len=%d)", n), smt.And(ge0, ltN))
	return smt.CastBV(idx, indexSort)
}

// deref returns the target of a pointer; ok is false when the path ends in a nil dereference.
func (c *execCtx) deref(pos token.Pos, v Value, st *state) (l loc, ok bool, err error) {
	switch v.Kind {
	case ValPtr:
		return v.loc(), true, nil
	case ValNil:
		c.addObligation(OblSafety, pos, "nil pointer dereference", st.pc)
		return loc{}, false, nil
	}
	return loc{}, false, c.errorf(pos, "dereference of non-pointer")
}

type located struct {
	loc loc
	st  *state
}

func isPointer(t types.Type) bool {
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

func elemType(t types.Type) types.Type {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		return p.Elem()
	}
	return t
}

// locateBase resolves the object that a selector or index applies to,
// following one pointer if x is a pointer.
func (c *execCtx) locateBase(x ast.Expr, st *state) ([]located, error) {
	if !isPointer(c.pkg.Info.Types[x].Type) {
		return c.locate(x, st)
	}
	vals, states, err := c.evalExpr(x, st)
	if err != nil {
		return nil, err
	}
	var out []located
	for i, s := range states {
		l, ok, err := c.deref(x.Pos(), vals[i], s)
		if err != nil {
			return nil, err
		}
		if ok {
			out = append(out, located{l, s})
		}
	}
	return out, nil
}

// locate resolves an addressable expression, once per path it may fork into.
func (c *execCtx) locate(expr ast.Expr, st *state) ([]located, error) {
	switch e := expr.(type) {
	case *ast.ParenExpr:
		return c.locate(e.X, st)

	case *ast.Ident:
		obj, _ := c.pkg.Info.ObjectOf(e).(*types.Var)
		addr, ok := st.env[obj]
		if !ok {
			return nil, c.errorf(e.Pos(), "%s is not a local variable (package-level state is not supported)", e.Name)
		}
		return []located{{loc{addr: addr}, st}}, nil

	case *ast.StarExpr:
		return c.locateBase(e.X, st)

	case *ast.SelectorExpr:
		sel, ok := c.pkg.Info.Selections[e]
		if !ok || sel.Kind() != types.FieldVal {
			return nil, c.errorf(e.Pos(), "cannot take the location of %s", c.nodeSource(e))
		}
		bases, err := c.locateBase(e.X, st)
		if err != nil {
			return nil, err
		}
		return c.walkFields(e.Pos(), bases, elemType(sel.Recv()), sel.Index())

	case *ast.IndexExpr:
		arr, ok := elemType(c.pkg.Info.Types[e.X].Type).Underlying().(*types.Array)
		if !ok {
			return nil, c.errorf(e.Pos(), "indexing is only supported on fixed-size arrays")
		}
		bases, err := c.locateBase(e.X, st)
		if err != nil {
			return nil, err
		}
		var out []located
		for _, b := range bases {
			idxVals, states, err := c.evalExpr(e.Index, b.st)
			if err != nil {
				return nil, err
			}
			for i, s := range states {
				idx := c.boundedIndex(e.Pos(), idxVals[i].Expr, int(arr.Len()), s)
				out = append(out, located{b.loc.extend(step{idx: c.shareExpr(idx)}), s})
			}
		}
		return out, nil

	case *ast.CompositeLit, *ast.CallExpr: // not addressable in Go; reads use a temporary
		vals, states, err := c.evalExpr(e, st)
		if err != nil {
			return nil, err
		}
		out := make([]located, len(states))
		for i, s := range states {
			out[i] = located{loc{addr: s.alloc(c.share(vals[i]))}, s}
		}
		return out, nil

	default:
		return nil, c.errorf(expr.Pos(), "cannot take the location of %T", expr)
	}
}

// walkFields follows a go/types selection index, dereferencing embedded pointers.
func (c *execCtx) walkFields(pos token.Pos, bases []located, t types.Type, index []int) ([]located, error) {
	for n, fi := range index {
		if n > 0 && isPointer(t) {
			var next []located
			for _, b := range bases {
				v, err := b.st.load(b.loc)
				if err != nil {
					return nil, c.errorf(pos, "%w", err)
				}
				l, ok, err := c.deref(pos, v, b.st)
				if err != nil {
					return nil, err
				}
				if ok {
					next = append(next, located{l, b.st})
				}
			}
			bases, t = next, elemType(t)
		}
		f := t.Underlying().(*types.Struct).Field(fi)
		for i := range bases {
			bases[i].loc = bases[i].loc.extend(step{field: f.Name()})
		}
		t = f.Type()
	}
	return bases, nil
}

func ptrEq(a, b Value) smt.Expr {
	if a.Kind == ValNil || b.Kind == ValNil {
		return smt.BoolConst(a.Kind == b.Kind)
	}
	if a.Addr != b.Addr || len(a.Path) != len(b.Path) {
		return smt.BoolConst(false)
	}
	eq := smt.BoolConst(true)
	for i, s := range a.Path {
		o := b.Path[i]
		if s.field != o.field {
			return smt.BoolConst(false)
		}
		if !s.isField() {
			eq = smt.And(eq, smt.Eq(s.idx, o.idx))
		}
	}
	return eq
}

func iteValue(cond smt.Expr, thenV, elseV Value) (Value, error) {
	if b, ok := cond.BoolVal(); ok {
		if b {
			return thenV, nil
		}
		return elseV, nil
	}
	switch {
	case thenV.Kind == ValPtr || thenV.Kind == ValNil:
		if same, ok := ptrEq(thenV, elseV).BoolVal(); ok && same {
			return thenV, nil
		}
		return Value{}, fmt.Errorf("selecting between pointers with a symbolic index is not supported")
	case thenV.Kind != elseV.Kind:
		return Value{}, fmt.Errorf("cannot merge values of different kinds")
	}
	out := thenV
	var err error
	switch thenV.Kind {
	case ValScalar, ValError, ValTime, ValString:
		out.Expr = smt.Ite(cond, thenV.Expr, elseV.Expr)
	case ValStruct:
		out.Fields = make(map[string]Value, len(thenV.Fields))
		for k, tv := range thenV.Fields {
			if out.Fields[k], err = iteValue(cond, tv, elseV.Fields[k]); err != nil {
				return Value{}, err
			}
		}
	case ValTuple:
		out.Items = make([]Value, len(thenV.Items))
		for i := range thenV.Items {
			if out.Items[i], err = iteValue(cond, thenV.Items[i], elseV.Items[i]); err != nil {
				return Value{}, err
			}
		}
	case ValArray:
		out.Elems = make([]Value, len(thenV.Elems))
		for i := range thenV.Elems {
			if out.Elems[i], err = iteValue(cond, thenV.Elems[i], elseV.Elems[i]); err != nil {
				return Value{}, err
			}
		}
	default:
		return Value{}, fmt.Errorf("cannot merge this kind of value")
	}
	return out, nil
}
