package verifier

import (
	"fmt"
	"go/types"
	"math/big"
	"sort"
	"strings"
	"unicode/utf8"

	"github.com/cheetahbyte/proof/internal/smt"
)

// Strings are abstract identities (0 is ""): equal identities mean equal
// contents. Functions on them are uninterpreted, constrained by facts that
// hold for the real functions and by exact results for every constant in use.
var stringSort = smt.BVSort(64, false)

func isStringType(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// unaryStringFuncs maps modelled functions to their implementation, used on constants.
var unaryStringFuncs = map[string]func(string) any{
	"len":                      func(s string) any { return len(s) },
	"strings.TrimSpace":        func(s string) any { return strings.TrimSpace(s) },
	"strings.ToLower":          func(s string) any { return strings.ToLower(s) },
	"strings.ToUpper":          func(s string) any { return strings.ToUpper(s) },
	"unicode/utf8.ValidString": func(s string) any { return utf8.ValidString(s) },
}

var binaryStringFuncs = map[string]func(s, sub string) bool{
	"strings.HasPrefix": strings.HasPrefix,
	"strings.HasSuffix": strings.HasSuffix,
	"strings.Contains":  strings.Contains,
}

type stringModel struct {
	ids    map[string]int
	consts []string
	funcs  map[string]bool // declared functions
	facts  map[string]bool // applications whose axioms were already added
	inputs []smt.Decl
}

func newStringModel() stringModel {
	return stringModel{
		ids:    map[string]int{"": 0},
		consts: []string{""},
		funcs:  make(map[string]bool),
		facts:  make(map[string]bool),
	}
}

func stringID(id int) smt.Expr { return smt.Int64Const(int64(id), stringSort) }

func (c *execCtx) stringConst(s string) smt.Expr {
	id, ok := c.strs.ids[s]
	if !ok {
		id = len(c.strs.consts)
		c.strs.ids[s] = id
		c.strs.consts = append(c.strs.consts, s)
		for _, fn := range c.stringFuncs() {
			c.constFact(fn, s)
		}
	}
	return stringID(id)
}

func (c *execCtx) constOf(e smt.Expr) (string, bool) {
	for id, s := range c.strs.consts {
		if eq, ok := smt.Eq(e, stringID(id)).BoolVal(); ok && eq {
			return s, true
		}
	}
	return "", false
}

// stringFuncs lists the declared unary functions in a stable order.
func (c *execCtx) stringFuncs() []string {
	var names []string
	for fn := range c.strs.funcs {
		if unaryStringFuncs[fn] != nil {
			names = append(names, fn)
		}
	}
	sort.Strings(names)
	return names
}

func (c *execCtx) stringFuncSort(fn string) smt.Sort {
	switch unaryStringFuncs[fn]("").(type) {
	case int:
		s, _ := c.goTypeToSort(types.Typ[types.Int])
		return s
	case string:
		return stringSort
	}
	return smt.BoolSort()
}

func (c *execCtx) stringLit(v any) smt.Expr {
	switch v := v.(type) {
	case int:
		return smt.Int64Const(int64(v), c.stringFuncSort("len"))
	case string:
		return c.stringConst(v)
	}
	return smt.BoolConst(v.(bool))
}

func (c *execCtx) applyRaw(fn string, sort smt.Sort, args ...smt.Expr) smt.Expr {
	name := "go!" + strings.NewReplacer(".", "_", "/", "_").Replace(fn)
	if !c.strs.funcs[fn] {
		c.strs.funcs[fn] = true
		params := make([]smt.Sort, len(args))
		for i := range params {
			params[i] = stringSort
		}
		c.decls = append(c.decls, smt.Decl{Name: name, Sort: sort, Params: params})
		if unaryStringFuncs[fn] != nil {
			for i := 0; i < len(c.strs.consts); i++ {
				c.constFact(fn, c.strs.consts[i])
			}
		}
	}
	return smt.Apply(name, sort, args...)
}

func (c *execCtx) constFact(fn, s string) {
	result := c.stringLit(unaryStringFuncs[fn](s))
	c.assume(smt.Eq(c.applyRaw(fn, c.stringFuncSort(fn), stringID(c.strs.ids[s])), result))
}

func (c *execCtx) assume(e smt.Expr) {
	if c.strs.facts[e.SMT()] {
		return
	}
	c.strs.facts[e.SMT()] = true
	c.assumptions = append(c.assumptions, e)
}

func implies(a, b smt.Expr) smt.Expr { return smt.Or(smt.Not(a), b) }

func mustOp(op string, a, b smt.Expr) smt.Expr {
	e, err := smt.BinaryOp(op, a, b)
	if err != nil {
		panic(err)
	}
	return e
}

func (c *execCtx) unaryString(fn string, s smt.Expr) smt.Expr {
	if k, ok := c.constOf(s); ok {
		return c.stringLit(unaryStringFuncs[fn](k))
	}
	s = c.shareExpr(s)
	sort := c.stringFuncSort(fn)
	res := c.applyRaw(fn, sort, s)
	if c.strs.facts[res.SMT()] {
		return res
	}
	c.strs.facts[res.SMT()] = true

	// TestStringAxioms checks these against the real functions.
	empty := stringID(0)
	switch fn {
	case "len":
		zero := smt.Int64Const(0, sort)
		c.assume(mustOp(">=", res, zero))
		c.assume(smt.Eq(smt.Eq(res, zero), smt.Eq(s, empty)))
	case "strings.TrimSpace":
		const valid = "unicode/utf8.ValidString"
		c.assume(smt.Eq(c.applyRaw(fn, sort, res), res))
		c.assume(mustOp("<=", c.unaryString("len", res), c.unaryString("len", s)))
		c.assume(implies(c.unaryString(valid, s), c.unaryString(valid, res)))
		c.assume(implies(smt.Eq(res, empty), c.unaryString(valid, s)))
	case "strings.ToLower", "strings.ToUpper":
		c.assume(smt.Eq(smt.Eq(res, empty), smt.Eq(s, empty)))
	}
	return res
}

func (c *execCtx) binaryString(fn string, s, sub smt.Expr) smt.Expr {
	a, ok1 := c.constOf(s)
	b, ok2 := c.constOf(sub)
	if ok1 && ok2 {
		return smt.BoolConst(binaryStringFuncs[fn](a, b))
	}
	s, sub = c.shareExpr(s), c.shareExpr(sub)
	res := c.applyRaw(fn, smt.BoolSort(), s, sub)
	c.assume(implies(res, mustOp("<=", c.unaryString("len", sub), c.unaryString("len", s))))
	c.assume(implies(smt.Or(smt.Eq(s, sub), smt.Eq(sub, stringID(0))), res))
	return res
}

func (c *execCtx) freshString(smtBase, display string, t types.Type) Value {
	d := smt.Decl{Name: c.uniqueName(smtBase), DisplayName: display, Sort: stringSort, Format: c.formatString}
	c.decls = append(c.decls, d)
	c.strs.inputs = append(c.strs.inputs, d)
	return Value{Kind: ValString, Type: t, Expr: smt.Var(d.Name, stringSort)}
}

func (c *execCtx) formatString(raw string) string {
	id, ok := new(big.Int).SetString(raw, 10)
	if ok && id.Cmp(big.NewInt(int64(len(c.strs.consts)))) < 0 {
		return fmt.Sprintf("%q", c.strs.consts[id.Int64()])
	}
	return "some string #" + raw
}

// describeStrings adds the properties of string inputs to reported models,
// since their identities alone say nothing.
func (c *execCtx) describeStrings() {
	for _, in := range c.strs.inputs {
		for _, fn := range c.stringFuncs() {
			res := c.unaryString(fn, smt.Var(in.Name, stringSort))
			d := smt.Decl{
				Name:        fmt.Sprintf("q!%d", len(c.decls)),
				DisplayName: fmt.Sprintf("%s(%s)", strings.TrimPrefix(fn, "unicode/"), in.DisplayName),
				Sort:        res.Sort(),
				Def:         res.SMT(),
			}
			if d.Sort == stringSort {
				d.Format = c.formatString
			}
			c.decls = append(c.decls, d)
		}
	}
}
