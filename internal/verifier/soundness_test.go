package verifier_test

import (
	"testing"

	"github.com/cheetahbyte/proof/internal/verifier"
)

func TestSoundness(t *testing.T) {
	const decls = `
type Inner struct{ X int; Arr [3]int }
func (i *Inner) Inc() { i.X++ }
type Outer struct{ In Inner; N int }
type Embeds struct{ Inner; N int }

func pick(c bool) int { if c { return 1 }; return 0 }
func isPos(x int) bool { if x > 0 { return true }; return false }
func setTo(p *int, v int) { *p = v }
func fact(n int) int { if n <= 1 { return 1 }; return n * fact(n-1) }
func mk(x int) Outer { return Outer{In: Inner{X: x}} }
func (i *Inner) bump(n int) bool { if i.X >= n { return false }; i.X = n; return true }
func boom(x int) int { if x > 3 { panic("boom") }; return x }
`
	tests := []struct {
		name, params, body string
		pass               bool
		err                bool // rejected as unsupported rather than refuted
		cfg                verifier.Config
	}{
		{name: "unwind bound is not a proof", params: "n int", body: `
			proof.Requires(n >= 0 && n < 1000)
			i := 0
			for i < n { i++ }
			proof.Assert(i < 20)`},
		{name: "loop without condition exceeding bound", params: "n int", body: `
			i := 0
			for { if i == 50 { break }; i++ }
			proof.Assert(false)`},
		{name: "bounded loop within limit", params: "n int", pass: true, body: `
			proof.Requires(n >= 0 && n < 10)
			i := 0
			for i < n { i++ }
			proof.Assert(i == n)`},
		{name: "vacuous proof fails", params: "x int", body: `
			proof.Requires(x > 10 && x < 5)
			proof.Assert(false)`},
		{name: "contradictory assume after a valid check", params: "x int", body: `
			proof.Assert(x == x)
			proof.Assume(x != x)
			proof.Assert(false)`},

		{name: "nested field write", params: "o Outer", pass: true, body: `
			o.In.X = 7
			proof.Assert(o.In.X == 7)`},
		{name: "nested field write is visible", params: "o Outer", body: `
			old := o.In.X
			o.In.X = 7
			proof.Assert(o.In.X == old)`},
		{name: "array inside struct write", params: "o Outer, i int", pass: true, body: `
			proof.Requires(i >= 0 && i < 3)
			o.In.Arr[i] = 9
			proof.Assert(o.In.Arr[i] == 9)`},
		{name: "pointer to field aliases", params: "o Outer", pass: true, body: `
			p := &o.In.X
			*p = 5
			proof.Assert(o.In.X == 5)`},
		{name: "pointer to element aliases", params: "a [3]int, i int", pass: true, body: `
			proof.Requires(i >= 0 && i < 3)
			setTo(&a[i], 5)
			proof.Assert(a[i] == 5)`},
		{name: "pointer method on nested field", params: "o Outer", pass: true, body: `
			old := o.In.X
			o.In.Inc()
			proof.Assert(o.In.X == old+1)`},
		{name: "embedded promotion", params: "e Embeds", pass: true, body: `
			e.X = 3
			e.Inc()
			proof.Assert(e.X == 4 && e.Inner.X == 4)`},
		{name: "value copy does not alias", params: "o Outer", pass: true, body: `
			c := o
			c.In.X = 1
			o.In.X = 2
			proof.Assert(c.In.X == 1)`},

		{name: "forking index on lhs", params: "c bool", body: `
			var a [2]int
			a[pick(c)] = 1
			proof.Assert(a[1] == 1)`},
		{name: "forking index on lhs holds", params: "c bool", pass: true, body: `
			var a [2]int
			a[pick(c)] = 1
			proof.Assert(a[0]+a[1] == 1)`},
		{name: "forking case expression", params: "c bool, x int", pass: true, body: `
			r := 0
			switch x { case pick(c): r = 1 }
			proof.Assert((r == 1) == ((c && x == 1) || (!c && x == 0)))`},
		{name: "forking rhs of &&", params: "a bool, x int", pass: true, body: `
			r := a && isPos(x)
			proof.Assert(r == (a && x > 0))`},
		{name: "forking rhs of ||", params: "a bool, x int", pass: true, body: `
			r := a || isPos(x)
			proof.Assert(r == (a || x > 0))`},
		{name: "lhs index evaluated before assignment", params: "", pass: true, body: `
			var a [2]int
			i := 0
			i, a[i] = 1, 5
			proof.Assert(a[0] == 5 && a[1] == 0 && i == 1)`},

		{name: "fallthrough", params: "x int", pass: true, body: `
			r := 0
			switch x { case 1: r = 1; fallthrough; case 2: r += 10; default: r = 5 }
			proof.Assert((x != 1 || r == 11) && (x != 2 || r == 10) && (x == 1 || x == 2 || r == 5))`},
		{name: "wide shift count is not truncated", params: "x uint8, n uint", pass: true, body: `
			proof.Requires(n == 256)
			proof.Assert(x<<n == 0)`},
		{name: "negative shift count panics", params: "x, n int", body: `_ = x << n`},
		{name: "narrow index type", params: "a [300]int, i uint8", pass: true, body: `
			a[i] = 1
			proof.Assert(a[i] == 1)`},
		{name: "keyed array literal continues from key", params: "", pass: true, body: `
			a := [3]int{1: 5, 6}
			proof.Assert(a[0] == 0 && a[1] == 5 && a[2] == 6)`},
		{name: "min int div -1", params: "x int", cfg: verifier.Config{CheckOverflow: true}, body: `
			_ = x / -1`},
		{name: "negation overflow", params: "x int", cfg: verifier.Config{CheckOverflow: true}, body: `
			_ = -x`},
		{name: "unsigned is non-negative in math mode", params: "x uint", pass: true, cfg: verifier.Config{MathInts: true}, body: `
			proof.Assert(x >= 0)`},
		{name: "lossy conversion in math mode", params: "x int", err: true, cfg: verifier.Config{MathInts: true}, body: `
			proof.Assert(int(int8(x)) == x)`},

		{name: "cover needs only one path", params: "x int", pass: true, body: `
			r := 0
			if x > 0 { r = 1 }
			proof.Cover(r == 1)`},
		{name: "cover in dead code fails", params: "x int", body: `
			if false { proof.Cover(true) }
			proof.Assert(true)`},
		{name: "smt reserved names", params: "and, not, div, a, a_1 int", pass: true, body: `
			proof.Requires(and == not)
			b := proof.Any[int]()
			proof.Assert(not == and && div == div && b == b && a_1 == a_1)`},
		{name: "distinct Any values", params: "", body: `
			x, y := proof.Any[int](), proof.Any[int]()
			proof.Assert(x == y)`},

		{name: "nil comparison", params: "", pass: true, body: `
			var p *int
			x := 1
			q := &x
			proof.Assert(p == nil && q != nil && q == &x)`},
		{name: "nil dereference", params: "", body: `
			var p *Inner
			p.X = 1`},
		{name: "symbolic index into pointers is not guessed", params: "i int", err: true, body: `
			proof.Requires(i >= 0 && i < 2)
			x, y := 1, 2
			a := [2]*int{&x, &y}
			proof.Assert(*a[i] == 1)`},
		{name: "recursion", params: "n int", pass: true, body: `
			proof.Requires(n >= 0 && n <= 5)
			proof.Assert(fact(n) <= 120)`},
		{name: "reachable panic in callee", params: "x int", body: `_ = boom(x)`},
		{name: "range over int", params: "n int", pass: true, body: `
			proof.Requires(n >= 0 && n <= 5)
			s := 0
			for i := range n { s += i }
			proof.Assert(2*s == n*(n-1))`},
		{name: "range over int beyond bound", params: "n int", body: `
			s := 0
			for range n { s++ }
			proof.Assert(s <= 16)`},
		{name: "range over array", params: "a [20]uint8", pass: true, body: `
			m := uint8(0)
			for i, v := range a { a[0] = 0; if i < 5 { m |= v } }
			proof.Assert(m >= a[4])`},
		{name: "loop variable is per iteration", params: "", pass: true, body: `
			var p *int
			for i := 0; i < 3; i++ { if i == 0 { p = &i } }
			proof.Assert(*p == 0)`},
		{name: "field of call result", params: "x int", pass: true, body: `
			proof.Assert(mk(x).In.X == x)`},
		{name: "many branches merge", params: "a [16]int", pass: true, body: `
			n := 0
			for i := range a { if a[i] > 0 { n++ } else if a[i] == -5 { continue } }
			proof.Assert(n >= 0 && n <= 16)`},
		{name: "merged branches keep their values", params: "a [16]int", body: `
			n := 0
			for i := range a { if a[i] > 0 { n++ } }
			proof.Assert(n != 16)`},
		{name: "branches with different pointers", params: "c bool", pass: true, body: `
			x, y := 1, 2
			p := &x
			if c { p = &y }
			*p = 9
			proof.Assert((c && x == 1 && y == 9) || (!c && x == 9 && y == 2))`},
		{name: "early return and side effects merge", params: "o Outer, c bool", pass: true, body: `
			old := o.In.X
			hit := c && o.In.bump(3)
			proof.Assert(hit == (c && old < 3))
			proof.Assert(o.In.X == old || (hit && o.In.X == 3))`},
		{name: "expression growth stays shared", params: "x int", pass: true, body: `
			y := x
			for i := 0; i < 15; i++ { y = y*y + y*3 + y }
			proof.Assert(y == y)`},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			src := "package example\n\nimport \"github.com/cheetahbyte/proof\"\n\nvar _ = proof.Assert\n" + decls +
				"\nfunc ProofX(" + tt.params + ") {" + tt.body + "\n}\n"
			res := runProofSnippet(t, src, tt.cfg)[0]
			if (res.Err != nil) != tt.err {
				t.Fatalf("Err = %v, want error: %v", res.Err, tt.err)
			}
			if res.Passed != tt.pass {
				t.Fatalf("Passed = %v, want %v (err=%v, outcomes=%+v)", res.Passed, tt.pass, res.Err, res.Outcomes)
			}
		})
	}
}
