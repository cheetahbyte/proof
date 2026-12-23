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
var ErrDeadline = errors.New("deadline")
var ErrLimit = errors.New("limit")
var ErrMutable = errors.New("mutable")
func init() { ErrMutable = ErrLimit }
type kind string
func check(s string) error {
	switch {
	case strings.TrimSpace(s) == "": return fmt.Errorf("%w: empty", ErrLimit)
	case !utf8.ValidString(s): return fmt.Errorf("%w: not valid", ErrLimit)
	case len(s) > 100: return fmt.Errorf("%w: over %d bytes", ErrLimit, 100)
	}
	return nil
}
type customErr struct{}
func (*customErr) Error() string { return "custom" }
func typedNil() error { var p *customErr; return p }
func assignedNil() error { p := &customErr{}; p = nil; return p }
func spend(requests, limit int, deadline, now time.Time) error {
	if !now.Before(deadline) { return ErrDeadline }
	if limit != 0 && requests >= limit { return ErrLimit }
	return nil
}
type lease struct { until time.Time; err error }
func (l *lease) renew(now time.Time, d time.Duration) { if now.Before(l.until) { l.until = l.until.Add(d) } else { l.err = ErrDeadline } }
type lease2 struct{ until time.Time }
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
		{name: "errors and time", params: "requests, limit int, deadline, now time.Time", pass: true, body: `
			err := spend(requests, limit, deadline, now)
			proof.Assert((err == ErrDeadline) == !now.Before(deadline))
			proof.Assert(errors.Is(err, ErrLimit) == (now.Before(deadline) && limit != 0 && requests >= limit))
			proof.Assert((err == nil) == (now.Before(deadline) && (limit == 0 || requests < limit)))
			proof.Cover(err == nil)`},
		{name: "deadline boundary is refuted", params: "requests, limit int, deadline, now time.Time", body: `
			proof.Assert(spend(requests, limit, deadline, now) != ErrDeadline || now.After(deadline))`},
		{name: "switch on error", params: "requests, limit int, deadline, now time.Time", pass: true, body: `
			r := 0
			switch spend(requests, limit, deadline, now) { case nil: r = 1; case ErrLimit: r = 2; case ErrDeadline: r = 3 }
			proof.Assert(r != 0)`},
		{name: "errors.New results are distinct", pass: true, body: `
			a, b := errors.New("x"), errors.New("x")
			var e error
			proof.Assert(a != b && a == a && a != nil && a != ErrLimit && e == nil && !errors.Is(nil, a))`},
		{name: "nil pointer in error is not nil", pass: true, body: `
			proof.Assert(typedNil() != nil && assignedNil() != nil)`},
		{name: "comparing custom errors", err: true, body: `proof.Assert(typedNil() == typedNil())`},
		{name: "reassigned sentinel", err: true, body: `proof.Assert(ErrMutable != ErrLimit)`},
		{name: "time in structs", params: "l lease2, now time.Time, d time.Duration", pass: true, body: `
			x := lease{until: l.until}
			proof.Requires(d > 0)
			x.renew(now, d)
			proof.Assert((x.err == nil) == now.Before(l.until))
			proof.Assert(x.err != nil || x.until.After(l.until) && x.until.Sub(l.until) == d)`},
		{name: "time laws", params: "a, b time.Time, d time.Duration", pass: true, body: `
			proof.Assert(a.Before(b) == b.After(a) && a.Equal(b) == (a.Compare(b) == 0))
			proof.Assert(a.Add(d).Sub(a) == d)
			proof.Assert((a.Sub(b) > 0) == a.After(b))
			var z time.Time
			proof.Assert(z.IsZero() && time.Time{}.Equal(z))`},
		{name: "time laws in math mode", params: "a, b time.Time, d time.Duration", pass: true, cfg: verifier.Config{MathInts: true}, body: `
			proof.Requires(d >= -time.Hour && d <= time.Hour)
			proof.Assert(a.Add(d).Sub(a) == d && (a.Sub(b) > 0) == a.After(b))`},
		{name: "Sub saturates", params: "a, b time.Time", body: `proof.Assert(b.Add(a.Sub(b)).Equal(a))`},
		{name: "time ==", params: "a, b time.Time", err: true, body: `proof.Assert(a == b || true)`},
		{name: "time.Now is arbitrary", params: "t time.Time", body: `proof.Assert(time.Now().After(t))`},
		{name: "string validation with wrapping", params: "s string", pass: true, body: `
			err := check(s)
			proof.Cover(err == nil)
			proof.Assert(errors.Is(err, ErrLimit) == (err != nil) && err != ErrLimit && !errors.Is(err, ErrDeadline))
			proof.Assert(err != nil || len(s) > 0 && len(s) <= 100 && s != "" && utf8.ValidString(s))`},
		{name: "string bound is refuted", params: "s string", body: `proof.Assert(check(s) != nil || len(s) < 100)`},
		{name: "string constants", params: "s string", pass: true, body: `
			proof.Assert(s != "abc" || len(s) == 3 && utf8.ValidString(s) && strings.TrimSpace(s) == "abc")
			proof.Assert(s != " x " || strings.TrimSpace(s) == "x" && strings.ToUpper(strings.TrimSpace(s)) == "X")
			proof.Assert(s != "\xff" || !utf8.ValidString(s))
			k := kind(s)
			switch k { case "a": proof.Assert(s == "a" && len(k) == 1) }
			var z string
			proof.Assert(z == "" && len(z) == 0)`},
		{name: "string predicates", params: "s, p string", pass: true, body: `
			proof.Assert(!strings.HasPrefix(s, "abc") || len(s) >= 3)
			proof.Assert(strings.Contains(s, s) && strings.HasSuffix(s, "") && strings.HasPrefix("abc", "ab"))
			proof.Assert(!strings.HasPrefix(s, p) || s != "" || p == "")`},
		{name: "strings in math mode", params: "s string", pass: true, cfg: verifier.Config{MathInts: true}, body: `
			proof.Assert(check(s) != nil || len(s) <= 100)`},
		{name: "distinct strings of equal length", params: "a, b string", body: `proof.Assume(len(a) == len(b)); proof.Assert(a == b)`},
		{name: "string min is not guessed", params: "a, b string", err: true, body: `proof.Assert(min(a, b) == a)`},
		{name: "string order is not guessed", params: "a, b string", err: true, body: `proof.Assert(a < b || b <= a)`},
		{name: "nested wrapping", params: "c bool", pass: true, body: `
			base := ErrLimit
			if c { base = ErrDeadline }
			inner := fmt.Errorf("inner: %w", base)
			outer := fmt.Errorf("%d %w", 1, inner)
			proof.Assert(errors.Is(outer, inner) && !errors.Is(inner, outer) && !errors.Is(outer, nil))
			proof.Assert(errors.Is(outer, ErrDeadline) == c && errors.Is(outer, ErrLimit) == !c)
			both := fmt.Errorf("%w %w", ErrLimit, ErrDeadline)
			proof.Assert(errors.Is(both, ErrLimit) && errors.Is(both, ErrDeadline))
			proof.Assert(!errors.Is(fmt.Errorf("%v", ErrLimit), ErrLimit))`},
		{name: "wrapping custom errors", err: true, body: `proof.Assert(fmt.Errorf("%w", typedNil()) != nil)`},
		{name: "expression growth stays shared", params: "x int", pass: true, body: `
			y := x
			for i := 0; i < 15; i++ { y = y*y + y*3 + y }
			proof.Assert(y == y)`},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			src := "package example\n\nimport (\n\"errors\"\n\"fmt\"\n\"strings\"\n\"time\"\n\"unicode/utf8\"\n\n\"github.com/cheetahbyte/proof\"\n)\n\nvar _ = proof.Assert\n" + decls +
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
