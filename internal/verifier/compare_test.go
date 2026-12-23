package verifier

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cheetahbyte/proof/internal/loader"
)

// Every proof here is empty, so each planted bug is either harmless or missed.
func TestCompare(t *testing.T) {
	t.Parallel()
	const src = `package example

import ("errors"; "fmt"; "strings")

var ErrA, ErrB = errors.New("a"), errors.New("b")

type Box struct{ N int }

func Redundant(x uint8) bool { return x > 5 || x > 7 }
func Wrap(s string, n int) error { if len(s) > 3 { return fmt.Errorf("%w %d", ErrA, n+1) }; return nil }
func Unused(s string) int { r := 1; r = 2; if strings.TrimSpace(s) != "" { r = 2 }; return r }
func (b *Box) Add(n int) { if n == 0 { b.N += n; return }; b.N += n }
func Guard(p *int) int { if p != nil { return *p }; return 0 }
func Two(p, q *int) { *p = 1; if *q == 1 { *q = 1 } }
func Loop(n int) int { i := 0; for i < n { i++ }; if n == 1000 { return 7 }; return 7 }
func Div(a, b int) int { if b == 0 { return 0 }; return a / b }

func ProofAll(x uint8, s string, n int) {
	_ = Redundant(x); _ = Wrap(s, n); _ = Unused(s)
	b := Box{}; b.Add(n)
	_ = Guard(nil); p, q := 1, 2; _ = Guard(&p); Two(&p, &q)
	if n < 5 { _ = Loop(n) }
	_ = Div(1, 1)
}
`
	want := map[string]MutantStatus{
		"Redundant: x > 7 => x >= 7":                          MutantHarmless,
		"Redundant: x > 7 => x > 7+1":                         MutantHarmless,
		"Redundant: x > 5 => x >= 5":                          MutantMissed,
		"Wrap: ErrA => ErrB":                                  MutantMissed,
		"Wrap: n + 1 => n - 1":                                MutantMissed, // only the message changes
		"Wrap: len(s) > 3 => len(s) >= 3":                     MutantMissed,
		"Unused: r = 2 => (removed)":                          MutantMissed, // the first of two
		"Unused: if strings.TrimSpace(s) != \"\" => if false": MutantHarmless,
		"Add: if n == 0 => if false":                          MutantHarmless,
		"Add: b.N += n => b.N -= n":                           MutantHarmless, // the first of two, where n is 0
		"Guard: if p != nil => if false":                      MutantMissed,
		"Two: if *q == 1 => if false":                         MutantMissed, // no claim with two pointers
		"Loop: if n == 1000 => if false":                      MutantMissed, // no claim beyond the loop bound
	}
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	mod := "module example\n\ngo 1.24\n\nrequire github.com/cheetahbyte/proof v0.0.0\n\nreplace github.com/cheetahbyte/proof => " + root + "\n"
	for name, text := range map[string]string{"go.mod": mod, "code.go": src} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	pkgs, err := loader.LoadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	report := New(Config{}).Mutate(pkgs[0], nil)
	for _, res := range report.Baseline {
		if !res.Passed {
			t.Fatalf("%s: %v %+v", res.Name, res.Err, res.Outcomes)
		}
	}
	seen := make(map[string]bool)
	for _, m := range report.Mutants {
		key := m.Func + ": " + m.From + " => " + m.To
		if status, ok := want[key]; ok && !seen[key] {
			seen[key] = true
			if m.Status != status {
				t.Errorf("%s: status %v, want %v (difference %+v)", key, m.Status, status, m.Difference)
			}
		}
		if key == "Wrap: ErrA => ErrB" {
			if d := m.Difference; d == nil || !strings.Contains(d.Original[0], "wrapping ErrA") || !strings.Contains(d.Changed[0], "wrapping ErrB") {
				t.Errorf("%s: unclear difference %+v", key, d)
			}
		}
	}
	for key := range want {
		if !seen[key] {
			t.Errorf("no mutant %q", key)
		}
	}
}
