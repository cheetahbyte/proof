package verifier

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/cheetahbyte/proof/internal/loader"
)

func TestMutate(t *testing.T) {
	t.Parallel()
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	files := map[string]string{
		"go.mod": "module example\n\ngo 1.24\n\nrequire github.com/cheetahbyte/proof v0.0.0\n\nreplace github.com/cheetahbyte/proof => " + root + "\n",
		"code.go": `package example

import "errors"

var ErrA, ErrB = errors.New("a"), errors.New("b")

type Box struct{ N int; Open bool }

func Put(b *Box, n int, open bool) error {
	if n < 0 { return ErrA }
	if n > 10 { return ErrB }
	b.N += n
	*b = Box{N: b.N, Open: !open}
	return nil
}
`,
		// An external test package reaches the code through an import.
		"code_test.go": `package example_test

import (
	"example"
	"github.com/cheetahbyte/proof"
)

func ProofWeak(n int, open bool) {
	b := example.Box{}
	if example.Put(&b, n, open) == nil { proof.Assert(b.N >= 0) }
}

func ProofExact(n, start int, open bool) {
	b := example.Box{N: start}
	err := example.Put(&b, n, open)
	proof.Assert((err == example.ErrA) == (n < 0) && (err == example.ErrB) == (n > 10))
	proof.Assert(err != nil || b.N == start+n && b.Open == !open)
	proof.Assert(err == nil || b.N == start && !b.Open)
}
`,
	}
	for name, src := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	pkgs, err := loader.LoadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	pkg := pkgs[len(pkgs)-1]
	v := New(Config{})
	run := func(proof string) (caught, missed int) {
		report := v.Mutate(pkg, func(name string) bool { return name == proof })
		for _, m := range report.Mutants {
			switch m.Status {
			case MutantCaught:
				caught++
			case MutantMissed:
				missed++
				if proof == "ProofExact" {
					t.Errorf("missed %s: %s => %s", m.Pos, m.From, m.To)
				}
			default:
				t.Errorf("inconclusive %s: %s => %s", m.Pos, m.From, m.To)
			}
		}
		return caught, missed
	}
	if caught, missed := run("ProofWeak"); caught == 0 || missed == 0 {
		t.Errorf("weak proof: caught %d, missed %d; want both non-zero", caught, missed)
	}
	if caught, _ := run("ProofExact"); caught < 15 {
		t.Errorf("exact proof caught only %d", caught)
	}
	for _, res := range v.VerifyPackage(pkg, nil) {
		if !res.Passed {
			t.Errorf("%s fails after mutation: the code was not restored", res.Name)
		}
	}
}
