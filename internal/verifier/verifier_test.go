package verifier_test

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/cheetahbyte/proof/internal/loader"
	"github.com/cheetahbyte/proof/internal/verifier"
)

func runProofSnippet(t *testing.T, src string, cfg verifier.Config) []*verifier.ProofResult {
	t.Helper()
	dir := t.TempDir()

	// Write a minimal go.mod pointing to the root proof module so `import "proof"` resolves.
	rootDir, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	goMod := "module example\n\ngo 1.24\n\nrequire github.com/cheetahbyte/proof v0.0.0\n\nreplace github.com/cheetahbyte/proof => " + rootDir + "\n"
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(goMod), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "snippet_proof_test.go"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	pkgs, err := loader.LoadDir(dir)
	if err != nil {
		t.Fatalf("LoadDir: %v", err)
	}
	v := verifier.New(cfg)
	var all []*verifier.ProofResult
	for _, pkg := range pkgs {
		all = append(all, v.VerifyPackage(pkg, nil)...)
	}
	return all
}

func TestProofSpendAndCounterexample(t *testing.T) {
	src := `package example

import "github.com/cheetahbyte/proof"

func SpendOK(requests, limit int) bool {
	return limit == 0 || requests < limit
}

func SpendBuggy(requests, limit int) bool {
	return requests < limit // forgot limit == 0!
}

func ProofSpendOK(requests, limit int) {
	proof.Requires(requests >= 0)
	proof.Requires(limit >= 0)
	allowed := SpendOK(requests, limit)
	proof.Assert(allowed == (limit == 0 || requests < limit))
}

func ProofSpendBuggy(requests, limit int) {
	proof.Requires(requests >= 0)
	proof.Requires(limit >= 0)
	allowed := SpendBuggy(requests, limit)
	proof.Assert(allowed == (limit == 0 || requests < limit))
}
`
	results := runProofSnippet(t, src, verifier.Config{})
	if len(results) != 2 {
		t.Fatalf("expected 2 results, got %d", len(results))
	}

	if !results[0].Passed {
		t.Fatalf("expected ProofSpendOK to pass, got err=%v", results[0].Err)
	}
	if results[1].Passed {
		t.Fatalf("expected ProofSpendBuggy to fail")
	}
	ce := results[1].Outcomes[0].Counterexample
	if ce["limit"] != "0" {
		t.Fatalf("expected counterexample with limit=0, got %v", ce)
	}
}

func TestBitVectorOverflowVsMathInts(t *testing.T) {
	src := `package example

import "github.com/cheetahbyte/proof"

func ProofAddPositive(a, b int) {
	proof.Requires(a > 0)
	proof.Requires(b > 0)
	proof.Assert(a+b > 0)
}
`
	// In default 64-bit bitvector mode, a+b can wrap around to negative!
	bvRes := runProofSnippet(t, src, verifier.Config{})
	if len(bvRes) != 1 || bvRes[0].Passed {
		t.Fatalf("expected ProofAddPositive to catch 64-bit signed overflow in bitvector mode")
	}

	// In -math-ints mode, a+b > 0 holds for all positive mathematical integers.
	mathRes := runProofSnippet(t, src, verifier.Config{MathInts: true})
	if len(mathRes) != 1 || !mathRes[0].Passed {
		t.Fatalf("expected ProofAddPositive to pass in math-ints mode, got err=%v", mathRes[0].Err)
	}
}

func TestDivisionByZeroSafety(t *testing.T) {
	src := `package example

func SafeDiv(a, b int) int {
	if b == 0 {
		return 0
	}
	return a / b
}

func UnsafeDiv(a, b int) int {
	return a / b
}

func ProofSafeDiv(a, b int) {
	_ = SafeDiv(a, b)
}

func ProofUnsafeDiv(a, b int) {
	_ = UnsafeDiv(a, b)
}
`
	results := runProofSnippet(t, src, verifier.Config{})
	if len(results) != 2 {
		t.Fatalf("expected 2 results, got %d", len(results))
	}
	if !results[0].Passed {
		t.Fatalf("expected ProofSafeDiv to pass, got err=%v outcomes=%+v", results[0].Err, results[0].Outcomes)
	}
	if results[1].Passed {
		t.Fatalf("expected ProofUnsafeDiv to fail on division by zero")
	}
	if results[1].Outcomes[0].Counterexample["b"] != "0" {
		t.Fatalf("expected counterexample b=0, got %v", results[1].Outcomes[0].Counterexample)
	}
}

func TestLoopsSwitchArraysAndCover(t *testing.T) {
	src := `package example

import "github.com/cheetahbyte/proof"

func Clamp(x, lo, hi int) int {
	switch {
	case x < lo:
		return lo
	case x > hi:
		return hi
	default:
		return x
	}
}

func SumUpTo(n int) int {
	total := 0
	for i := 1; i <= n; i++ {
		total += i
	}
	return total
}

func ProofClamp(x, lo, hi int) {
	proof.Requires(lo <= hi)
	c := Clamp(x, lo, hi)
	proof.Assert(c >= lo && c <= hi)
	proof.Cover(c == lo)
	proof.Cover(c == hi)
}

func ProofSumUpTo(n int) {
	proof.Requires(n >= 0 && n <= 8)
	s := SumUpTo(n)
	proof.Assert(2*s == n*(n+1))
}

func ProofArraySwap(a [2]int) {
	orig0, orig1 := a[0], a[1]
	a[0], a[1] = a[1], a[0]
	proof.Assert(a[0] == orig1 && a[1] == orig0)
}

func ProofVacuous(x int) {
	proof.Requires(x > 10)
	proof.Requires(x < 5)
	proof.Assert(false)
}
`
	results := runProofSnippet(t, src, verifier.Config{MaxUnwind: 16})
	if len(results) != 4 {
		t.Fatalf("expected 4 results, got %d", len(results))
	}
	for i := 0; i < 3; i++ {
		if !results[i].Passed {
			t.Fatalf("expected %s to pass, got err=%v outcomes=%+v", results[i].Name, results[i].Err, results[i].Outcomes)
		}
	}
	if !results[3].Vacuous {
		t.Fatalf("expected ProofVacuous to be flagged as vacuous")
	}
}
