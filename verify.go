package proof

import (
	"fmt"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"testing"
	"time"

	"github.com/cheetahbyte/proof/internal/loader"
	"github.com/cheetahbyte/proof/internal/verifier"
)

// Option configures proof.Verify when running proofs inside `go test`.
type Option func(*verifier.Config)

// WithMathInts uses unbounded mathematical integers instead of Go fixed-width bitvectors.
func WithMathInts() Option {
	return func(c *verifier.Config) { c.MathInts = true }
}

// WithOverflowCheck enables automatic signed/unsigned arithmetic overflow checks.
func WithOverflowCheck() Option {
	return func(c *verifier.Config) { c.CheckOverflow = true }
}

// WithMaxUnwind sets the loop unrolling bound (default 16). A proof
// fails if some input can exceed it.
func WithMaxUnwind(n int) Option {
	return func(c *verifier.Config) { c.MaxUnwind = n }
}

// WithTimeout sets the solver timeout per query (default 30s; negative disables it).
func WithTimeout(d time.Duration) Option {
	return func(c *verifier.Config) { c.Timeout = d }
}

// WithSolver sets the SMT-LIB2 solver binary path (default "z3").
func WithSolver(bin string) Option {
	return func(c *verifier.Config) { c.SolverBinary = bin }
}

// Verify discovers and formally verifies all Proof* functions in the caller's
// package directory, reporting each Proof* as a subtest via t.Run.
func Verify(t *testing.T, opts ...Option) {
	t.Helper()
	_, callerFile, _, ok := runtime.Caller(1)
	if !ok {
		t.Fatal("proof.Verify: unable to determine caller directory")
	}
	VerifyDir(t, filepath.Dir(callerFile), nil, opts...)
}

// VerifyDir verifies all Proof* functions in dir matching filter (if non-nil).
func VerifyDir(t *testing.T, dir string, filter func(name string) bool, opts ...Option) {
	t.Helper()
	var cfg verifier.Config
	for _, opt := range opts {
		opt(&cfg)
	}
	v := verifier.New(cfg)

	pkgs, err := loader.LoadDir(dir)
	if err != nil {
		t.Fatalf("proof: load %s: %v", dir, err)
	}

	found := 0
	for _, pkg := range pkgs {
		results := v.VerifyPackage(pkg, filter)
		for _, res := range results {
			found++
			res := res
			t.Run(res.Name, func(t *testing.T) {
				if res.Err != nil {
					t.Fatalf("verification error: %v", res.Err)
				}
				if res.Vacuous {
					t.Fatal("vacuous proof: no input satisfies the preconditions")
				}
				if !res.Passed {
					var b strings.Builder
					for _, oc := range res.Outcomes {
						if oc.Passed {
							continue
						}
						loc := fmt.Sprintf("%s:%d", filepath.Base(oc.Obligation.Pos.Filename), oc.Obligation.Pos.Line)
						fmt.Fprintf(&b, "\n  %s: %s", loc, oc.Obligation.Message)
						if d := oc.Detail(); d != "" {
							fmt.Fprintf(&b, " (%s)", d)
						}
						if len(oc.Counterexample) > 0 {
							keys := make([]string, 0, len(oc.Counterexample))
							for k := range oc.Counterexample {
								keys = append(keys, k)
							}
							sort.Strings(keys)
							fmt.Fprintf(&b, "\n  counterexample:")
							for _, k := range keys {
								fmt.Fprintf(&b, "\n    %s = %s", k, oc.Counterexample[k])
							}
						}
					}
					t.Fatalf("proof failed:%s", b.String())
				}
			})
		}
	}

	if found == 0 {
		t.Fatalf("proof: no Proof* functions found in %s", dir)
	}
}
