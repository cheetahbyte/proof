package main

import (
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"time"

	"proof/internal/loader"
	"proof/internal/verifier"
)

func main() {
	var (
		runPattern    = flag.String("run", "", "run only proofs matching this regular expression")
		verbose       = flag.Bool("v", false, "verbose output")
		dumpSMT       = flag.Bool("dump-smt", false, "print generated SMT-LIB2 queries")
		maxUnwind     = flag.Int("unwind", 16, "maximum loop unrolling iterations")
		mathInts      = flag.Bool("math-ints", false, "use unbounded mathematical integers instead of fixed-width bitvectors")
		checkOverflow = flag.Bool("check-overflow", false, "check arithmetic operations for signed/unsigned overflow")
		solverBin     = flag.String("solver", "z3", "path to SMT-LIB2 solver binary")
	)
	flag.Usage = func() {
		fmt.Fprintf(os.Stderr, "Usage: proof [flags] [packages...]\n\n")
		fmt.Fprintf(os.Stderr, "Formally verifies Proof* functions in Go packages using Z3.\n\nFlags:\n")
		flag.PrintDefaults()
	}
	flag.Parse()

	var re *regexp.Regexp
	if *runPattern != "" {
		var err error
		re, err = regexp.Compile(*runPattern)
		if err != nil {
			fmt.Fprintf(os.Stderr, "proof: invalid -run regex: %v\n", err)
			os.Exit(2)
		}
	}
	var filter func(string) bool
	if re != nil {
		filter = re.MatchString
	}

	patterns := flag.Args()
	if len(patterns) == 0 {
		patterns = []string{"."}
	}

	dirs, err := loader.ResolveDirs(patterns, "")
	if err != nil {
		fmt.Fprintf(os.Stderr, "proof: %v\n", err)
		os.Exit(2)
	}

	v := verifier.New(verifier.Config{
		SolverBinary:  *solverBin,
		MaxUnwind:     *maxUnwind,
		MathInts:      *mathInts,
		CheckOverflow: *checkOverflow,
		DumpSMT:       *dumpSMT,
	})

	totalProofs := 0
	totalPassed := 0
	totalFailed := 0

	for _, dir := range dirs {
		pkgs, err := loader.LoadDir(dir)
		if err != nil {
			fmt.Fprintf(os.Stderr, "proof: %v\n", err)
			os.Exit(1)
		}
		for _, pkg := range pkgs {
			results := v.VerifyPackage(pkg, filter)
			if len(results) == 0 {
				continue
			}
			for _, res := range results {
				totalProofs++
				printResult(res, *verbose, *dumpSMT)
				if res.Passed {
					totalPassed++
				} else {
					totalFailed++
				}
			}
		}
	}

	if totalProofs == 0 {
		fmt.Println("proof: no Proof* functions found")
		return
	}

	fmt.Printf("\n%d proofs: %d passed, %d failed\n", totalProofs, totalPassed, totalFailed)
	if totalFailed > 0 {
		os.Exit(1)
	}
}

func printResult(res *verifier.ProofResult, verbose, dumpSMT bool) {
	status := "PASS"
	if !res.Passed {
		status = "FAIL"
	}
	ms := res.Duration.Round(time.Millisecond)
	fmt.Printf("%s  %s.%s (%d %s, %s)\n",
		status,
		res.Package,
		res.Name,
		res.Assertions,
		plural(res.Assertions, "assertion", "assertions"),
		ms,
	)

	if res.Err != nil {
		fmt.Printf("      error: %v\n", res.Err)
	}
	if res.Vacuous {
		fmt.Printf("      warning: preconditions are unsatisfiable (proof is vacuously true)\n")
	}
	if res.UnwindExceeded {
		fmt.Printf("      note: loop exceeded -unwind bound; verification is bounded\n")
	}

	for _, oc := range res.Outcomes {
		if oc.Passed && !verbose && !dumpSMT {
			continue
		}
		loc := fmt.Sprintf("%s:%d", filepath.Base(oc.Obligation.Pos.Filename), oc.Obligation.Pos.Line)
		kind := "assertion"
		switch oc.Obligation.Kind {
		case verifier.OblCover:
			kind = "cover"
		case verifier.OblSafety:
			kind = "safety check"
		}

		if oc.Passed {
			fmt.Printf("      ok    %s (%s): %s\n", loc, kind, oc.Obligation.Message)
			if oc.Obligation.Kind == verifier.OblCover && len(oc.Counterexample) > 0 {
				printModel("witness", oc.Counterexample)
			}
		} else {
			fmt.Printf("      FAIL  %s (%s): %s\n", loc, kind, oc.Obligation.Message)
			if len(oc.Counterexample) > 0 {
				printModel("counterexample", oc.Counterexample)
			} else if oc.Obligation.Kind == verifier.OblCover {
				fmt.Printf("            unreachable (unsat)\n")
			} else {
				fmt.Printf("            solver status: %s\n", oc.Status)
			}
		}
		if dumpSMT && oc.SMTScript != "" {
			fmt.Printf("--- SMT-LIB2 ---\n%s----------------\n", oc.SMTScript)
		}
	}
}

func printModel(label string, model map[string]string) {
	keys := make([]string, 0, len(model))
	for k := range model {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	fmt.Printf("            %s:\n", label)
	for _, k := range keys {
		fmt.Printf("              %s = %s\n", k, model[k])
	}
}

func plural(n int, one, many string) string {
	if n == 1 {
		return one
	}
	return many
}
