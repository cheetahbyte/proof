package main

import (
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"time"

	"github.com/cheetahbyte/proof/internal/loader"
	"github.com/cheetahbyte/proof/internal/verifier"
)

func main() {
	var (
		runPattern    = flag.String("run", "", "run only proofs matching this regular expression")
		verbose       = flag.Bool("v", false, "verbose output")
		dumpSMT       = flag.Bool("dump-smt", false, "print generated SMT-LIB2 queries")
		maxUnwind     = flag.Int("unwind", 16, "maximum loop unrolling iterations")
		mathInts      = flag.Bool("math-ints", false, "use unbounded mathematical integers instead of fixed-width bitvectors")
		checkOverflow = flag.Bool("check-overflow", false, "check arithmetic operations for signed/unsigned overflow")
		timeout       = flag.Duration("timeout", 30*time.Second, "solver timeout per query (negative disables)")
		mutate        = flag.Bool("mutate", false, "plant small bugs in the code (in memory) and report which ones the proofs miss")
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
		Timeout:       *timeout,
	})

	totalProofs := 0
	totalPassed := 0
	totalFailed := 0
	planted := make(map[verifier.MutantStatus]int)

	for _, dir := range dirs {
		pkgs, err := loader.LoadDir(dir)
		if err != nil {
			fmt.Fprintf(os.Stderr, "proof: %v\n", err)
			os.Exit(1)
		}
		for _, pkg := range pkgs {
			var results []*verifier.ProofResult
			var report *verifier.MutationReport
			if *mutate {
				report = v.Mutate(pkg, filter)
				results = report.Baseline
			} else {
				results = v.VerifyPackage(pkg, filter)
			}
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
			if report != nil {
				printMutants(report, *verbose)
				for _, m := range report.Mutants {
					planted[m.Status]++
				}
			}
		}
	}

	if totalProofs == 0 {
		fmt.Println("proof: no Proof* functions found")
		return
	}

	if *mutate {
		caught, missed, unsure := planted[verifier.MutantCaught], planted[verifier.MutantMissed], planted[verifier.MutantInconclusive]
		fmt.Printf("\nYour code:   %d of %d proofs hold\n", totalPassed, totalProofs)
		fmt.Printf("Your proofs: notice %d of %d planted bugs (%d missed, %d unsure; %d harmless changes not counted)\n",
			caught, caught+missed+unsure, missed, unsure, planted[verifier.MutantHarmless])
	} else {
		fmt.Printf("\n%d proofs: %d passed, %d failed\n", totalProofs, totalPassed, totalFailed)
	}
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
		fmt.Printf("      error: vacuous proof: no input satisfies the preconditions\n")
	}
	for _, oc := range res.Outcomes {
		if oc.Passed && !verbose && !dumpSMT {
			continue
		}
		loc := fmt.Sprintf("%s:%d", filepath.Base(oc.Obligation.Pos.Filename), oc.Obligation.Pos.Line)
		kind := oc.Obligation.Kind

		if oc.Passed {
			fmt.Printf("      ok    %s (%s): %s\n", loc, kind, oc.Obligation.Message)
			if oc.Obligation.Kind == verifier.OblCover && len(oc.Counterexample) > 0 {
				printModel("witness", oc.Counterexample)
			}
		} else {
			fmt.Printf("      FAIL  %s (%s): %s\n", loc, kind, oc.Obligation.Message)
			if len(oc.Counterexample) > 0 {
				printModel("counterexample", oc.Counterexample)
			} else if d := oc.Detail(); d != "" {
				fmt.Printf("            %s\n", d)
			}
		}
		if dumpSMT && oc.SMTScript != "" {
			fmt.Printf("--- SMT-LIB2 ---\n%s----------------\n", oc.SMTScript)
		}
	}
}

func printMutants(report *verifier.MutationReport, verbose bool) {
	for _, res := range report.Baseline {
		if !res.Passed {
			fmt.Printf("\nno bugs planted: fix the failing proofs first\n")
			return
		}
	}
	fmt.Printf("\nWould your proofs notice a bug? Planted %d, one at a time, in memory:\n", len(report.Mutants))
	shown := false
	for _, m := range report.Mutants {
		label := map[verifier.MutantStatus]string{
			verifier.MutantCaught: "caught", verifier.MutantMissed: "MISSED",
			verifier.MutantInconclusive: "unsure", verifier.MutantHarmless: "harmless",
		}[m.Status]
		if !verbose && (m.Status == verifier.MutantCaught || m.Status == verifier.MutantHarmless) {
			continue
		}
		shown = true
		fmt.Printf("      %s  %s:%d (%s): %s  =>  %s", label, filepath.Base(m.Pos.Filename), m.Pos.Line, m.Func, m.From, m.To)
		if m.CaughtBy != "" {
			fmt.Printf("  [%s]", m.CaughtBy)
		}
		fmt.Println()
		if d := m.Difference; d != nil {
			fmt.Printf("              with     %s\n", strings.Join(d.Inputs, ", "))
			fmt.Printf("              yours    %s\n", strings.Join(d.Original, ", "))
			fmt.Printf("              changed  %s\n", strings.Join(d.Changed, ", "))
		}
	}
	if !shown {
		fmt.Println("      nothing missed")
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
