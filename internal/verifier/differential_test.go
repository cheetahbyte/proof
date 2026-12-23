package verifier_test

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/cheetahbyte/proof/internal/verifier"
)

// TestDifferential compares both the solver encoding and constant folding with
// results computed by the Go toolchain.
func TestDifferential(t *testing.T) {
	t.Parallel()
	var funcs, calls strings.Builder
	n := 0
	for _, ty := range []string{"int8", "uint8", "int64", "uint16"} {
		vals := []string{"0", "1", "7", "100"}
		if strings.HasPrefix(ty, "int") {
			vals = append(vals, "-1", "-7", "-1<<("+strings.TrimPrefix(ty, "int")+"-1)")
		}
		for _, op := range []string{"+", "-", "*", "/", "%", "&", "|", "^", "&^", "<<", ">>"} {
			fmt.Fprintf(&funcs, "func f%d(a, b %s) %s { return a %s b }\n", n, ty, ty, op)
			for _, a := range vals {
				for _, b := range vals {
					if (b == "0" && strings.Contains("/%", op)) || (b[0] == '-' && strings.Contains("<<>>", op)) {
						continue
					}
					fmt.Fprintf(&calls, "\tfmt.Printf(\"%d %s %s %s %%d\\n\", f%d(%s, %s))\n", n, ty, a, b, n, a, b)
				}
			}
			n++
		}
	}
	dir := t.TempDir()
	main := filepath.Join(dir, "main.go")
	src := "package main\n\nimport \"fmt\"\n\n" + funcs.String() + "\nfunc main() {\n" + calls.String() + "}\n"
	if err := os.WriteFile(main, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command("go", "run", main).CombinedOutput()
	if err != nil {
		t.Fatalf("go run: %v\n%s", err, out)
	}

	symbolic := make([]strings.Builder, n)
	types := make([]string, n)
	var folded strings.Builder
	for _, line := range strings.Split(strings.TrimSpace(string(out)), "\n") {
		var i int
		var ty, a, b, want string
		if _, err := fmt.Sscan(line, &i, &ty, &a, &b, &want); err != nil {
			t.Fatal(err)
		}
		types[i] = ty
		fmt.Fprintf(&symbolic[i], "\tok = ok && (a != %s || b != %s || f%d(a, b) == %s)\n", a, b, i, want)
		fmt.Fprintf(&folded, "\tok = ok && f%d(%s, %s) == %s\n", i, a, b, want)
	}
	var proofs strings.Builder
	proofs.WriteString("package example\n\nimport \"github.com/cheetahbyte/proof\"\n\n" + funcs.String())
	fmt.Fprintf(&proofs, "func ProofFolded() {\n\tok := true\n%s\tproof.Assert(ok)\n}\n", folded.String())
	for i := range symbolic {
		// Exclude inputs that legitimately panic.
		fmt.Fprintf(&proofs, "func Proof%d(a, b %s) {\n\tproof.Requires(b > 0 || b < 0 && %v || b == 0 && %v)\n\tok := true\n%s\tproof.Assert(ok)\n}\n",
			i, types[i], i%11 < 9, i%11 != 3 && i%11 != 4, symbolic[i].String())
	}
	for _, res := range runProofSnippet(t, proofs.String(), verifier.Config{}) {
		if res.Err != nil {
			t.Errorf("%s: %v", res.Name, res.Err)
		}
		for _, oc := range res.Outcomes {
			if !oc.Passed {
				t.Errorf("%s: %s: %s %v", res.Name, oc.Status, oc.Obligation.Message, oc.Counterexample)
			}
		}
	}
}
