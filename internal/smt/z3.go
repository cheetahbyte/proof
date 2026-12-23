package smt

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math/big"
	"os/exec"
	"runtime"
	"strings"
	"time"
)

// Decl is a declared symbolic constant.
type Decl struct {
	Name        string
	DisplayName string
	Sort        Sort
	Format      func(string) string // optional display of the decimal value
	Def         string              // non-empty for a named term (define-fun) rather than an input; shown in models if it has a DisplayName
	Params      []Sort              // non-empty for an uninterpreted function
}

// Status is the result of an SMT satisfiability check.
type Status string

const (
	StatusSat     Status = "sat"
	StatusUnsat   Status = "unsat"
	StatusUnknown Status = "unknown"
)

// CheckResult holds the solver response for a single query.
type CheckResult struct {
	Status Status
	Model  map[string]string // DisplayName -> formatted Go value
	Script string            // full SMT-LIB2 script sent to solver
}

// Solver invokes an external SMT-LIB2 solver (Z3 by default).
type Solver struct {
	Binary  string
	Timeout time.Duration // per query; 0 means none
}

// slots caps concurrent solver processes across all proofs.
var slots = make(chan struct{}, runtime.GOMAXPROCS(0))

// NewSolver returns a Solver using the given binary (defaults to "z3") and per-query timeout.
func NewSolver(binary string, timeout time.Duration) *Solver {
	if binary == "" {
		binary = "z3"
	}
	return &Solver{Binary: binary, Timeout: timeout}
}

// CheckSat checks whether the conjunction of assertions is satisfiable.
// When satisfiable, it extracts concrete values for all declared constants.
func (s *Solver) CheckSat(decls []Decl, assertions []Expr) (*CheckResult, error) {
	var script strings.Builder
	script.WriteString("(set-option :produce-models true)\n")
	script.WriteString("(set-logic ALL)\n")
	var inputs []Decl
	for _, d := range decls {
		if d.Def != "" {
			fmt.Fprintf(&script, "(define-fun %s () %s %s)\n", d.Name, d.Sort.SMT(), d.Def)
			if d.DisplayName != "" {
				inputs = append(inputs, d)
			}
			continue
		}
		if len(d.Params) > 0 {
			params := make([]string, len(d.Params))
			for i, p := range d.Params {
				params[i] = p.SMT()
			}
			fmt.Fprintf(&script, "(declare-fun %s (%s) %s)\n", d.Name, strings.Join(params, " "), d.Sort.SMT())
			continue
		}
		inputs = append(inputs, d)
		fmt.Fprintf(&script, "(declare-const %s %s)\n", d.Name, d.Sort.SMT())
	}
	for _, a := range assertions {
		fmt.Fprintf(&script, "(assert %s)\n", a.SMT())
	}
	script.WriteString("(check-sat)\n")
	if len(inputs) > 0 {
		names := make([]string, len(inputs))
		for i, d := range inputs {
			names[i] = d.Name
		}
		fmt.Fprintf(&script, "(get-value (%s))\n", strings.Join(names, " "))
	}

	smtText := script.String()
	slots <- struct{}{}
	defer func() { <-slots }()
	ctx := context.Background()
	if s.Timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, s.Timeout)
		defer cancel()
	}
	cmd := exec.CommandContext(ctx, s.Binary, "-in", "-smt2")
	cmd.Stdin = strings.NewReader(smtText)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	if ctx.Err() != nil {
		return &CheckResult{Status: StatusUnknown, Script: smtText}, nil
	}
	if errors.Is(err, exec.ErrNotFound) {
		return nil, fmt.Errorf("solver %q not found in PATH (install Z3 or set the solver path): %w", s.Binary, err)
	}

	out := strings.TrimSpace(stdout.String())
	lines := strings.Split(out, "\n")
	if len(lines) == 0 || out == "" {
		return nil, fmt.Errorf("solver %s produced no output (err=%v, stderr=%s)", s.Binary, err, strings.TrimSpace(stderr.String()))
	}

	first := strings.TrimSpace(lines[0])
	res := &CheckResult{
		Script: smtText,
		Model:  make(map[string]string),
	}

	switch first {
	case "unsat":
		res.Status = StatusUnsat
		return res, nil
	case "unknown":
		res.Status = StatusUnknown
		return res, nil
	case "sat":
		res.Status = StatusSat
		if len(lines) > 1 && len(inputs) > 0 {
			modelText := strings.Join(lines[1:], "\n")
			parsed := parseGetValue(modelText)
			for _, d := range inputs {
				if raw, ok := parsed[d.Name]; ok {
					val := formatValue(raw, d.Sort)
					if d.Format != nil {
						val = d.Format(val)
					}
					res.Model[d.DisplayName] = val
				}
			}
		}
		return res, nil
	default:
		return nil, fmt.Errorf("solver %s error: %s (stderr=%s)", s.Binary, out, strings.TrimSpace(stderr.String()))
	}
}

// parseGetValue parses Z3's `(get-value (...))` s-expression output into
// a map from variable name to raw SMT value string.
func parseGetValue(s string) map[string]string {
	out := make(map[string]string)
	tokens := tokenizeSExpr(s)
	if len(tokens) == 0 || tokens[0] != "(" {
		return out
	}
	i := 1 // skip outer '('
	for i < len(tokens) && tokens[i] != ")" {
		if tokens[i] != "(" {
			i++
			continue
		}
		i++ // skip pair '('
		if i >= len(tokens) {
			break
		}
		name := tokens[i]
		i++
		val, next := readSExpr(tokens, i)
		out[name] = val
		i = next
		if i < len(tokens) && tokens[i] == ")" {
			i++
		}
	}
	return out
}

func tokenizeSExpr(s string) []string {
	var toks []string
	var cur strings.Builder
	flush := func() {
		if cur.Len() > 0 {
			toks = append(toks, cur.String())
			cur.Reset()
		}
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch c {
		case '(', ')':
			flush()
			toks = append(toks, string(c))
		case ' ', '\t', '\n', '\r':
			flush()
		default:
			cur.WriteByte(c)
		}
	}
	flush()
	return toks
}

func readSExpr(tokens []string, i int) (string, int) {
	if i >= len(tokens) {
		return "", i
	}
	if tokens[i] != "(" {
		return tokens[i], i + 1
	}
	depth := 0
	var parts []string
	for i < len(tokens) {
		t := tokens[i]
		parts = append(parts, t)
		if t == "(" {
			depth++
		} else if t == ")" {
			depth--
			if depth == 0 {
				i++
				break
			}
		}
		i++
	}
	return strings.Join(parts, " "), i
}

// formatValue converts an SMT-LIB2 literal into a readable Go literal.
func formatValue(raw string, sort Sort) string {
	raw = strings.TrimSpace(raw)
	switch sort.Kind {
	case SortBool:
		return raw
	case SortInt:
		// Handle "( - 42 )"
		trimmed := strings.TrimSpace(strings.TrimSuffix(strings.TrimPrefix(raw, "("), ")"))
		if strings.HasPrefix(trimmed, "- ") {
			return "-" + strings.TrimSpace(strings.TrimPrefix(trimmed, "- "))
		}
		return raw
	case SortBV:
		var u *big.Int
		var ok bool
		if strings.HasPrefix(raw, "#x") {
			u, ok = new(big.Int).SetString(raw[2:], 16)
		} else if strings.HasPrefix(raw, "#b") {
			u, ok = new(big.Int).SetString(raw[2:], 2)
		}
		if !ok || u == nil {
			return raw
		}
		if sort.Signed {
			signBit := new(big.Int).Lsh(big.NewInt(1), uint(sort.Width-1))
			if u.Cmp(signBit) >= 0 {
				mod := new(big.Int).Lsh(big.NewInt(1), uint(sort.Width))
				u.Sub(u, mod)
			}
		}
		return u.String()
	default:
		return raw
	}
}
