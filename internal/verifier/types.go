package verifier

import (
	"fmt"
	"go/token"
	"go/types"
	"time"

	"proof/internal/smt"
)

// Config configures the formal verifier.
type Config struct {
	SolverBinary  string // path to z3 binary (defaults to "z3")
	MaxUnwind     int    // maximum loop unrolling iterations (default 16)
	MathInts      bool   // use unbounded SMT Int instead of Go fixed-width bitvectors
	CheckOverflow bool   // check arithmetic operations for signed/unsigned overflow
	DumpSMT       bool   // include generated SMT-LIB2 scripts in results
}

func (c *Config) defaults() {
	if c.SolverBinary == "" {
		c.SolverBinary = "z3"
	}
	if c.MaxUnwind <= 0 {
		c.MaxUnwind = 16
	}
}

// ObligationKind distinguishes Assert, Cover, and implicit safety checks.
type ObligationKind int

const (
	OblAssert ObligationKind = iota
	OblCover
	OblSafety // e.g. division by zero, bounds check, overflow, panic
)

// Obligation is a single verification condition collected along a symbolic path.
type Obligation struct {
	Kind     ObligationKind
	Pos      token.Position
	Message  string // e.g. source expression or safety description
	PathCond smt.Expr
	Cond     smt.Expr
}

// CheckOutcome records the solver verdict for a single obligation.
type CheckOutcome struct {
	Obligation     Obligation
	Passed         bool
	Status         smt.Status
	Counterexample map[string]string // non-nil when Assert/Safety fails, or witness for Cover
	SMTScript      string
}

// ProofResult summarizes verification of a single Proof* function.
type ProofResult struct {
	Package        string
	Name           string
	Pos            token.Position
	Passed         bool
	Vacuous        bool // true if preconditions are unsatisfiable
	UnwindExceeded bool // true if a loop hit MaxUnwind
	Assertions     int
	Covers         int
	Outcomes       []CheckOutcome
	Duration       time.Duration
	Err            error
}

// ValueKind identifies the runtime kind of a symbolic Go value.
type ValueKind int

const (
	ValScalar ValueKind = iota
	ValStruct
	ValArray
	ValPtr
	ValTuple
	ValNil
)

// Value is a symbolic Go value.
type Value struct {
	Kind   ValueKind
	Type   types.Type
	Expr   smt.Expr         // ValScalar
	Fields map[string]Value // ValStruct
	Elems  []Value          // ValArray
	Addr   int              // ValPtr
	Items  []Value          // ValTuple
}

func (v Value) clone() Value {
	out := v
	if v.Fields != nil {
		out.Fields = make(map[string]Value, len(v.Fields))
		for k, fv := range v.Fields {
			out.Fields[k] = fv.clone()
		}
	}
	if v.Elems != nil {
		out.Elems = make([]Value, len(v.Elems))
		for i, ev := range v.Elems {
			out.Elems[i] = ev.clone()
		}
	}
	if v.Items != nil {
		out.Items = make([]Value, len(v.Items))
		for i, iv := range v.Items {
			out.Items[i] = iv.clone()
		}
	}
	return out
}

// state represents one symbolic execution path.
type state struct {
	pc       smt.Expr
	env      map[*types.Var]int
	heap     map[int]Value
	nextAddr int

	// Control-flow flags for the current frame/loop.
	returned   bool
	retVals    []Value
	broke      bool
	continued  bool
	terminated bool // e.g. panic or infeasible path
}

func newState() *state {
	return &state{
		pc:       smt.BoolConst(true),
		env:      make(map[*types.Var]int),
		heap:     make(map[int]Value),
		nextAddr: 1,
	}
}

func (s *state) clone() *state {
	ns := &state{
		pc:         s.pc,
		env:        make(map[*types.Var]int, len(s.env)),
		heap:       make(map[int]Value, len(s.heap)),
		nextAddr:   s.nextAddr,
		returned:   s.returned,
		broke:      s.broke,
		continued:  s.continued,
		terminated: s.terminated,
	}
	for k, v := range s.env {
		ns.env[k] = v
	}
	for k, v := range s.heap {
		ns.heap[k] = v.clone()
	}
	if s.retVals != nil {
		ns.retVals = make([]Value, len(s.retVals))
		for i, rv := range s.retVals {
			ns.retVals[i] = rv.clone()
		}
	}
	return ns
}

func (s *state) alloc(val Value) int {
	addr := s.nextAddr
	s.nextAddr++
	s.heap[addr] = val
	return addr
}

func (s *state) bind(v *types.Var, val Value) {
	addr := s.alloc(val)
	s.env[v] = addr
}

func (s *state) getVar(v *types.Var) (Value, error) {
	addr, ok := s.env[v]
	if !ok {
		return Value{}, fmt.Errorf("unbound variable %s", v.Name())
	}
	return s.heap[addr], nil
}

func (s *state) setVar(v *types.Var, val Value) {
	if addr, ok := s.env[v]; ok {
		s.heap[addr] = val
		return
	}
	s.bind(v, val)
}

func (s *state) active() bool {
	return !s.returned && !s.broke && !s.continued && !s.terminated
}
