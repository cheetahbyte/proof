package verifier

import (
	"go/ast"
	"go/token"
	"go/types"
	"time"

	"github.com/cheetahbyte/proof/internal/smt"
)

// Config configures the formal verifier.
type Config struct {
	SolverBinary  string        // path to z3 binary (defaults to "z3")
	MaxUnwind     int           // maximum loop unrolling iterations (default 16)
	Timeout       time.Duration // per-query solver timeout (default 30s, negative disables)
	MathInts      bool          // use unbounded SMT Int instead of Go fixed-width bitvectors
	CheckOverflow bool          // check arithmetic operations for signed/unsigned overflow
	DumpSMT       bool          // include generated SMT-LIB2 scripts in results
}

func (c *Config) defaults() {
	if c.SolverBinary == "" {
		c.SolverBinary = "z3"
	}
	if c.MaxUnwind <= 0 {
		c.MaxUnwind = 16
	}
	if c.Timeout == 0 {
		c.Timeout = 30 * time.Second
	}
}

// ObligationKind distinguishes Assert, Cover, and implicit safety checks.
type ObligationKind int

const (
	OblAssert ObligationKind = iota
	OblCover
	OblSafety // e.g. division by zero, bounds check, overflow, panic
	OblUnwind // a loop or recursion bound must be unreachable
)

func (k ObligationKind) String() string {
	return [...]string{"assertion", "cover", "safety check", "unwinding bound"}[k]
}

// Obligation is a verification condition at one source position, combined over
// every symbolic path that reaches it.
type Obligation struct {
	Kind    ObligationKind
	Pos     token.Position
	Message string // e.g. source expression or safety description

	// Cases is satisfiable iff the obligation is violated, or, for OblCover, witnessed.
	Cases []smt.Expr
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
	Package    string
	Name       string
	Pos        token.Position
	Passed     bool
	Vacuous    bool // true if no input reaches the end of the proof; such proofs do not pass
	Assertions int
	Covers     int
	Outcomes   []CheckOutcome
	Duration   time.Duration
	Err        error

	reached map[*ast.FuncDecl]bool // functions whose bodies were analysed
}

// Detail explains a failed outcome that has no counterexample.
func (o CheckOutcome) Detail() string {
	switch {
	case o.Status == smt.StatusUnknown:
		return "solver returned unknown (timeout or undecidable query)"
	case o.Obligation.Kind == OblCover:
		return "unreachable (no input satisfies it)"
	}
	return ""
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
	ValError  // identity of an error created by errors.New, or nil
	ValBoxed  // some other non-nil error
	ValTime   // instant of a time.Time
	ValString // identity of a string
)

// Value is a symbolic Go value.
type Value struct {
	Kind   ValueKind
	Type   types.Type
	Expr   smt.Expr         // ValScalar, ValError, ValTime, ValString
	Fields map[string]Value // ValStruct
	Elems  []Value          // ValArray
	Addr   int              // ValPtr: heap cell
	Path   []step           // ValPtr: path into the cell
	Items  []Value          // ValTuple
}

// state represents one symbolic execution path.
type state struct {
	pc       smt.Expr
	env      map[*types.Var]int
	heap     map[int]Value
	nextAddr *int // shared by all states of a proof, so addresses stay unique when merging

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
		nextAddr: new(int),
	}
}

func (s *state) clone() *state {
	ns := &state{
		pc:         s.pc,
		env:        make(map[*types.Var]int, len(s.env)),
		heap:       make(map[int]Value, len(s.heap)),
		nextAddr:   s.nextAddr,
		returned:   s.returned,
		retVals:    s.retVals,
		broke:      s.broke,
		continued:  s.continued,
		terminated: s.terminated,
	}
	for k, v := range s.env {
		ns.env[k] = v
	}
	for k, v := range s.heap {
		ns.heap[k] = v
	}
	return ns
}

func (s *state) alloc(val Value) int {
	*s.nextAddr++
	addr := *s.nextAddr
	s.heap[addr] = val
	return addr
}

func (s *state) active() bool {
	return !s.returned && !s.broke && !s.continued && !s.terminated
}
