// Package proof provides primitives for writing formal verification proofs
// over ordinary Go code.
//
// Write proof functions named Proof* in *_proof_test.go (or *_test.go) files
// alongside your production code, then verify them with the `proof` CLI or
// proof.Verify(t) inside a standard Go test:
//
//	func ProofSpend(requests, limit int) {
//	    proof.Requires(requests >= 0)
//	    proof.Requires(limit >= 0)
//
//	    allowed := Spend(requests, limit)
//
//	    proof.Assert(allowed == (limit == 0 || requests < limit))
//	}
package proof

// Requires adds a precondition to the current proof path.
// Only inputs satisfying all Requires conditions are considered during
// formal verification.
func Requires(cond bool) {
	if !cond {
		panic("proof.Requires: precondition violated")
	}
}

// Assume assumes cond holds along the current proof path.
// It is equivalent to Requires and is useful mid-proof.
func Assume(cond bool) {
	if !cond {
		panic("proof.Assume: assumption violated")
	}
}

// Assert states a property that must hold for every input satisfying the
// active preconditions and path conditions. If any counterexample exists,
// verification fails and reports concrete values that violate cond.
func Assert(cond bool) {
	if !cond {
		panic("proof.Assert: assertion failed")
	}
}

// Cover asserts that there exists at least one input reaching this statement
// for which cond is true. It is useful for checking that a branch or
// specification is reachable and not vacuously satisfied.
func Cover(cond bool) {}

// Any returns an unconstrained symbolic value of type T during verification.
// At normal Go runtime it returns the zero value of T.
func Any[T any]() T {
	var zero T
	return zero
}
