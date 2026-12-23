package budget

import (
	"testing"

	"github.com/cheetahbyte/proof"
)

func ProofSpend(requests, limit int) {
	proof.Requires(requests >= 0)
	proof.Requires(limit >= 0)

	allowed := Spend(requests, limit)

	proof.Assert(allowed == (limit == 0 || requests < limit))
}

func ProofBudgetTrySpend(b Budget, n int) {
	proof.Requires(b.Used >= 0)
	proof.Requires(b.Limit >= 0)
	proof.Requires(b.Limit == 0 || b.Used <= b.Limit)
	proof.Requires(n >= 0)
	// Prevent signed 64-bit overflow when b.Limit == 0.
	proof.Requires(b.Used <= 1_000_000 && n <= 1_000_000)

	before := b.Used
	ok := b.TrySpend(n)

	if ok {
		proof.Assert(b.Used == before+n)
		proof.Assert(b.Limit == 0 || b.Used <= b.Limit)
	} else {
		proof.Assert(b.Used == before)
		proof.Assert(b.Limit > 0 && before+n > b.Limit)
	}
}

func TestProofs(t *testing.T) {
	proof.Verify(t)
}
