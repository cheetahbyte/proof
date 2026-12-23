package deadline

import (
	"testing"
	"time"

	"github.com/cheetahbyte/proof"
)

func ProofSpend(requests, limit int, deadline, now time.Time) {
	proof.Requires(requests >= 0 && limit >= 0)

	err := Spend(requests, limit, deadline, now)
	expired := !now.Before(deadline)
	hasBudget := limit == 0 || requests < limit

	proof.Assert((err == nil) == (!expired && hasBudget))
	proof.Assert((err == ErrDeadline) == expired) // deadline wins over limit
	proof.Assert((err == ErrLimit) == (!expired && !hasBudget))
}

func TestProofs(t *testing.T) { proof.Verify(t) }
