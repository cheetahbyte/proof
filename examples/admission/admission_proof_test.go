package admission

import (
	"errors"
	"strings"
	"testing"
	"time"
	"unicode/utf8"

	"github.com/cheetahbyte/proof"
)

func ProofAdmit(parent Level, req Request, tree Tree, now time.Time) {
	proof.Requires(parent.Depth >= 0)

	child, err := Admit(parent, req, tree, now)
	proof.Cover(err == nil)

	if err != nil {
		proof.Assert(child.Depth == 0 && !child.MayDelegate && child.Deadline.IsZero())
		proof.Assert(errors.Is(err, ErrNotPermitted) || errors.Is(err, ErrInvalid) ||
			errors.Is(err, ErrDeadline) || errors.Is(err, ErrLimit))
		return
	}
	proof.Assert(parent.MayDelegate)
	proof.Assert(child.Depth == parent.Depth+1 && child.Depth <= maxDepth)
	proof.Assert(child.MayDelegate == req.AllowDelegation)
	proof.Assert(!child.MayDelegate || child.Depth < maxDepth)
	proof.Assert(child.Deadline.Equal(parent.Deadline) && now.Before(child.Deadline))
	proof.Assert(tree.Active+1 <= MaxActive && tree.Admitted+1 <= MaxAdmitted)
	proof.Assert(checkBrief(req.Brief) == nil)
}

// ProofAdmitExact pins down the outcome for every input, including when Admit
// must succeed and which error wins.
func ProofAdmitExact(parent Level, req Request, tree Tree, now time.Time) {
	proof.Requires(parent.Depth >= 0)

	child, err := Admit(parent, req, tree, now)

	permitted := parent.MayDelegate && parent.Depth < maxDepth &&
		(!req.AllowDelegation || parent.Depth+1 < maxDepth)
	validBrief := strings.TrimSpace(req.Brief) != "" && utf8.ValidString(req.Brief) &&
		len(req.Brief) <= MaxBriefBytes
	inTime := now.Before(parent.Deadline)
	hasRoom := tree.Active < MaxActive && tree.Admitted < MaxAdmitted

	switch {
	case !permitted:
		proof.Assert(errors.Is(err, ErrNotPermitted))
	case !validBrief:
		proof.Assert(errors.Is(err, ErrInvalid))
	case !inTime:
		proof.Assert(errors.Is(err, ErrDeadline))
	case !hasRoom:
		proof.Assert(errors.Is(err, ErrLimit))
	default:
		proof.Assert(err == nil)
		proof.Assert(child.Depth == parent.Depth+1)
		proof.Assert(child.MayDelegate == req.AllowDelegation)
		proof.Assert(child.Deadline.Equal(parent.Deadline))
	}
	if err != nil {
		proof.Assert(child.Depth == 0 && !child.MayDelegate && child.Deadline.IsZero())
	}
}

func ProofCheckBrief(brief string) {
	err := checkBrief(brief)
	valid := strings.TrimSpace(brief) != "" && utf8.ValidString(brief) && len(brief) <= MaxBriefBytes

	proof.Assert((err == nil) == valid)
	proof.Assert(valid || errors.Is(err, ErrInvalid))
}

// Whatever the inputs, a grandchild can never admit anyone.
func ProofNoGreatGrandchild(root Level, r1, r2, r3 Request, t1, t2, t3 Tree, n1, n2, n3 time.Time) {
	proof.Requires(root.Depth == 0)
	child, err := Admit(root, r1, t1, n1)
	proof.Assume(err == nil)
	grandchild, err := Admit(child, r2, t2, n2)
	proof.Assume(err == nil)
	_, err = Admit(grandchild, r3, t3, n3)
	proof.Assert(errors.Is(err, ErrNotPermitted))
}

func TestProofs(t *testing.T) { proof.Verify(t) }
