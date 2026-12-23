// Package admission decides whether an execution may delegate to a child.
package admission

import (
	"errors"
	"fmt"
	"strings"
	"time"
	"unicode/utf8"
)

const (
	maxDepth      = 2
	MaxActive     = 4
	MaxAdmitted   = 16
	MaxBriefBytes = 64 << 10
)

var (
	ErrInvalid      = errors.New("invalid request")
	ErrNotPermitted = errors.New("delegation not permitted")
	ErrDeadline     = errors.New("deadline exceeded")
	ErrLimit        = errors.New("limit reached")
)

type Level struct {
	Depth       int       // 0 for the root execution
	MayDelegate bool      // whether this execution may admit a child
	Deadline    time.Time // shared by the whole tree
}

// Request is a parent's complete, already parsed delegation call.
type Request struct {
	Brief           string
	AllowDelegation bool // let the child admit one more level
}

// Tree holds the shared counts of the root's delegation tree at admission.
type Tree struct {
	Active   int // admitted descendants not yet terminal
	Admitted int // all descendants admitted so far
}

func Admit(parent Level, req Request, tree Tree, now time.Time) (Level, error) {
	if !parent.MayDelegate || parent.Depth >= maxDepth {
		return Level{}, ErrNotPermitted
	}
	if req.AllowDelegation && parent.Depth+1 >= maxDepth {
		return Level{}, fmt.Errorf("%w: a grandchild cannot be allowed to delegate", ErrNotPermitted)
	}
	if err := checkBrief(req.Brief); err != nil {
		return Level{}, err
	}
	if !now.Before(parent.Deadline) {
		return Level{}, ErrDeadline
	}
	if tree.Active >= MaxActive || tree.Admitted >= MaxAdmitted {
		return Level{}, ErrLimit
	}
	return Level{Depth: parent.Depth + 1, MayDelegate: req.AllowDelegation, Deadline: parent.Deadline}, nil
}

func checkBrief(brief string) error {
	switch {
	case strings.TrimSpace(brief) == "":
		return fmt.Errorf("%w: the brief is empty", ErrInvalid)
	case !utf8.ValidString(brief):
		return fmt.Errorf("%w: the brief is not valid UTF-8", ErrInvalid)
	case len(brief) > MaxBriefBytes:
		return fmt.Errorf("%w: the brief exceeds %d bytes", ErrInvalid, MaxBriefBytes)
	}
	return nil
}
