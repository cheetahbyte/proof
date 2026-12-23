package deadline

import (
	"errors"
	"time"
)

var (
	ErrDeadline = errors.New("deadline exceeded")
	ErrLimit    = errors.New("limit reached")
)

// Spend reports why a request is refused, or nil. A limit of 0 means unlimited.
func Spend(requests, limit int, deadline, now time.Time) error {
	if !now.Before(deadline) {
		return ErrDeadline
	}
	if limit != 0 && requests >= limit {
		return ErrLimit
	}
	return nil
}
