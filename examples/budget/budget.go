package budget

// Spend reports whether another request is allowed under the given limit.
// A limit of 0 means unlimited.
func Spend(requests, limit int) bool {
	return limit == 0 || requests < limit
}

// Budget tracks consumed requests against a limit (0 means unlimited).
type Budget struct {
	Used  int
	Limit int
}

// TrySpend attempts to consume n requests. It returns true and updates Used
// only if the budget permits it without exceeding Limit.
func (b *Budget) TrySpend(n int) bool {
	if n < 0 {
		return false
	}
	if b.Limit == 0 {
		b.Used += n
		return true
	}
	if b.Used <= b.Limit-n {
		b.Used += n
		return true
	}
	return false
}
