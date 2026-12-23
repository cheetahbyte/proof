package verifier

import (
	"go/types"

	"github.com/cheetahbyte/proof/internal/smt"
)

// mergeStates joins paths that have reached the same program point, so that
// consecutive branches cost linear rather than exponential work. Paths that
// cannot be merged (such as differing pointers) stay separate.
func (c *execCtx) mergeStates(states []*state) []*state {
	type flags struct{ returned, broke, continued bool }
	last := make(map[flags]int)
	var out []*state
	for _, s := range states {
		if b, ok := s.pc.BoolVal(); s.terminated || ok && !b {
			continue
		}
		key := flags{s.returned, s.broke, s.continued}
		if i, ok := last[key]; ok {
			if m := c.merge(out[i], s); m != nil {
				out[i] = m
				continue
			}
		}
		last[key] = len(out)
		out = append(out, s)
	}
	return out
}

// merge returns nil if a and b cannot be represented as one state. Their path
// conditions are disjoint because both descend from a fork, so a.pc selects.
func (c *execCtx) merge(a, b *state) *state {
	if len(a.retVals) != len(b.retVals) {
		return nil
	}
	cond := c.shareExpr(a.pc)
	m := &state{
		pc:        c.shareExpr(smt.Or(cond, b.pc)),
		env:       make(map[*types.Var]int, len(a.env)),
		heap:      make(map[int]Value, len(a.heap)),
		nextAddr:  a.nextAddr,
		returned:  a.returned,
		broke:     a.broke,
		continued: a.continued,
	}
	for v, addr := range a.env {
		other, ok := b.env[v]
		if !ok {
			continue // declared inside one branch, so out of scope here
		}
		if other != addr {
			return nil
		}
		m.env[v] = addr
	}
	for addr, v := range b.heap {
		m.heap[addr] = v
	}
	for addr, av := range a.heap {
		if bv, ok := b.heap[addr]; ok {
			merged, err := iteValue(cond, av, bv)
			if err != nil {
				return nil
			}
			av = merged
		}
		m.heap[addr] = av
	}
	for i := range a.retVals {
		v, err := iteValue(cond, a.retVals[i], b.retVals[i])
		if err != nil {
			return nil
		}
		m.retVals = append(m.retVals, v)
	}
	for addr, v := range m.heap {
		m.heap[addr] = c.share(v)
	}
	for i, v := range m.retVals {
		m.retVals[i] = c.share(v)
	}
	return m
}

// mergeResults merges active states that each produced one expression value.
func (c *execCtx) mergeResults(vals []Value, states []*state) ([]Value, []*state) {
	for i, s := range states {
		s.retVals = []Value{vals[i]}
	}
	states = c.mergeStates(states)
	vals = make([]Value, len(states))
	for i, s := range states {
		vals[i], s.retVals = s.retVals[0], nil
	}
	return vals, states
}
