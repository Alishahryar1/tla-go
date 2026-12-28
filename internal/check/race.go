package check

import (
	"slices"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// A race is a data race between what a goroutine is about to access and what another one
// accessed before, or is about to access too.
type race struct {
	goroutine, other int
	access           tlc.Value // of goroutine
	both             bool      // whether other is about to do its access too
}

// newRace returns a data race in the last state of a trace, or nil if there is none.
func newRace(last tlc.State) *race {
	races := last["races"].Items()
	if len(races) == 0 {
		return nil
	}

	found := races[0].Items()

	return &race{found[0].Int(), found[1].Int(), found[2], found[3].Bool()}
}

// hasEarlier reports whether the step between two states has an access of the other goroutine
// that conflicts with the one of the race. The last of these came after any synchronization, or
// there would be no race.
func (r *race) hasEarlier(before, after tlc.State) bool {
	return after["action"].Items()[0].Int() == r.other &&
		slices.ContainsFunc(before["accesses"].Items(), func(val tlc.Value) bool { return conflict(val, r.access) })
}

// conflict is the operator Conflict of the module. An access has the first cell, the number of
// cells, whether it is a write and whether it is atomic.
func conflict(one, two tlc.Value) bool {
	left, right := one.Items(), two.Items()
	first, count := left[0].Int(), left[1].Int()
	other, length := right[0].Int(), right[1].Int()

	writes, plain := left[2].Bool() || right[2].Bool(), !left[3].Bool() || !right[3].Bool()

	return writes && plain && count > 0 && length > 0 && first < other+length && other < first+count
}
