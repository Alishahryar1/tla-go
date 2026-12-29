package translate

import (
	"go/token"

	"golang.org/x/tools/go/ssa"
)

// A program is translated many times, until that finds nothing new that it uses. facts are what
// depends only on its source, so that it is worked out once.
type facts struct {
	order     order
	setup     *relevance                                // without the variables in use
	live      map[bool]map[*ssa.Function]liveness       // by whether a panic can lead to a Recover block
	positions map[*ssa.Function]map[ssa.Value]token.Pos // from debug information
	measured  map[*ssa.Function]*measured               // by the model
	wanted    map[*ssa.Function]*wanted                 // by the model
}

func newFacts() facts {
	return facts{
		order:     order{},
		setup:     nil,
		live:      map[bool]map[*ssa.Function]liveness{false: {}, true: {}},
		positions: map[*ssa.Function]map[ssa.Value]token.Pos{},
		measured:  map[*ssa.Function]*measured{},
		wanted:    map[*ssa.Function]*wanted{},
	}
}
