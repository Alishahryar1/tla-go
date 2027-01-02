package translate

import (
	"context"
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Missing returns the packages that one attempt to translate the first model finds missing.
func (p *Package) Missing() []string {
	const steps = 1000

	opts := Options{
		Wide: false, Steps: steps, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	return p.attempt(context.Background(), p.Models[0], opts).more
}

// MayNotEnd reports whether a function has a loop that may go on forever without
// synchronization, by the names of the functions of the package.
func (p *Package) MayNotEnd() map[string]bool {
	found := map[string]bool{}

	for name, member := range p.ssa.Members {
		if function, ok := member.(*ssa.Function); ok {
			found[name] = len(endlessJumps(function)) > 0
		}
	}

	return found
}

// CheckMirrors compares the types of a replacement that are marked with those of the original.
func CheckMirrors(file *ast.File, pkg, original *types.Package) error {
	return checkMirrors(file, pkg, original)
}
