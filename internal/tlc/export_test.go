package tlc

import "context"

// InTurns calls inTurns.
func InTurns(
	ctx context.Context, alone func(context.Context, func()) (*Result, error),
	together func(context.Context) (*Result, error),
) (*Result, error) {
	return inTurns(ctx, alone, together)
}
