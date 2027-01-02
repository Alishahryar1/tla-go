package tlc

import "context"

// InTurns calls inTurns.
func InTurns(
	ctx context.Context, alone func(context.Context, func()) (*Result, error),
	together func(context.Context) (*Result, error),
) (*Result, error) {
	return inTurns(ctx, alone, together)
}

// ResultOf returns what it means if TLC wrote output and trace, and exited with code.
func ResultOf(code int, output string, trace []byte) (*Result, error) {
	return (&answer{code, output, trace}).result()
}
