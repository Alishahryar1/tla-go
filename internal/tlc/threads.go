package tlc

import (
	"context"
	"sync"
	"time"
)

// With many threads, which violation TLC finds first is a matter of luck, and the trace may not
// be the shortest. But if there is none, it always goes through the same states. So many
// threads can tell that nothing is wrong, and one thread finds out what is.
//
// Both at the same time would be slower on a computer with few processors.

// inTurns returns what alone finds, or together if that passes. Together is for large models,
// since it has to read the module again. So it takes over once alone has gone through states
// for as long as it took to get there, which is when it calls begun.
func inTurns(
	ctx context.Context, alone func(ctx context.Context, begun func()) (*Result, error),
	together func(ctx context.Context) (*Result, error),
) (*Result, error) {
	result, isLarge, err := shortly(ctx, alone)
	if !isLarge {
		return result, err
	}

	result, err = together(ctx)
	if ctx.Err() != nil || err == nil && result.Outcome == Passed {
		return result, err
	}

	return alone(ctx, func() {})
}

// shortly runs alone until that takes too long. Then it stops it and returns true.
func shortly(
	ctx context.Context, alone func(ctx context.Context, begun func()) (*Result, error),
) (*Result, bool, error) {
	ctx, stop := context.WithCancel(ctx)
	defer stop()

	var (
		lock    sync.Mutex
		ended   bool
		isLarge bool
	)

	start := time.Now()

	result, err := alone(ctx, func() {
		time.AfterFunc(time.Since(start), func() {
			lock.Lock()
			defer lock.Unlock()

			if !ended {
				isLarge = true

				stop()
			}
		})
	})

	lock.Lock()
	defer lock.Unlock()

	ended = true

	return result, isLarge, err
}
