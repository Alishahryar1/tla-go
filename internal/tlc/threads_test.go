package tlc_test

import (
	"context"
	"errors"
	"testing"
	"time"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

var (
	errBroken  = errors.New("broken")
	errStopped = errors.New("stopped")
)

func found(outcome tlc.Outcome, states int) *tlc.Result {
	return &tlc.Result{Outcome: outcome, Invariant: "", States: states, Trace: nil}
}

// large returns a run with one thread that takes too long the first time, and then returns
// result. It counts the runs in runs.
func large(result *tlc.Result, runs *int) func(context.Context, func()) (*tlc.Result, error) {
	return func(ctx context.Context, begun func()) (*tlc.Result, error) {
		*runs++
		if *runs > 1 {
			return result, nil
		}

		begun()
		<-ctx.Done()

		return nil, errStopped
	}
}

// TestManyThreadsPass checks that one thread does not go on if many have seen all states.
func TestManyThreadsPass(t *testing.T) {
	t.Parallel()

	const states = 3

	runs := 0

	got, err := tlc.InTurns(t.Context(), large(nil, &runs),
		func(context.Context) (*tlc.Result, error) { return found(tlc.Passed, states), nil })
	if err != nil || got.Outcome != tlc.Passed || got.States != states || runs != 1 {
		t.Errorf("got %v, %v after %d runs with one thread, want a pass after one", got, err, runs)
	}
}

// TestOneThreadDecides checks that whatever else many threads find is not returned, as it can
// be something else each time.
func TestOneThreadDecides(t *testing.T) {
	t.Parallel()

	for name, others := range map[string]func(context.Context) (*tlc.Result, error){
		"violation": func(context.Context) (*tlc.Result, error) { return found(tlc.Deadlock, 1), nil },
		"error":     func(context.Context) (*tlc.Result, error) { return nil, errBroken },
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()

			const states = 2

			runs := 0

			got, err := tlc.InTurns(t.Context(), large(found(tlc.Invariant, states), &runs), others)
			if err != nil || got.Outcome != tlc.Invariant || got.States != states {
				t.Errorf("got %v, %v, want what one thread found", got, err)
			}
		})
	}
}

// TestSmallModelsNeedOneThread checks that many threads only start if it takes longer to go
// through the states than it took to read the module.
func TestSmallModelsNeedOneThread(t *testing.T) {
	t.Parallel()

	_, err := tlc.InTurns(t.Context(), func(ctx context.Context, begun func()) (*tlc.Result, error) {
		const several = 10

		time.Sleep(several * pause)
		begun()

		if ctx.Err() != nil {
			t.Error("the run was stopped")
		}

		return nil, errBroken
	}, func(context.Context) (*tlc.Result, error) {
		t.Error("the others started")

		return found(tlc.Passed, 1), nil
	})
	if !errors.Is(err, errBroken) {
		t.Errorf("got %v, want the error of one thread", err)
	}
}

// TestStopsInTurns checks that no other run starts if the caller stops the check.
func TestStopsInTurns(t *testing.T) {
	t.Parallel()

	ctx, stop := context.WithCancel(t.Context())
	runs := 0

	_, err := tlc.InTurns(ctx, large(found(tlc.Passed, 1), &runs), func(context.Context) (*tlc.Result, error) {
		stop()

		return nil, errStopped
	})
	if !errors.Is(err, errStopped) || runs != 1 {
		t.Errorf("got %v after %d runs with one thread, want it to stop after one", err, runs)
	}
}
