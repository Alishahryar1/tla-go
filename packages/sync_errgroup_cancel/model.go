// Package syncerrgroupcancel models golang.org/x/sync/errgroup.
package syncerrgroupcancel

import (
	"context"
	"errors"
	"golang.org/x/sync/errgroup"
)

var errFirst = errors.New("first")

// Model has a task that fails, which cancels the other.
//
// want 207 states
//
//tla:model
func Model() {
	const count = 2

	group, ctx := errgroup.WithContext(context.Background())
	group.SetLimit(count)
	group.Go(func() error { return errFirst })
	group.Go(func() error {
		<-ctx.Done()

		return ctx.Err()
	})

	err := group.Wait()
	if !errors.Is(err, errFirst) {
		panic("another error")
	}

	if !errors.Is(context.Cause(ctx), errFirst) {
		panic("another cause")
	}
}
