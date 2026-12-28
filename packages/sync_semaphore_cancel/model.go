// Package syncsemaphorecancel models golang.org/x/sync/semaphore.
package syncsemaphorecancel

import (
	"context"
	"golang.org/x/sync/semaphore"
)

// Model cancels one that waits for a semaphore while it is released. None of it may get lost.
//
// want 453 states
//
//tla:model
func Model() {
	const size = 2

	weighted := semaphore.NewWeighted(size)

	ctx, cancel := context.WithCancel(context.Background())
	if weighted.Acquire(ctx, 1) != nil {
		panic("not free")
	}

	done := make(chan struct{})
	go func() {
		defer close(done)

		if weighted.Acquire(ctx, size) == nil {
			weighted.Release(size)
		}
	}()
	go cancel()

	weighted.Release(1)
	<-done

	if !weighted.TryAcquire(size) {
		panic("a part is lost")
	}
}
