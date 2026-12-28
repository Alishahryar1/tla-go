// Package syncsemaphore models golang.org/x/sync/semaphore.
package syncsemaphore

import (
	"context"

	"golang.org/x/sync/semaphore"
)

// Model has two goroutines that want all of a semaphore.
//
// want 163 states
//
//tla:model
func Model() {
	weighted := semaphore.NewWeighted(1)

	go func() {
		err := weighted.Acquire(context.Background(), 1)
		if err != nil {
			panic(err)
		}

		weighted.Release(1)
	}()

	if weighted.TryAcquire(1) {
		weighted.Release(1)
	}
}
