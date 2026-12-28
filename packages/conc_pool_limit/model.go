// Package concpoollimit models github.com/sourcegraph/conc/pool.
package concpoollimit

import (
	"github.com/sourcegraph/conc/pool"
	"sync/atomic"
)

// Model runs three tasks, never more than two at once.
//
// want 748 states
//
//tla:model
func Model() {
	const limit, count = 2, 3

	var running, done atomic.Int32

	tasks := pool.New().WithMaxGoroutines(limit)
	for range count {
		tasks.Go(func() {
			if running.Add(1) > limit {
				panic("too many tasks at once")
			}

			running.Add(-1)
			done.Add(1)
		})
	}

	tasks.Wait()

	if done.Load() != count {
		panic("a task did not run")
	}
}
