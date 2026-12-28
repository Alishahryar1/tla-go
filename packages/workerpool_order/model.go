// Package workerpoolorder models github.com/gammazero/workerpool.
package workerpoolorder

import "github.com/gammazero/workerpool"

// Model has one worker, which must run the tasks in order.
//
// want 5996 states
//
//tla:model
func Model() {
	const count = 2

	pool := workerpool.New(1)
	last := 0

	for num := range count {
		pool.Submit(func() {
			if last != num {
				panic("the wrong task")
			}

			last++
		})
	}

	pool.StopWait()

	if last != count {
		panic("a task did not run")
	}
}
