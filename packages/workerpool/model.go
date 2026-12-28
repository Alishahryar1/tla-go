// Package workerpool models github.com/gammazero/workerpool.
package workerpool

import "github.com/gammazero/workerpool"

// Model stops a pool while it has a task.
//
// want 4978 states
//
//tla:model
func Model() {
	pool := workerpool.New(1)
	num := 0

	pool.Submit(func() { num++ })
	pool.StopWait()

	if num != 1 {
		panic("the task did not run")
	}
}
