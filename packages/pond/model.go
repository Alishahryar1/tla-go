// Package pond models github.com/alitto/pond/v2.
package pond

import "github.com/alitto/pond/v2"

// Model runs a task and stops the pool.
//
// want 18511 states
//
//tla:model
func Model() {
	done := false

	pool := pond.NewPool(1)
	pool.Submit(func() { done = true })
	pool.StopAndWait()

	if !done {
		panic("the pool stopped before the task ran")
	}
}
