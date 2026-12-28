// Package concpool models github.com/sourcegraph/conc/pool.
package concpool

import "github.com/sourcegraph/conc/pool"

// Model runs two tasks on one goroutine.
//
// want 43 states
//
//tla:model
func Model() {
	tasks := pool.New().WithMaxGoroutines(1)
	tasks.Go(func() {})
	tasks.Go(func() {})
	tasks.Wait()
}
