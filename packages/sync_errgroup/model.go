// Package syncerrgroup models golang.org/x/sync/errgroup.
package syncerrgroup

import "golang.org/x/sync/errgroup"

// Model waits for two tasks.
//
// want 1241 states
//
//tla:model
func Model() {
	const tasks = 2

	var group errgroup.Group

	done := make(chan int, tasks)

	for i := range tasks {
		group.Go(func() error {
			done <- i

			return nil
		})
	}

	if group.Wait() != nil || len(done) != tasks {
		panic("a task is missing")
	}
}
