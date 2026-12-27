// Package concstream models github.com/sourcegraph/conc/stream.
package concstream

import "github.com/sourcegraph/conc/stream"

// Model runs two tasks whose callbacks are in order.
//
// want 387299 states
//
//tla:model
func Model() {
	const size = 2

	var last int

	tasks := stream.New().WithMaxGoroutines(size)
	for i := range size {
		tasks.Go(func() stream.Callback {
			return func() {
				if last != i {
					panic("out of order")
				}

				last++
			}
		})
	}

	tasks.Wait()
}
