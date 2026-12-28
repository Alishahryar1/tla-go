// Package concstreamorder models github.com/sourcegraph/conc/stream.
package concstreamorder

import "github.com/sourcegraph/conc/stream"

// Model has two tasks on two goroutines, whose results must come in order.
//
// want 2440 states
//
//tla:model
func Model() {
	const count = 2

	tasks := stream.New().WithMaxGoroutines(count)
	last := 0

	for num := range count {
		tasks.Go(func() stream.Callback {
			return func() {
				if last != num {
					panic("the wrong order")
				}

				last++
			}
		})
	}

	tasks.Wait()

	if last != count {
		panic("a result is lost")
	}
}
