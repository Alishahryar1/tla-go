// Package rxgopool models github.com/reactivex/rxgo/v2.
package rxgopool

import (
	"context"

	"github.com/reactivex/rxgo/v2"
)

// Model maps three items in a pool of two goroutines and adds up the results.
//
// want 1541 states
//
//tla:model
func Model() {
	const goroutines, factor, want = 2, 10, 60

	tenfold := func(_ context.Context, item any) (any, error) {
		number, ok := item.(int)
		if !ok {
			panic("not a number")
		}

		return number * factor, nil
	}

	numbers, sum := []int{1, 2, 3}, 0

	for item := range rxgo.Just(numbers)().Map(tenfold, rxgo.WithPool(goroutines)).Observe() {
		number, ok := item.V.(int)
		if !ok {
			panic("not a number")
		}

		sum += number
	}

	if sum != want {
		panic("lost an item")
	}
}
