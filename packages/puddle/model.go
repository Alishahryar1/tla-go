// Package puddle models github.com/jackc/puddle/v2.
package puddle

import (
	"context"

	"github.com/jackc/puddle/v2"
)

// Model takes and returns a resource, and closes the pool.
//
// want 3293 states
//
//tla:model
func Model() {
	pool, err := puddle.NewPool(&puddle.Config[int]{
		Constructor: func(context.Context) (int, error) { return 1, nil },
		Destructor:  func(int) {},
		MaxSize:     1,
	})
	if err != nil {
		panic(err)
	}

	resource, err := pool.Acquire(context.Background())
	if err != nil {
		panic(err)
	}

	resource.Release()
	pool.Close()
}
