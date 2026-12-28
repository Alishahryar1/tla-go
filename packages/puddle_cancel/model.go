// Package puddlecancel models github.com/jackc/puddle/v2.
package puddlecancel

import (
	"context"
	"github.com/jackc/puddle/v2"
)

// Model cancels one that waits for the only resource while it is given back.
//
// want 129166 states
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

	first, err := pool.Acquire(context.Background())
	if err != nil {
		panic(err)
	}

	ctx, cancel := context.WithCancel(context.Background())

	done := make(chan struct{})
	go func() {
		defer close(done)

		second, err := pool.Acquire(ctx)
		if err == nil {
			second.Release()
		}
	}()
	go cancel()

	first.Release()
	<-done

	if pool.Stat().AcquiredResources() != 0 {
		panic("a resource is lost")
	}
}
