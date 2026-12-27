// Package resiliencybatcher models github.com/eapache/go-resiliency/batcher.
package resiliencybatcher

import "github.com/eapache/go-resiliency/batcher"

// Model runs two values at once.
//
// want 2441516 states
//
//tla:model
func Model() {
	batches := batcher.New(1, func([]any) error { return nil })
	run := func() {
		err := batches.Run(1)
		if err != nil {
			panic(err)
		}
	}

	go run()

	run()
}
