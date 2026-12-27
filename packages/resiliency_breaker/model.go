// Package resiliencybreaker models github.com/eapache/go-resiliency/breaker.
package resiliencybreaker

import "github.com/eapache/go-resiliency/breaker"

// Model runs two calls at once.
//
// want 196 states
//
//tla:model
func Model() {
	circuit := breaker.New(1, 1, 1)
	run := func() {
		err := circuit.Run(func() error { return nil })
		if err != nil {
			panic(err)
		}
	}

	go run()

	run()
}
