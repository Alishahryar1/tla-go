// Package resiliencydeadline models github.com/eapache/go-resiliency/deadline.
package resiliencydeadline

import (
	"errors"

	"github.com/eapache/go-resiliency/deadline"
)

// Model runs work that ends in time or does not.
//
// want 36 states
//
//tla:model
func Model() {
	err := deadline.New(1).Run(func(<-chan struct{}) error { return nil })
	if err != nil && !errors.Is(err, deadline.ErrTimedOut) {
		panic(err)
	}
}
