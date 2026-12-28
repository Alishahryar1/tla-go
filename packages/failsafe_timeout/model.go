// Package failsafe_timeout models github.com/failsafe-go/failsafe-go/timeout.
package failsafe_timeout

import (
	"errors"
	"time"

	"github.com/failsafe-go/failsafe-go"
	"github.com/failsafe-go/failsafe-go/timeout"
)

// Model runs a function that ends just when its time is up.
//
// want 3272 states
//
//tla:model
func Model() {
	err := failsafe.With(timeout.New[any](time.Second)).Run(func() error {
		time.Sleep(time.Second)

		return nil
	})
	if err != nil && !errors.Is(err, timeout.ErrExceeded) {
		panic(err)
	}
}
