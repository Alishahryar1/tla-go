// Package failsafe_retry models github.com/failsafe-go/failsafe-go/retrypolicy.
package failsafe_retry

import (
	"errors"

	"github.com/failsafe-go/failsafe-go"
	"github.com/failsafe-go/failsafe-go/retrypolicy"
)

var errOnce = errors.New("once")

// Model runs a function that fails the first time.
//
// want 2367 states
//
//tla:model
func Model() {
	policy := retrypolicy.NewBuilder[any]().WithMaxRetries(1).Build()
	tries := 0

	err := failsafe.With(policy).Run(func() error {
		tries++
		if tries == 1 {
			return errOnce
		}

		return nil
	})
	if err != nil || tries != 2 {
		panic("not tried again")
	}
}
