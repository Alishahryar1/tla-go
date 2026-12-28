// Package multierror models github.com/hashicorp/go-multierror.
package multierror

import (
	"errors"

	multierror "github.com/hashicorp/go-multierror"
)

var errFailed = errors.New("failed")

// Model collects the errors of two functions.
//
// want 516 states
//
//tla:model
func Model() {
	const count = 2

	var group multierror.Group

	for range count {
		group.Go(func() error { return errFailed })
	}

	err := group.Wait()
	if err.Len() != count {
		panic("an error is missing")
	}
}
