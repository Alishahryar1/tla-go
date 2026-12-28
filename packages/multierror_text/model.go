// Package multierrortext models github.com/hashicorp/go-multierror.
package multierrortext

import (
	"errors"
	multierror "github.com/hashicorp/go-multierror"
)

var errFailed = errors.New("failed")

// Model has functions of which only one fails, and looks at the text.
//
// want 64 states
//
//tla:model
func Model() {
	var group multierror.Group
	group.Go(func() error { return nil })
	group.Go(func() error { return errFailed })

	err := group.Wait().ErrorOrNil()
	if !errors.Is(err, errFailed) {
		panic("the error is lost")
	}

	if err.Error() != "1 error occurred:\n\t* failed\n\n" {
		panic(err.Error())
	}
}
