// Package retrycancel models github.com/avast/retry-go/v4.
package retrycancel

import (
	"context"
	"errors"
	"github.com/avast/retry-go/v4"
	"time"
)

var errFailed = errors.New("failed")

// Model cancels a call that is tried again and again.
//
// want 165 states
//
//tla:model
func Model() {
	const attempts = 2

	ctx, cancel := context.WithCancel(context.Background())
	tries := 0

	go cancel()

	err := retry.Do(func() error {
		tries++

		return errFailed
	}, retry.Context(ctx), retry.Attempts(attempts), retry.Delay(time.Second))
	if err == nil {
		panic("there is no error")
	}

	if tries > attempts {
		panic("too many tries")
	}
}
