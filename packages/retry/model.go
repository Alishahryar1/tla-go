// Package retry models github.com/avast/retry-go/v4.
package retry

import (
	"context"
	"errors"
	"time"

	"github.com/avast/retry-go/v4"
)

const tries = 3

var errFailed = errors.New("failed")

// Model retries, after random delays, until it succeeds or its context is canceled.
//
// want 314 states
//
//tla:model
func Model() {
	ctx, cancel := context.WithCancel(context.Background())
	go cancel()

	count := 0

	err := retry.Do(func() error {
		count++
		if count < tries {
			return errFailed
		}

		return nil
	}, retry.Attempts(tries), retry.Context(ctx), retry.Delay(time.Second), retry.MaxJitter(time.Second))
	if err == nil && count != tries {
		panic("wrong number of tries")
	}
}
