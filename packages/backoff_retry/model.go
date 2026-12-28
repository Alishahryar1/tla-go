// Package backoff_retry models Retry of github.com/cenkalti/backoff/v5.
package backoff_retry

import (
	"context"
	"errors"

	"github.com/cenkalti/backoff/v5"
)

const tries = 3

var errFailed = errors.New("failed")

// Model retries, after random delays, until it succeeds or its context is canceled.
//
// want 2337 states
//
//tla:model
func Model() {
	ctx, cancel := context.WithCancel(context.Background())
	go cancel()

	count := 0

	got, err := backoff.Retry(ctx, func() (int, error) {
		count++
		if count < tries {
			return 0, errFailed
		}

		return count, nil
	}, backoff.WithMaxElapsedTime(0))
	if err == nil && got != tries {
		panic("wrong number of tries")
	}
}
