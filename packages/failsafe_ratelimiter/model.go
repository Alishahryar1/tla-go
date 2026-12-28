// Package failsafe_ratelimiter models github.com/failsafe-go/failsafe-go/ratelimiter.
package failsafe_ratelimiter

import (
	"time"

	"github.com/failsafe-go/failsafe-go/ratelimiter"
)

// Model has two goroutines ask for the only permit of a second.
//
// want 26387 states
//
//tla:model
func Model() {
	limiter := ratelimiter.NewBursty[any](1, time.Second)
	second := make(chan bool, 1)

	go func() { second <- limiter.TryAcquirePermit() }()

	first := limiter.TryAcquirePermit()
	if other := <-second; !first && !other {
		panic("nobody got the permit")
	}
}
