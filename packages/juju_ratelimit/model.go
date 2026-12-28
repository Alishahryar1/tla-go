// Package juju_ratelimit models github.com/juju/ratelimit.
package juju_ratelimit

import (
	"time"

	"github.com/juju/ratelimit"
)

// Model takes the only token twice at once.
//
// want 2348 states
//
//tla:model
func Model() {
	bucket := ratelimit.NewBucket(time.Hour, 1)
	taken := make(chan int64)

	go func() { taken <- bucket.TakeAvailable(1) }()

	num := bucket.TakeAvailable(1)

	if num+<-taken == 0 {
		panic("nobody got the token")
	}
}
