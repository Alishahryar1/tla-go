// Package ratelimit models go.uber.org/ratelimit.
package ratelimit

import "go.uber.org/ratelimit"

// Model takes twice at once.
//
// want 4326 states
//
//tla:model
func Model() {
	limiter := ratelimit.New(1)

	go limiter.Take()

	limiter.Take()
}
