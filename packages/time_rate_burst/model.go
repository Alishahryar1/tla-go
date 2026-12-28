// Package timerateburst models golang.org/x/time/rate.
package timerateburst

import (
	"golang.org/x/time/rate"
	"time"
)

// Model has two goroutines that want what only one of them can have.
//
// want 471 states
//
//tla:model
func Model() {
	limiter := rate.NewLimiter(rate.Every(time.Hour), 1)
	start := time.Now()

	other := make(chan bool)
	go func() { other <- limiter.AllowN(start, 1) }()

	if limiter.AllowN(start, 1) == <-other {
		panic("not exactly one is allowed")
	}
}
