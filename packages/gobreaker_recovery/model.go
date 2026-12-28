// Package gobreakerrecovery models github.com/sony/gobreaker/v2.
package gobreakerrecovery

import (
	"errors"
	"github.com/sony/gobreaker/v2"
	"time"
)

var errDown = errors.New("down")

// Model has a breaker that opens after a failure, and closes when a request gets through
// after a while.
//
// want 237869 states
//
//tla:model
func Model() {
	const timeout = time.Second

	var settings gobreaker.Settings

	settings.Timeout = timeout
	settings.ReadyToTrip = func(counts gobreaker.Counts) bool { return counts.ConsecutiveFailures > 0 }

	breaker := gobreaker.NewCircuitBreaker[int](settings)
	fail := func() (int, error) { return 0, errDown }
	pass := func() (int, error) { return 1, nil }

	_, err := breaker.Execute(fail)
	if !errors.Is(err, errDown) {
		panic("another error")
	}

	if breaker.Counts().ConsecutiveFailures != 0 {
		panic("the breaker did not open")
	}

	time.Sleep(timeout + 1)

	go breaker.Counts()

	num, err := breaker.Execute(pass)
	if num != 1 || err != nil {
		panic("the request did not get through")
	}

	if breaker.State() != gobreaker.StateClosed {
		panic("the breaker is not closed")
	}
}
