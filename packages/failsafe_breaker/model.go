// Package failsafe_breaker models github.com/failsafe-go/failsafe-go/circuitbreaker.
package failsafe_breaker

import (
	"github.com/failsafe-go/failsafe-go/circuitbreaker"
)

// Model has two goroutines ask a breaker that is half open, which lets one of them try.
//
// want 235 states
//
//tla:model
func Model() {
	breaker := circuitbreaker.NewBuilder[any]().WithFailureThreshold(1).WithSuccessThreshold(1).Build()
	breaker.HalfOpen()

	second := make(chan bool, 1)

	go func() { second <- breaker.TryAcquirePermit() }()

	if breaker.TryAcquirePermit() == <-second {
		panic("not exactly one may try")
	}

	breaker.RecordSuccess()

	if !breaker.IsClosed() {
		panic("still not closed")
	}
}
