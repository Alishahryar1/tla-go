// Package failsafe_bulkhead models github.com/failsafe-go/failsafe-go/bulkhead.
package failsafe_bulkhead

import (
	"context"

	"github.com/failsafe-go/failsafe-go/bulkhead"
)

// Model has two goroutines share a bulkhead that lets in one at a time.
//
// want 194 states
//
//tla:model
func Model() {
	limit := bulkhead.New[any](1)
	free := true
	done := make(chan struct{})

	work := func() {
		err := limit.AcquirePermit(context.Background())
		if err != nil {
			panic(err)
		}

		if !free {
			panic("two at a time")
		}

		free = false
		free = true

		limit.ReleasePermit()
	}

	go func() {
		work()
		close(done)
	}()

	work()
	<-done
}
