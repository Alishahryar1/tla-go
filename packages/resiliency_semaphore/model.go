// Package resiliencysemaphore models github.com/eapache/go-resiliency/semaphore.
package resiliencysemaphore

import (
	"sync/atomic"

	"github.com/eapache/go-resiliency/semaphore"
)

// Model has two goroutines that want one ticket.
//
// want 1095 states
//
//tla:model
func Model() {
	var holders atomic.Int32

	tickets := semaphore.New(1, 1)
	use := func() {
		if tickets.Acquire() != nil {
			return
		}

		if holders.Add(1) > 1 {
			panic("two have the ticket")
		}

		holders.Add(-1)
		tickets.Release()
	}

	go use()

	use()
}
