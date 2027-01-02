// Package quictokens models github.com/quic-go/quic-go.
package quictokens

import (
	"sync"

	"github.com/quic-go/quic-go"
)

// Model takes one stored token from two goroutines. Only one of them gets it.
//
// want 226 states
//
//tla:model
func Model() {
	const perServer = 2

	store := quic.NewLRUTokenStore(1, perServer)
	store.Put("a", new(quic.ClientToken))

	var (
		got  [2]*quic.ClientToken
		both sync.WaitGroup
	)

	for i := range got {
		both.Go(func() { got[i] = store.Pop("a") })
	}

	both.Wait()

	if (got[0] == nil) == (got[1] == nil) {
		panic("not taken once")
	}
}
