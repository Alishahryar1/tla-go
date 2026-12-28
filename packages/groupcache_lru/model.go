// Package groupcachelru models github.com/golang/groupcache/lru.
package groupcachelru

import (
	"sync"

	"github.com/golang/groupcache/lru"
)

// Model shares a cache under a lock.
//
// want 173 states
//
//tla:model
func Model() {
	var lock sync.Mutex

	items := lru.New(1)

	go func() {
		lock.Lock()
		defer lock.Unlock()

		items.Add("a", 1)
	}()

	lock.Lock()
	defer lock.Unlock()

	items.Add("b", 1)

	if items.Len() != 1 {
		panic("wrong size")
	}
}
