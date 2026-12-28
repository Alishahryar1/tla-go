// Package ttlcache models github.com/jellydator/ttlcache/v3.
package ttlcache

import "github.com/jellydator/ttlcache/v3"

// Model makes the same item twice at once.
//
// want 228 states
//
//tla:model
func Model() {
	cache := ttlcache.New[string, int]()
	made := 0
	done := make(chan struct{})
	get := func() {
		cache.GetOrSetFunc("key", func() int {
			made++

			return made
		})
	}

	go func() {
		get()
		close(done)
	}()

	get()
	<-done

	if made != 1 {
		panic("the item was made twice")
	}
}
