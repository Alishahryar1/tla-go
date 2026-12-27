// Package groupcachesingleflight models github.com/golang/groupcache/singleflight.
package groupcachesingleflight

import "github.com/golang/groupcache/singleflight"

// Model asks twice for the same key at once.
//
// want 339 states
//
//tla:model
func Model() {
	var group singleflight.Group

	get := func() {
		val, err := group.Do("k", func() (any, error) { return 1, nil })
		if val != 1 || err != nil {
			panic("wrong value")
		}
	}

	go get()

	get()
}
