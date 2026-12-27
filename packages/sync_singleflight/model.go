// Package syncsingleflight models golang.org/x/sync/singleflight.
package syncsingleflight

import "golang.org/x/sync/singleflight"

// Model asks twice for the same key at once.
//
// want 1406 states
//
//tla:model
func Model() {
	var group singleflight.Group

	get := func() {
		val, err, _ := group.Do("k", func() (any, error) { return 1, nil })
		if val != 1 || err != nil {
			panic("wrong value")
		}
	}

	go get()

	get()
}
