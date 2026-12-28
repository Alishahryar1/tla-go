// Package syncsingleflightshared models golang.org/x/sync/singleflight.
package syncsingleflightshared

import "golang.org/x/sync/singleflight"

// Model has two goroutines ask for the same key. They may share a value or not, but it is
// never made twice at once.
//
// want 555 states
//
//tla:model
func Model() {
	var group singleflight.Group

	made := 0
	done := make(chan int)

	get := func() {
		val, _, _ := group.Do("k", func() (any, error) {
			made++

			return made, nil
		})

		num, _ := val.(int)
		done <- num
	}

	go get()
	go get()

	first, second := <-done, <-done
	if first+second != 2 && first+second != 3 {
		panic("wrong values")
	}

	if max(first, second) != made {
		panic("a value is lost")
	}
}
