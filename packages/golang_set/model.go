// Package golangset models github.com/deckarep/golang-set/v3.
package golangset

import (
	mapset "github.com/deckarep/golang-set/v3"
)

// Model adds to a set from two goroutines.
//
// want 91 states
//
//tla:model
func Model() {
	const first, second = 1, 2

	set := mapset.NewSet[int]()
	done := make(chan struct{})

	go func() {
		set.Add(first)
		close(done)
	}()

	set.Add(second)
	<-done

	if set.Cardinality() != 2 || !set.Contains(first, second) {
		panic("an element is lost")
	}
}
