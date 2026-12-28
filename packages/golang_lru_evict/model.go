// Package golanglruevict models github.com/hashicorp/golang-lru/v2.
package golanglruevict

import lru "github.com/hashicorp/golang-lru/v2"

// Model adds two keys to a cache for one, which must tell that it drops one of them.
//
// want 304 states
//
//tla:model
func Model() {
	const count = 2

	evicted := make(chan string, count)

	items, err := lru.NewWithEvict(1, func(key string, _ int) { evicted <- key })
	if err != nil {
		panic(err)
	}

	done := make(chan struct{})

	go func() { items.Add("a", 1); close(done) }()

	items.Add("b", 1)
	<-done

	if len(evicted) != 1 {
		panic("not one is dropped")
	}

	if items.Contains(<-evicted) {
		panic("what was dropped is still there")
	}
}
