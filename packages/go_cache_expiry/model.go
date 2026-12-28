// Package gocacheexpiry models github.com/patrickmn/go-cache.
package gocacheexpiry

import (
	cache "github.com/patrickmn/go-cache"
	"time"
)

// Model counts in an item from two goroutines, and has another one that expires.
//
// want 808 states
//
//tla:model
func Model() {
	const count, lifetime = 2, time.Second

	items := cache.New(lifetime, 0)
	items.SetDefault("old", 1)
	items.Set("n", 0, cache.NoExpiration)

	done := make(chan error)
	go func() { done <- items.Increment("n", 1) }()

	err := items.Increment("n", 1)
	if err != nil {
		panic(err)
	}

	err = <-done
	if err != nil {
		panic(err)
	}

	n, found := items.Get("n")
	if !found || n != count {
		panic("a count is lost")
	}

	time.Sleep(lifetime + 1)

	_, found = items.Get("old")
	if found {
		panic("the item is still there")
	}
}
