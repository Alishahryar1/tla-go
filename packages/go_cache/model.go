// Package gocache models github.com/patrickmn/go-cache.
package gocache

import cache "github.com/patrickmn/go-cache"

// Model sets a key while it is read and deleted.
//
// want 53 states
//
//tla:model
func Model() {
	items := cache.New(cache.NoExpiration, 0)

	go items.Set("a", 1, cache.NoExpiration)

	items.Get("a")
	items.Delete("a")
}
