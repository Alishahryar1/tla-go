// Package golanglru models github.com/hashicorp/golang-lru/v2.
package golanglru

import lru "github.com/hashicorp/golang-lru/v2"

// Model adds two keys to a cache for one.
//
// want 248 states
//
//tla:model
func Model() {
	items, err := lru.New[string, int](1)
	if err != nil {
		panic(err)
	}

	go items.Add("a", 1)

	items.Add("b", 1)

	if items.Len() > 1 {
		panic("too many")
	}
}
