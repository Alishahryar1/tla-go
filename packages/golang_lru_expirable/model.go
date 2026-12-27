// Package golanglruexpirable models github.com/hashicorp/golang-lru/v2/expirable.
package golanglruexpirable

import "github.com/hashicorp/golang-lru/v2/expirable"

// Model adds two keys to a cache for one.
//
// want 13765 states
//
//tla:model
func Model() {
	items := expirable.NewLRU[string, int](1, nil, 0)

	go items.Add("a", 1)

	items.Add("b", 1)

	if items.Len() > 1 {
		panic("too many")
	}
}
