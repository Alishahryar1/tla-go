// Package concurrent_map models github.com/orcaman/concurrent-map/v2.
package concurrent_map

import cmap "github.com/orcaman/concurrent-map/v2"

// Model clears a map while it gets another item.
//
// want 1310 states
//
//tla:model
func Model() {
	cmap.SHARD_COUNT = 1

	items := cmap.New[int]()
	items.Set("one", 1)

	go items.Set("two", 1)

	items.Clear()

	if items.Has("one") {
		panic("the item is still there")
	}
}
