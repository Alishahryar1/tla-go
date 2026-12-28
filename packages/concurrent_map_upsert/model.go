// Package concurrentmapupsert models github.com/orcaman/concurrent-map/v2.
package concurrentmapupsert

import cmap "github.com/orcaman/concurrent-map/v2"

// Model counts in an item from two goroutines.
//
// want 118 states
//
//tla:model
func Model() {
	const count = 2

	cmap.SHARD_COUNT = count
	items := cmap.New[int]()
	done := make(chan struct{})

	add := func() {
		items.Upsert("n", 1, func(found bool, old, more int) int {
			if found {
				return old + more
			}

			return more
		})

		done <- struct{}{}
	}

	for range count {
		go add()
	}

	for range count {
		<-done
	}

	n, _ := items.Get("n")
	if n != count {
		panic("a count is lost")
	}
}
