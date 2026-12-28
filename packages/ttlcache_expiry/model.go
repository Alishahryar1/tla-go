// Package ttlcacheexpiry models github.com/jellydator/ttlcache/v3.
package ttlcacheexpiry

import (
	"github.com/jellydator/ttlcache/v3"
	"time"
)

// Model sets an item again while the old one, which has expired, is deleted.
//
// want 191298 states
//
//tla:model
func Model() {
	const (
		lifetime = time.Second
		newer    = 2
	)

	cache := ttlcache.New(ttlcache.WithTTL[string, int](lifetime), ttlcache.WithDisableTouchOnHit[string, int]())
	cache.Set("key", 1, ttlcache.DefaultTTL)
	time.Sleep(lifetime + 1)

	if cache.Get("key") != nil {
		panic("the item is still there")
	}

	done := make(chan struct{})

	go func() { cache.DeleteExpired(); close(done) }()

	cache.Set("key", newer, ttlcache.NoTTL)
	<-done

	item := cache.Get("key")
	if item == nil || item.Value() != newer {
		panic("the new item is lost")
	}
}
