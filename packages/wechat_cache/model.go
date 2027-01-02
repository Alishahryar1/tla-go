// Package wechatcache models github.com/silenceper/wechat/v2.
package wechatcache

import (
	"sync"
	"time"

	"github.com/silenceper/wechat/v2/cache"
)

// Model uses a cache whose entries expire from two goroutines.
//
// want 9906 states
//
//tla:model
func Model() {
	memory := cache.NewMemory()

	var both sync.WaitGroup

	for _, key := range []string{"a", "b"} {
		both.Go(func() {
			err := memory.Set(key, key, time.Hour)
			if err != nil {
				panic(err)
			}

			// It is nil if the hour is over already.
			if got := memory.Get(key); got != nil && got != key {
				panic("got another value")
			}
		})
	}

	both.Wait()
}
