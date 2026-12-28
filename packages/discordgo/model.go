// Package discordgo models github.com/bwmarrin/discordgo.
package discordgo

import (
	"github.com/bwmarrin/discordgo"
)

// Model has two requests that share a rate limit. Only one can go at a time.
//
// want 18674 states
//
//tla:model
func Model() {
	const count = 2

	limiter := discordgo.NewRatelimiter()
	requests := 0
	done := make(chan error)
	request := func() {
		bucket := limiter.LockBucket("channels")
		requests++

		done <- bucket.Release(nil)
	}

	for range count {
		go request()
	}

	for range count {
		err := <-done
		if err != nil {
			panic(err)
		}
	}

	if requests != count {
		panic("a request is lost")
	}
}
