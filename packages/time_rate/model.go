// Package timerate models golang.org/x/time/rate.
package timerate

import "golang.org/x/time/rate"

// Model asks twice at once.
//
// want unsupported: values of type golang.org/x/time/rate.Limit
//
//tla:model
func Model() {
	limiter := rate.NewLimiter(1, 1)

	go limiter.Allow()

	limiter.Allow()
}
