// Package backoff models github.com/cenkalti/backoff/v5.
package backoff

import "github.com/cenkalti/backoff/v5"

// Model stops a ticker twice at once.
//
// want 1584 states
//
//tla:model
func Model() {
	ticker := backoff.NewTicker(backoff.NewConstantBackOff(1))
	<-ticker.C

	go ticker.Stop()

	ticker.Stop()
}
