// Package conc models github.com/sourcegraph/conc.
package conc

import "github.com/sourcegraph/conc"

// Model waits for two goroutines.
//
// want 127 states
//
//tla:model
func Model() {
	var group conc.WaitGroup

	group.Go(func() {})
	group.Go(func() {})
	group.Wait()
}
