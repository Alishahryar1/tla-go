// Package failsafe_async models github.com/failsafe-go/failsafe-go.
package failsafe_async

import (
	"github.com/failsafe-go/failsafe-go"
)

// Model cancels a function that runs in the background.
//
// want 3621 states
//
//tla:model
func Model() {
	result := failsafe.With[int]().GetAsync(func() (int, error) { return 1, nil })

	go result.Cancel()

	<-result.Done()

	if !result.IsDone() {
		panic("not done")
	}
}
