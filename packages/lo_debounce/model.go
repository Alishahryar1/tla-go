// Package lo_debounce models github.com/samber/lo.
package lo_debounce

import (
	"time"

	"github.com/samber/lo"
)

// Model delays two calls at once and then cancels them.
//
// want 7067 states
//
//tla:model
func Model() {
	debounced, cancel := lo.NewDebounce(time.Second, func() {})

	go debounced()

	debounced()
	cancel()
}
