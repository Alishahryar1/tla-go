// Package runerror models github.com/oklog/run.
package runerror

import (
	"errors"
	"github.com/oklog/run"
)

var errFirst = errors.New("first")

// Model runs two actors. When one fails, the other must be interrupted before Run returns.
//
// want 35 states
//
//tla:model
func Model() {
	var group run.Group

	stop, stopped := make(chan struct{}), false

	group.Add(func() error {
		<-stop

		stopped = true

		return nil
	}, func(error) { close(stop) })
	group.Add(func() error { return errFirst }, func(error) {})

	err := group.Run()
	if !errors.Is(err, errFirst) {
		panic("another error")
	}

	if !stopped {
		panic("an actor still runs")
	}
}
