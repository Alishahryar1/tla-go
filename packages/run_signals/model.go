// Package runsignals models SignalHandler of github.com/oklog/run.
package runsignals

import (
	"context"
	"errors"
	"syscall"

	"github.com/oklog/run"
)

// Model runs a worker until a signal arrives.
//
// want 1278 states
//
//tla:model
func Model() {
	var group run.Group

	group.Add(run.SignalHandler(context.Background(), syscall.SIGINT, syscall.SIGTERM))

	quit, finished := make(chan struct{}), false

	group.Add(func() error {
		<-quit

		finished = true

		return nil
	}, func(error) { close(quit) })

	err := group.Run()

	if !finished {
		panic("the worker still runs")
	}

	if !errors.Is(err, run.ErrSignal) {
		panic(err)
	}
}
