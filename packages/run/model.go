// Package run models github.com/oklog/run.
package run

import (
	"context"

	"github.com/oklog/run"
)

// Model runs a group until its context is canceled.
//
// want 221 states
//
//tla:model
func Model() {
	var group run.Group

	ctx, cancel := context.WithCancel(context.Background())
	group.Add(run.ContextHandler(ctx))

	go cancel()

	if group.Run() == nil {
		panic("there is no error")
	}
}
