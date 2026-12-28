// Package concpanic models github.com/sourcegraph/conc.
package concpanic

import "github.com/sourcegraph/conc"

// Model has a task that panics, which Wait must tell its caller, after both tasks are done.
//
// want 47 states
//
//tla:model
func Model() {
	var group conc.WaitGroup

	ran := false

	group.Go(func() { panic("task") })
	group.Go(func() { ran = true })

	recovered := group.WaitAndRecover()
	if recovered == nil || recovered.Value != "task" {
		panic("the panic is lost")
	}

	if !ran {
		panic("a task did not run")
	}
}
