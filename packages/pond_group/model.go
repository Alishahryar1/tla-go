// Package pondgroup models github.com/alitto/pond/v2.
package pondgroup

import (
	"errors"
	"github.com/alitto/pond/v2"
)

var errTask = errors.New("task")

// Model runs a group of tasks of which one fails.
//
// want 5240 states
//
//tla:model
func Model() {
	pool := pond.NewPool(1)

	err := pool.NewGroup().SubmitErr(func() error { return errTask }, func() error { return nil }).Wait()
	if !errors.Is(err, errTask) {
		panic("the error is lost")
	}
}
