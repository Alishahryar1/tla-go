// Package shinterp models mvdan.cc/sh/v3/interp.
package shinterp

import "mvdan.cc/sh/v3/interp"

// Model makes two runners at the same time.
//
// want 598 states
//
//tla:model
func Model() {
	errs := make(chan error)

	for range 2 {
		go func() {
			_, err := interp.New()
			errs <- err
		}()
	}

	for range 2 {
		err := <-errs
		if err != nil {
			panic(err)
		}
	}
}
