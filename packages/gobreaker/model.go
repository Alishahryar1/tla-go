// Package gobreaker models github.com/sony/gobreaker/v2.
package gobreaker

import "github.com/sony/gobreaker/v2"

// Model runs two requests at once.
//
// want 360062 states
//
//tla:model
func Model() {
	var settings gobreaker.Settings

	breaker := gobreaker.NewCircuitBreaker[int](settings)
	request := func() {
		num, err := breaker.Execute(func() (int, error) { return 1, nil })
		if num != 1 || err != nil {
			panic("the request failed")
		}
	}

	go request()

	request()
}
