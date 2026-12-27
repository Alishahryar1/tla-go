// Package shinterp models mvdan.cc/sh/v3/interp.
package shinterp

import (
	"context"
	"strings"

	"mvdan.cc/sh/v3/interp"
	"mvdan.cc/sh/v3/syntax"
)

// Model waits for two commands in the background.
//
// want unsupported: calling strings.NewReader, which has no model
//
//tla:model
func Model() {
	script, err := syntax.NewParser().Parse(strings.NewReader("true & true & wait"), "")
	if err != nil {
		panic(err)
	}

	runner, err := interp.New()
	if err != nil {
		panic(err)
	}

	err = runner.Run(context.Background(), script)
	if err != nil {
		panic(err)
	}
}
