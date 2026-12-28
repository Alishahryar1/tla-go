package main

import (
	"errors"
	"fmt"
	"go/token"
	"path/filepath"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

func TestAnnotations(t *testing.T) {
	t.Parallel()

	root := t.TempDir()
	step := func(goroutine int, file string, line int, action string) check.Step {
		pos := token.Position{Filename: filepath.Join(root, "a,b", file), Offset: 0, Line: line, Column: 1}

		return check.Step{Goroutine: goroutine, Func: "f", Pos: pos, Action: action, Vars: nil}
	}
	first, second := step(2, "x.go", 5, "write x"), step(1, "x.go", 9, "read x")
	outside := step(1, "x.go", 7, "lock mu")
	outside.Pos.Filename = filepath.Join(t.TempDir(), "y.go")

	violation := func(kind check.Kind, rule string, steps, pending, race []check.Step) check.Violation {
		return check.Violation{Kind: kind, Rule: rule, Steps: steps, Pending: pending, Race: race}
	}

	tests := []struct {
		name string
		what check.Violation
		want string
	}{
		{
			"race", violation(check.DataRace, "", nil, nil, []check.Step{first, second}),
			"::error file=a%2Cb/x.go,line=9,title=tla-go::model: data race%0A" +
				"goroutine 2 at x.go:5: write x%0Agoroutine 1 at x.go:9: read x\n",
		},
		{
			"invariant", violation(check.Invariant, "50%", []check.Step{second, first}, []check.Step{second}, nil),
			"::error file=a%2Cb/x.go,line=5,title=tla-go::model: invariant 50%25 is broken%0A" +
				"goroutine 2 at x.go:5: write x\n",
		},
		{
			"deadlock", violation(check.Deadlock, "", nil, []check.Step{second, outside}, nil),
			"::error file=a%2Cb/x.go,line=9,title=tla-go::model: deadlock%0A" +
				"goroutine 1 at x.go:9: read x%0Agoroutine 1 at y.go:7: lock mu\n",
		},
		{
			"outside", violation(check.Panic, "", nil, []check.Step{outside}, nil),
			"::error title=tla-go::model: panic%0Agoroutine 1 at y.go:7: lock mu\n",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()

			got := annotateViolation(root, check.Result{Model: "model", States: 1, Violation: &test.what})
			if got != test.want {
				t.Errorf("got  %q\nwant %q", got, test.want)
			}
		})
	}
}

func TestAnnotatesErrors(t *testing.T) {
	t.Parallel()

	root := t.TempDir()
	pos := token.Position{Filename: filepath.Join(root, "x.go"), Offset: 0, Line: 3, Column: 1}
	unsupported := fmt.Errorf("checking a: %w", &translate.UnsupportedError{Pos: pos, What: "this"})
	directive := &translate.DirectiveError{Pos: pos, What: "that"}

	got := annotateError(root, errors.Join(unsupported, errors.Join(directive, errUsage)))

	want := "::error file=x.go,line=3,title=tla-go::" + escape(unsupported.Error()) + "\n" +
		"::error file=x.go,line=3,title=tla-go::" + escape(directive.Error()) + "\n" +
		"::error title=tla-go::wrong arguments\n"
	if got != want {
		t.Errorf("got  %q\nwant %q", got, want)
	}
}
