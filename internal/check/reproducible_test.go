package check_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestReproducible checks that a package always becomes the same TLA+. The order in
// which Go ranges over a map differs each time, so a few translations show whether
// anything depends on it.
func TestReproducible(t *testing.T) {
	t.Parallel()

	const times = 3

	for group, archive := range archives(t, "same") {
		t.Run(group, func(t *testing.T) {
			shard.Select(t)
			t.Parallel()

			loaded := read(t, archive)
			prog := program{
				name:   group,
				text:   "package p\n\n" + loaded.imports + "var hits int\n" + loaded.text + models(loaded.names),
				others: loaded.others,
			}
			dir := prog.write(t)

			first := translated(t, dir)
			for range times - 1 {
				if translated(t, dir) != first {
					t.Fatal("the package became different TLA+")
				}
			}
		})
	}
}

// models returns a model for each of the functions with the given names.
func models(names []string) string {
	var text strings.Builder
	for i, name := range names {
		fmt.Fprintf(&text, "\n//tla:model\nfunc model%d() { %s() }\n", i, name)
	}

	return text.String()
}

// translated returns the TLA+ for all models of the package in dir.
func translated(t *testing.T, dir string) string {
	t.Helper()

	pkg, err := translate.Load(dir)
	if err != nil {
		t.Fatal(err)
	}

	var text strings.Builder

	for _, model := range pkg.Models {
		spec, err := pkg.Translate(model, false)
		if err != nil {
			t.Fatal(err)
		}

		text.WriteString(spec.TLA + spec.Config + spec.Begin)
	}

	return text.String()
}
