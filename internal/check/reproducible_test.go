package check_test

import (
	"errors"
	"fmt"
	"maps"
	"math"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/tlc"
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

// TestVariablesInOrder checks that variables come in the order of the source, those of
// the package itself first. Its large file takes the longest to load, and files that
// are loaded at the same time can get their positions in any order.
func TestVariablesInOrder(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const large = 1 << 24

	prog := program{
		name: "",
		text: "package p\n\n/*" + strings.Repeat(" ", large) + "*/\n\nimport \"p/a\"\n\nvar first, second int\n\n" +
			"//tla:model\nfunc model() { a.Fourth++; a.Third++; second++; first++ }\n",
		others: map[string]string{
			"a/a.go": "package a\n\nvar Third int\n",
			"a/b.go": "package a\n\nvar Fourth int\n",
		},
	}

	addresses := regexp.MustCompile(`(?m)^g\d+_(\w+) == \d+$`)
	defined := addresses.FindAllStringSubmatch(translated(t, prog.write(t)), -1)

	names := make([]string, len(defined))
	for i, match := range defined {
		names[i] = match[1]
	}

	want := []string{"first", "second", "Third", "Fourth"}
	if !slices.Equal(names, want) {
		t.Errorf("the variables are %q, want %q", names, want)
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

	pkg, err := translate.Load(t.Context(), dir)
	if err != nil {
		t.Fatal(err)
	}

	var text strings.Builder

	for _, model := range pkg.Models {
		opts := translate.Options{
			Wide: false, Steps: math.MaxInt, Around: nil, Others: nil, Ran: nil, Known: nil,
			Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
		}

		spec, err := pkg.Translate(t.Context(), model, opts)
		if err != nil {
			t.Fatal(err)
		}

		text.WriteString(spec.TLA + spec.Config + spec.Begin)
	}

	return text.String()
}

// TestSameFingerprints checks that TLC always calculates the fingerprints of states in the
// same way. It takes states with the same one for the same state. That is very unlikely, but
// it must not depend on the run.
func TestSameFingerprints(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const times = 3

	function := regexp.MustCompile(`with fp \d+`)
	found := map[string]bool{}

	for range times {
		_, err := tlc.Run(t.Context(), t.TempDir(), "Missing", tlc.Options{Jar: tlcJar(t), Workers: 1, Results: ""})

		failed, ok := errors.AsType[*tlc.Error](err)
		if !ok {
			t.Fatalf("got %v, want TLC to say that there is no module", err)
		}

		found[function.FindString(failed.Output)] = true
	}

	if len(found) != 1 || found[""] {
		t.Errorf("TLC ran %v, want the same function each time", slices.Sorted(maps.Keys(found)))
	}
}
