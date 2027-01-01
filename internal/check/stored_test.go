package check_test

import (
	"bytes"
	"compress/gzip"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/tlc"
)

const (
	counts = `---- MODULE Model ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Stops == x < 5 /\ Assert(x < 3, "too large") /\ x' = x + 1
Overflows == x' = x * 1000000000 + 1
Small == x < 3
Negative == x < 0
====
`
	countsConfig = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"
)

// TestStoredResults checks that a stored result is the same as one without a store.
func TestStoredResults(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	for name, config := range map[string]string{
		"passes":                 countsConfig,
		"deadlock":               "INIT Init\nNEXT Next\n",
		"invariant":              countsConfig + "INVARIANT Small\n",
		"invariant at the start": countsConfig + "INVARIANT Negative\n",
		"assertion":              "INIT Init\nNEXT Stops\n",
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()

			opts := tlc.Options{Jar: tlcJar(t), Workers: 1, Results: ""}
			want, wantErr := tlc.Run(t.Context(), writeModule(t, counts, config), "Model", opts)

			opts.Results = t.TempDir()

			for range 2 {
				got, err := tlc.Run(t.Context(), writeModule(t, counts, config), "Model", opts)
				if !reflect.DeepEqual(got, want) || !sameAnswer(err, wantErr) {
					t.Errorf("got %+v and %v, want %+v and %v", got, err, want, wantErr)
				}
			}

			if files := stored(t, opts.Results); len(files) != 1 {
				t.Errorf("stored %q, want one file", files)
			}
		})
	}
}

// sameAnswer reports whether both are nil or errors of TLC with the same exit code.
func sameAnswer(one, other error) bool {
	first, isFirst := errors.AsType[*tlc.Error](one)
	second, isSecond := errors.AsType[*tlc.Error](other)

	if !isFirst || !isSecond {
		return one == nil && other == nil
	}

	return first.ExitCode == second.ExitCode
}

// TestStoredForTheSameInput checks that TLC does not run again for the same input, but does if
// anything about that is different. The stored result says something that TLC would not.
func TestStoredForTheSameInput(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const states, planted = 6, 77

	opts := tlc.Options{Jar: tlcJar(t), Workers: 1, Results: t.TempDir()}

	if got := statesIn(t, writeModule(t, counts, countsConfig), opts); got != states {
		t.Fatalf("got %d states, want %d", got, states)
	}

	plant(t, stored(t, opts.Results)[0], planted)

	many := opts
	many.Workers = 2

	extended := writeModule(t, counts, countsConfig)
	writeIn(t, extended, "Other.tla", "---- MODULE Other ----\n====\n")

	for name, test := range map[string]struct {
		dir  string
		opts tlc.Options
		want int
	}{
		"nothing":      {writeModule(t, counts, countsConfig), opts, planted},
		"more threads": {writeModule(t, counts, countsConfig), many, planted}, // one of them starts
		"module":       {writeModule(t, counts+"\n", countsConfig), opts, states},
		"config":       {writeModule(t, counts, countsConfig+"\n"), opts, states},
		"other module": {extended, opts, states},
	} {
		if got := statesIn(t, test.dir, test.opts); got != test.want {
			t.Errorf("with a difference in %s, got %d states, want %d", name, got, test.want)
		}
	}
}

func statesIn(t *testing.T, dir string, opts tlc.Options) int {
	t.Helper()

	result, err := tlc.Run(t.Context(), dir, "Model", opts)
	if err != nil {
		t.Fatal(err)
	}

	return result.States
}

// plant replaces a stored result by one with that many states.
func plant(t *testing.T, file string, states int) {
	t.Helper()

	var zipped bytes.Buffer

	out := gzip.NewWriter(&zipped)
	_, err := fmt.Fprintf(out, `{"code": 0, "output": "%d distinct states found"}`, states)

	err = errors.Join(err, out.Close())
	if err != nil {
		t.Fatal(err)
	}

	writeIn(t, filepath.Dir(file), filepath.Base(file), zipped.String())
}

// TestNotStored checks that a failure is not stored if it can come from the computer, such as one
// that has too little memory. TLC says it in the same way as that a number is too large.
func TestNotStored(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	opts := tlc.Options{Jar: tlcJar(t), Workers: 1, Results: t.TempDir()}

	_, err := tlc.Run(t.Context(), writeModule(t, counts, "INIT Init\nNEXT Overflows\n"), "Model", opts)
	if _, failed := errors.AsType[*tlc.Error](err); !failed {
		t.Fatalf("got %v, want an error of TLC", err)
	}

	if files := stored(t, opts.Results); len(files) > 0 {
		t.Errorf("stored %q", files)
	}
}

// TestDamagedResult checks that TLC runs again if a stored result cannot be read.
func TestDamagedResult(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	opts := tlc.Options{Jar: tlcJar(t), Workers: 1, Results: t.TempDir()}
	dir := writeModule(t, counts, countsConfig)
	want := statesIn(t, dir, opts)

	files := stored(t, opts.Results)
	if len(files) != 1 {
		t.Fatalf("stored %q, want one file", files)
	}

	whole, err := os.ReadFile(filepath.Clean(files[0]))
	if err != nil {
		t.Fatal(err)
	}

	writeIn(t, opts.Results, filepath.Base(files[0]), string(whole[:len(whole)/2]))

	if got := statesIn(t, dir, opts); got != want {
		t.Errorf("got %d states, want %d", got, want)
	}
}

func stored(t *testing.T, dir string) []string {
	t.Helper()

	files, err := filepath.Glob(filepath.Join(dir, "*"))
	if err != nil {
		t.Fatal(err)
	}

	return files
}

// writeIn writes a file to dir.
func writeIn(t *testing.T, dir, name, text string) {
	t.Helper()

	root, err := os.OpenRoot(dir)
	if err != nil {
		t.Fatal(err)
	}

	const ownFile = 0o600

	err = errors.Join(root.WriteFile(name, []byte(text), ownFile), root.Close())
	if err != nil {
		t.Fatal(err)
	}
}
