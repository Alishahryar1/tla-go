// Package packages_test checks models of open-source packages, each in a directory of its
// own. The versions of the packages are fixed, and TLC visits every state exactly
// once, so the number of states changes only with what tla-go generates.
package packages_test

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"testing"
	"time"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// wish finds what the comment of a model says that its check gives.
var wish = regexp.MustCompile(`(?m)^// want (.*)$`)

func TestPackages(t *testing.T) {
	t.Parallel()

	root := os.DirFS(".")

	files, err := fs.Glob(root, "*/model.go")
	if err != nil || len(files) == 0 {
		t.Fatalf("no models: %v", err)
	}

	for _, file := range files {
		t.Run(path.Dir(file), func(t *testing.T) {
			t.Parallel()

			text, err := fs.ReadFile(root, file)
			if err != nil {
				t.Fatal(err)
			}

			want := wish.FindSubmatch(text)
			if want == nil {
				t.Fatalf("%s does not say what it wants", file)
			}

			start := time.Now()
			got := outcome(t, path.Dir(file))
			t.Logf("%s: %s in %s", path.Dir(file), got, time.Since(start).Round(time.Millisecond))

			if got != string(want[1]) {
				t.Errorf("got %s, want %s", got, want[1])
			}
		})
	}
}

// tlc returns the path to TLC, and how many threads it uses.
func tlc() (string, int) {
	const threads = 4 // like the machines of CI

	jar := os.Getenv("TLA2TOOLS_JAR")
	if jar == "" {
		jar = filepath.Join("..", ".tools", "tla2tools.jar")
	}

	return jar, threads
}

// outcome returns the result of checking the model in dir, in the form of a wish.
func outcome(t *testing.T, dir string) string {
	t.Helper()

	jar, threads := tlc()

	opts := check.Options{Jar: jar, Workers: threads, SpecDir: "", Results: "", EveryOrder: false}

	results, err := check.Check(t.Context(), dir, opts)

	if unsupported, ok := errors.AsType[*translate.UnsupportedError](err); ok {
		return "unsupported: " + unsupported.What
	}

	if err != nil {
		t.Fatal(err)
	}

	if len(results) != 1 {
		t.Fatalf("there are %d models, want 1", len(results))
	}

	if results[0].Violation != nil {
		t.Fatalf("got a violation: %+v", results[0].Violation)
	}

	return fmt.Sprintf("%d states", results[0].States)
}
