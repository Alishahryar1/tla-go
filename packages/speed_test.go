package packages_test

import (
	"errors"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"testing"
)

// foundStates finds the number of states in what tla-go writes.
var foundStates = regexp.MustCompile(`(\d+) states`)

// BenchmarkCheck measures how long checks take with the tla-go in PATH, which speed.sh sets
// to compare two versions. That is all that a user waits for.
func BenchmarkCheck(b *testing.B) {
	_, err := exec.LookPath("tla-go")
	if err != nil {
		b.Skip(err)
	}

	jar, _ := tlc()

	jar, err = filepath.Abs(jar)
	if err != nil {
		b.Fatal(err)
	}

	b.Setenv("TLA2TOOLS_JAR", jar)

	for _, dir := range []string{
		"run",         // almost only what each check needs
		"time_rate",   // times
		"puddle",      // many goroutines and little code
		"yamux_close", // much code
		"conc_stream", // many states
		"sh_interp",   // a very large program, up to something unsupported
	} {
		b.Run(dir, func(b *testing.B) {
			for b.Loop() {
				measure(b, dir)
			}
		})
	}
}

// measure checks the model in dir.
func measure(b *testing.B, dir string) {
	b.Helper()

	// One thread, so that TLC does the same work each time.
	check := exec.CommandContext(b.Context(), "tla-go", "check", "-workers", "1")
	check.Dir = dir

	out, err := check.CombinedOutput()

	const failed = 2 // also the exit code for unsupported code

	exit, exited := errors.AsType[*exec.ExitError](err)
	if err != nil && (!exited || exit.ExitCode() != failed || !regexp.MustCompile("not supported").Match(out)) {
		b.Fatalf("checking %s: %v\n%s", dir, err, out)
	}

	if match := foundStates.FindSubmatch(out); match != nil {
		states, err := strconv.Atoi(string(match[1]))
		if err != nil {
			b.Fatal(err)
		}

		b.ReportMetric(float64(states), "states")
	}
}
