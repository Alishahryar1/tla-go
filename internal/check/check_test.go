package check_test

import (
	"io/fs"
	"os"
	"path/filepath"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
)

// tlcJar fails rather than skips when TLC is missing: a skipped run would look
// like a pass while checking nothing.
func tlcJar(t *testing.T) string {
	t.Helper()

	jar := os.Getenv("TLA2TOOLS_JAR")
	if jar == "" {
		jar = filepath.Join("..", "..", ".tools", "tla2tools.jar")
	}

	jar, err := filepath.Abs(jar)
	if err != nil {
		t.Fatal(err)
	}

	_, err = fs.Stat(os.DirFS(filepath.Dir(jar)), filepath.Base(jar))
	if err != nil {
		t.Fatalf("TLC not found; set TLA2TOOLS_JAR or put tla2tools.jar in .tools: %v", err)
	}

	return jar
}

// options returns those for most tests. They can use results that are stored in $TLC_RESULTS. That
// skips only TLC, and only if it gets the same as before.
func options(t *testing.T) check.Options {
	t.Helper()

	return check.Options{
		Jar: tlcJar(t), Workers: 1, SpecDir: "", Results: os.Getenv("TLC_RESULTS"), EveryOrder: false,
	}
}

// checkOne checks a package that has exactly one model.
func checkOne(t *testing.T, dir string) check.Result {
	t.Helper()

	results, err := check.Check(t.Context(), dir, options(t))
	if err != nil {
		t.Fatalf("Check(%s): %v", dir, err)
	}

	if len(results) != 1 {
		t.Fatalf("Check(%s) returned %d results, want 1", dir, len(results))
	}

	return results[0]
}

func TestWithdrawBroken(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	result := checkOne(t, "testdata/withdraw_broken")

	violation := result.Violation
	if violation == nil {
		t.Fatalf("no violation found in %d states, want nonNegative broken", result.States)
	}

	if violation.Kind != check.Invariant || violation.Rule != "nonNegative" {
		t.Fatalf("violation = %s %q, want invariant nonNegative", violation.Kind, violation.Rule)
	}

	// The bug needs both goroutines to read the balance before either writes it.
	const checkLine, takeLine = 14, 20

	checked := map[int]bool{}

	for _, step := range violation.Steps {
		if step.Pos.Line == takeLine {
			break
		}

		if step.Pos.Line == checkLine {
			checked[step.Goroutine] = true
		}
	}

	if len(checked) != 2 {
		t.Errorf("goroutines that checked the balance before the first withdrawal = %v, want 2 of them", checked)
	}

	last := violation.Steps[len(violation.Steps)-1]
	if last.Pos.Line != takeLine || last.Vars["balance"] != "-100" {
		t.Errorf("last step = line %d with balance %s, want line %d with -100", last.Pos.Line, last.Vars["balance"], takeLine)
	}
}

func TestWithdrawFixed(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	result := checkOne(t, "testdata/withdraw_fixed")
	if result.Violation != nil {
		t.Fatalf("unexpected violation: %+v", result.Violation)
	}

	if result.States < 10 {
		t.Errorf("explored only %d states; the model is probably not running", result.States)
	}
}
