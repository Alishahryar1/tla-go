package check

import (
	"os"
	"path/filepath"
	"testing"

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
	if _, err := os.Stat(jar); err != nil {
		t.Fatalf("TLC not found; set TLA2TOOLS_JAR or put tla2tools.jar in .tools: %v", err)
	}
	return jar
}

// checkOne checks a package that has exactly one model.
func checkOne(t *testing.T, dir string) Result {
	t.Helper()
	results, err := Check(t.Context(), dir, Options{Jar: tlcJar(t)})
	if err != nil {
		t.Fatalf("Check(%s): %v", dir, err)
	}
	if len(results) != 1 {
		t.Fatalf("Check(%s) returned %d results, want 1", dir, len(results))
	}
	return results[0]
}

func TestWithdrawBroken(t *testing.T) {
	shard.Parallel(t)
	r := checkOne(t, "testdata/withdraw_broken")
	v := r.Violation
	if v == nil {
		t.Fatalf("no violation found in %d states, want nonNegative broken", r.States)
	}
	if v.Kind != Invariant || v.Rule != "nonNegative" {
		t.Fatalf("violation = %s %q, want invariant nonNegative", v.Kind, v.Rule)
	}

	// The bug needs both goroutines to read the balance before either writes it.
	const checkLine, takeLine = 14, 20
	checked := map[int]bool{}
	for _, s := range v.Steps {
		if s.Pos.Line == takeLine {
			break
		}
		if s.Pos.Line == checkLine {
			checked[s.Goroutine] = true
		}
	}
	if len(checked) != 2 {
		t.Errorf("goroutines that checked the balance before the first withdrawal = %v, want 2 of them", checked)
	}
	last := v.Steps[len(v.Steps)-1]
	if last.Pos.Line != takeLine || last.Vars["balance"] != "-100" {
		t.Errorf("last step = line %d with balance %s, want line %d with -100", last.Pos.Line, last.Vars["balance"], takeLine)
	}
}

func TestWithdrawFixed(t *testing.T) {
	shard.Parallel(t)
	r := checkOne(t, "testdata/withdraw_fixed")
	if r.Violation != nil {
		t.Fatalf("unexpected violation: %+v", r.Violation)
	}
	if r.States < 10 {
		t.Errorf("explored only %d states; the model is probably not running", r.States)
	}
}
