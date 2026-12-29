package check_test

import (
	"fmt"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/txtar"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
)

// checkReport checks a program in testdata/reports.txtar.
func checkReport(t *testing.T, name string) check.Result {
	t.Helper()

	archive, err := txtar.ParseFile(filepath.Join("testdata", "reports.txtar"))
	if err != nil {
		t.Fatal(err)
	}

	for _, prog := range programs(archive) {
		if prog.name == name {
			return checkOne(t, prog.write(t))
		}
	}

	t.Fatalf("no program %q", name)

	return check.Result{Model: "", States: 0, Violation: nil}
}

// violationIn returns the violation of a program in testdata/reports.txtar.
func violationIn(t *testing.T, name string) *check.Violation {
	t.Helper()

	violation := checkReport(t, name).Violation
	if violation == nil {
		t.Fatal("no violation")
	}

	return violation
}

// A model that does not use points in time has no clock among its states.
func TestClockOnlyIfUsed(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const most = 200

	without, with := checkReport(t, "without the clock").States, checkReport(t, "with the clock").States
	if without > most || with <= without {
		t.Errorf("%d states without the clock and %d with it", without, with)
	}
}

// What a goroutine does with strings of its own is not worth a state for each byte.
func TestLongStringsAddNoStates(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	short, long := checkReport(t, "short strings").States, checkReport(t, "long strings").States
	if short != long {
		t.Errorf("%d states with short strings and %d with long ones", short, long)
	}
}

// Nobody can see what a program prints, so the text is no part of the states.
func TestPrintingAddsNoStates(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	without, with := checkReport(t, "without printing").States, checkReport(t, "with printing").States
	if without != with {
		t.Errorf("%d states without printing and %d with it", without, with)
	}
}

// Variables that have no room in the memory of their goroutine work like all others.
func TestLargeMemory(t *testing.T) {
	t.Parallel()

	names := []string{"large variables", "large variables of goroutines", "variables of many goroutines"}
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			shard.Select(t)
			t.Parallel()

			if violation := checkReport(t, name).Violation; violation != nil {
				t.Errorf("found %v", violation)
			}
		})
	}
}

// A report takes no longer than the check, however much memory the program has.
func TestReportsWithLargeMemory(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	violation := checkReport(t, "panic with large variables").Violation
	if violation == nil || !strings.Contains(fmt.Sprint(violation), "copied") {
		t.Errorf("found %v, want the panic", violation)
	}
}

// A step that changes memory often needs no deeper stack for it.
func TestLongStep(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	prog := program{name: "table", others: nil, text: "package p\n\nvar table = []struct{ a, b, c int }{" +
		strings.Repeat("{1, 2, 3}, ", 600) + "}\n\n//tla:model\nfunc model() { if table[599].b != 2 { panic(\"wrong\") } }\n"}
	if violation := checkOne(t, prog.write(t)).Violation; violation != nil {
		t.Errorf("found %v", violation)
	}
}

// The addresses of variables do not tell which goroutine made its own first.
func TestOrderOfAllocationsAddsNoStates(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	with := checkReport(t, "goroutines that allocate").States
	without := checkReport(t, "goroutines that do not allocate").States

	if with != without {
		t.Errorf("%d states with allocations and %d without them", with, without)
	}
}

func TestShowsWhoReceives(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	violation := violationIn(t, "receiver")
	for _, step := range violation.Steps {
		if step.Action == "send c (to goroutine 1)" && step.Goroutine == 2 {
			return
		}
	}

	t.Errorf("no step shows goroutine 2 sending to goroutine 1: %+v", violation.Steps)
}

func TestShowsRWMutex(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	violation := violationIn(t, "rwmutex")
	states := make([]string, 0, len(violation.Steps))

	for _, step := range violation.Steps {
		states = append(states, step.Vars["rw"])
	}

	const want = "locked unlocked read-locked(1) read-locked(2) read-locked(2)+writer-waiting"
	if got := strings.Join(states, " "); got != want {
		t.Errorf("rw is shown as %q, want %q", got, want)
	}
}

func TestShowsTime(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	violation := violationIn(t, "timer")

	var fires int

	for _, step := range violation.Steps {
		if step.Action == "a timer fires" {
			fires++
		}
	}

	if fires != 1 {
		t.Errorf("the timer fires in %d steps, want 1: %+v", fires, violation.Steps)
	}

	for _, step := range violation.Pending {
		if step.Goroutine != 1 {
			t.Errorf("the timer is shown as a goroutine: %+v", step)
		}
	}

	expectVars(t, "last", violation.Steps[len(violation.Steps)-1].Vars, map[string]string{"limit": "-58m30s"})
}

func TestShowsPanic(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	violation := violationIn(t, "panic")
	if violation.Kind != check.Panic {
		t.Fatalf("got %+v, want a panic", violation)
	}

	expectPending(t, violation, 11, "panic: boom")
}

// A report shows a panic that is recovered among the steps, once.
func TestShowsRecoveredPanic(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	violation := violationIn(t, "recovered panic")
	if violation.Kind != check.Panic {
		t.Fatalf("got %+v, want a panic", violation)
	}

	var panics []string

	for _, step := range violation.Steps {
		if strings.HasPrefix(step.Action, "panic") {
			panics = append(panics, fmt.Sprintf("%d %s", step.Pos.Line, step.Action))
		}
	}

	if len(panics) != 1 || !strings.HasPrefix(panics[0], "9 panic: ") || !strings.Contains(panics[0], "broken") {
		t.Errorf("panics among the steps: %q, want one on line 9", panics)
	}

	expectPending(t, violation, 19, "assignment to entry in nil map")
}

// Many steps can come between the two accesses of a data race.
func TestShowsEarlierAccess(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	violation := violationIn(t, "race with an earlier access")

	race := make([]string, 0, len(violation.Race))
	for _, step := range violation.Race {
		race = append(race, fmt.Sprintf("goroutine %d on line %d: %s", step.Goroutine, step.Pos.Line, step.Action))
	}

	want := []string{"goroutine 2 on line 10: write x", "goroutine 1 on line 20: read x"}
	if !slices.Equal(race, want) {
		t.Errorf("the data race is between %q, want %q", race, want)
	}
}

// Package sort swaps what the program gives to it, and a report should say so.
func TestShowsSorting(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const want = "swap what package sort sorts"

	race := violationIn(t, "sorting").Race
	if !slices.ContainsFunc(race, func(step check.Step) bool { return step.Action == want }) {
		t.Errorf("the data race is between %+v, want one with %q", race, want)
	}
}

// expectPending checks that a report ends with one goroutine, at line.
func expectPending(t *testing.T, violation *check.Violation, line int, action string) {
	t.Helper()

	pending := violation.Pending
	if len(pending) != 1 || pending[0].Pos.Line != line || pending[0].Action != action {
		t.Errorf("pending = %+v, want %q on line %d", pending, action, line)
	}
}
