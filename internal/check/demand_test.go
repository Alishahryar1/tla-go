package check_test

import (
	"context"
	"errors"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// long is a program with many more steps than are translated at first.
func long(before string) string {
	const pairs = 600

	return "package p\n\nimport \"sync\"\n\nvar mu sync.Mutex\nvar never bool\n\n//tla:model\nfunc model() {\n\t" +
		before + "\n" + strings.Repeat("\tmu.Lock()\n\tmu.Unlock()\n", pairs) + "\tpanic(\"the end\")\n}\n"
}

// TestTranslatesUntilTheEnd checks that code far from the start is not left out.
func TestTranslatesUntilTheEnd(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	prog := program{name: "", text: long(""), others: nil}

	results, err := check.Check(t.Context(), prog.write(t), options(t))
	if err != nil {
		t.Fatal(err)
	}

	violation := results[0].Violation
	if violation == nil || violation.Kind != check.Panic {
		t.Errorf("got %+v, want the panic at the end", violation)
	}
}

// TestTranslationEndsInTime checks that translating much code heeds the time limit, as TLC does.
func TestTranslationEndsInTime(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	prog := program{name: "", text: long(""), others: nil}

	pkg, err := translate.Load(t.Context(), prog.write(t))
	if err != nil {
		t.Fatal(err)
	}

	ctx, cancel := context.WithCancel(t.Context())
	cancel()

	opts := translate.Options{
		Wide: false, Steps: 1, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	_, err = pkg.Translate(ctx, pkg.Models[0], opts)
	if !errors.Is(err, context.Canceled) {
		t.Errorf("err = %v, want %v", err, context.Canceled)
	}
}

// TestTranslatesOnlyWhatIsNear checks that a program of any size takes no longer than the
// part of it that runs.
func TestTranslatesOnlyWhatIsNear(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	prog := program{name: "", text: long("if !never { return }"), others: nil}

	pkg, err := translate.Load(t.Context(), prog.write(t))
	if err != nil {
		t.Fatal(err)
	}

	const limit = 10

	opts := translate.Options{
		Wide: false, Steps: limit, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	spec, err := pkg.Translate(t.Context(), pkg.Models[0], opts)
	if err != nil {
		t.Fatal(err)
	}

	if steps := strings.Count(spec.TLA, "\nAt_"); steps > 2*limit {
		t.Errorf("there are %d steps, want about %d", steps, limit)
	}
}

// TestFindsStepsQuickly checks that the search for the step of a goroutine takes only a few
// comparisons in a program with many steps.
func TestFindsStepsQuickly(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	prog := program{name: "", text: long(""), others: nil}

	pkg, err := translate.Load(t.Context(), prog.write(t))
	if err != nil {
		t.Fatal(err)
	}

	opts := translate.Options{
		Wide: false, Steps: 1000, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	spec, err := pkg.Translate(t.Context(), pkg.Models[0], opts)
	if err != nil {
		t.Fatal(err)
	}

	_, search, _ := strings.Cut(spec.TLA, "\nStep(g) ==")
	search, _, _ = strings.Cut(search, "\n\n")

	const enough = 12 // as 2^10 is more than the number of steps

	deepest := 0
	for line := range strings.SplitSeq(search, "\n") {
		deepest = max(deepest, len(line)-len(strings.TrimLeft(line, " ")))
	}

	if steps := strings.Count(search, "At_"); steps < 900 || deepest > enough {
		t.Errorf("%d comparisons for %d steps, want at most %d", deepest, steps, enough)
	}
}
