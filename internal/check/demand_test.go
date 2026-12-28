package check_test

import (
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

	opts := translate.Options{Wide: false, Steps: limit, Around: nil, Unset: nil, EveryOrder: false}

	spec, err := pkg.Translate(pkg.Models[0], opts)
	if err != nil {
		t.Fatal(err)
	}

	if steps := strings.Count(spec.TLA, "\nAt_"); steps > 2*limit {
		t.Errorf("there are %d steps, want about %d", steps, limit)
	}
}
