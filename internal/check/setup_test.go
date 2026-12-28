package check_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// withSetup returns the module of a program whose initialization has the given code.
func withSetup(t *testing.T, setup string) string {
	t.Helper()

	text := "package p\n\nvar table []int\nvar x int\n\nfunc init() {\n" + setup + "}\n\n" +
		"//tla:model\nfunc model() { x = len(table) }\n"
	prog := program{name: "", text: text, others: nil}

	pkg, err := translate.Load(prog.write(t))
	if err != nil {
		t.Fatal(err)
	}

	const steps = 1000

	spec, err := pkg.Translate(pkg.Models[0], translate.Options{Wide: false, Steps: steps, Around: nil, Unset: nil})
	if err != nil {
		t.Fatal(err)
	}

	return spec.TLA
}

// TestStepsOfSetupAreShort checks that long code is several steps. TLC goes through the
// definitions of a step one by one to look one up, so a long step takes quadratic time.
func TestStepsOfSetupAreShort(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const (
		elems = 1000
		most  = 250
	)

	module := withSetup(t, "table = []int{"+strings.Repeat("1, ", elems)+"}\n")

	for step := range strings.SplitSeq(module, "\nAt_") {
		if defs := strings.Count(step, "LET "); defs > most {
			name, _, _ := strings.Cut(step, "(")
			t.Errorf("At_%s has %d definitions, want at most %d", name, defs, most)
		}
	}
}

// TestSetupIsNotCopied checks that what follows a branch is in the module once, and not
// once for each way to get there.
func TestSetupIsNotCopied(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const branches = 6

	var setup strings.Builder

	setup.WriteString("\tn := x\n")

	for i := range branches {
		fmt.Fprintf(&setup, "\tif n > %d {\n\t\tn += %d\n\t}\n", i, i+1)
	}

	setup.WriteString("\ttable = make([]int, 12345+n)\n")

	if copies := strings.Count(withSetup(t, setup.String()), "(12345 + "); copies > 1 {
		t.Errorf("the code after %d branches is there %d times, want once", branches, copies)
	}
}
