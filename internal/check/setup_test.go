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

	pkg, err := translate.Load(t.Context(), prog.write(t))
	if err != nil {
		t.Fatal(err)
	}

	const steps = 1000

	opts := translate.Options{
		Wide: false, Steps: steps, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	spec, err := pkg.Translate(t.Context(), pkg.Models[0], opts)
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

	module := withSetup(t, "for range 2 { x++ }\ntable = []int{"+strings.Repeat("1, ", elems)+"}\n")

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

// TestTablesNeedNoSteps checks that TLC starts with the values that are known, and does not
// have to work them out.
func TestTablesNeedNoSteps(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	module := withSetup(t, `
	type pair struct { name string; next *pair; all []int }
	first := &pair{name: "first"}
	pairs := map[string]*pair{"first": first, "next": {next: first, all: []int{1, 2}}}
	pairs["other"] = &pair{all: table}
	var held any = pairs
	kept = held
	table = []int{1, 2, 3}
}

var kept any

func init() {
	if kept == nil { x = 2 }
`)

	for _, step := range strings.Split(module, "\nAt_")[1:] {
		if name, _, _ := strings.Cut(step, "("); strings.HasPrefix(name, "init_") && !strings.HasPrefix(name, "init_2") {
			t.Errorf("At_%s is a step of the setup", name)
		}
	}
}
