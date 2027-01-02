package check_test

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/tlc"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestGoesOnInTheInnermostFunction checks that the code around many calls, which the program
// gets to much later, does not take the place of the code that it is about to run.
func TestGoesOnInTheInnermostFunction(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const (
		calls, steps = 20, 50
		most         = 8
		pair         = "\tmu.Lock()\n\tmu.Unlock()\n"
	)

	var text strings.Builder

	text.WriteString("package p\n\nimport \"sync\"\n\nvar mu sync.Mutex\n\n//tla:model\nfunc model() {\n")
	text.WriteString(strings.Repeat("\tfunc() {\n", calls) + strings.Repeat(pair, 2*steps) + "\tpanic(\"the end\")\n")
	text.WriteString(strings.Repeat("\t}()\n"+strings.Repeat(pair, steps/2), calls) + "}\n")

	prog := program{name: "", text: text.String(), others: nil}

	if rounds := len(translations(t, prog, steps)); rounds > most {
		t.Errorf("the program took %d rounds, want at most %d", rounds, most)
	}
}

// TestForgetsWhatDoesNotRun checks that a program with much code that does not run does not
// get larger with every round.
func TestForgetsWhatDoesNotRun(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const (
		parts, steps = 10, 20
		pair         = "\t\tmu.Lock()\n\t\tmu.Unlock()\n"
	)

	text := "package p\n\nimport \"sync\"\n\nvar mu sync.Mutex\nvar never bool\n\n//tla:model\nfunc model() {\n" +
		strings.Repeat("\tif never {\n"+strings.Repeat(pair, steps)+"\t}\n"+strings.Repeat(pair, steps/4), parts) + "}\n"

	all := translations(t, program{name: "", text: text, others: nil}, steps)

	const runs = parts * (steps/2 + 2)

	if last := strings.Count(all[len(all)-1].TLA, "\nAt_"); last > 3*runs {
		t.Errorf("there are %d steps in the end, but only about %d run", last, runs)
	}
}

// TestDoesNotInitializeOnAGuess checks that a variable whose initialization runs much code is
// left out if only code that never runs uses it.
func TestDoesNotInitializeOnAGuess(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const functions, steps = 20, 20

	var text strings.Builder

	text.WriteString("package p\n\nimport \"sync\"\n\nvar mu, own sync.Mutex\n")
	text.WriteString("var never bool\nvar large = build0()\n\n")

	for i := range functions {
		fmt.Fprintf(&text, "func build%d() int { own.Lock(); own.Unlock(); return build%d() }\n", i, i+1)
	}

	fmt.Fprintf(&text, "func build%d() int { return 1 }\n\n//tla:model\nfunc model() {\n", functions)
	text.WriteString(strings.Repeat("\tmu.Lock()\n\tmu.Unlock()\n", 2*steps) + "\tif never && large > 0 { panic(1) }\n}\n")

	all := translations(t, program{name: "", text: text.String(), others: nil}, steps)

	if len(all) == 1 || strings.Contains(all[len(all)-1].TLA, "build") {
		t.Errorf("after %d rounds, the variable is initialized", len(all))
	}
}

// TestGoesOnAfterCalls checks that it does not take a round for each function that goes on after
// a call, even if there is much code around that never runs.
func TestGoesOnAfterCalls(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const functions, steps, most = 12, 100, 4

	var text strings.Builder

	text.WriteString("package p\n\nimport \"sync\"\n\nvar mu sync.Mutex\nvar never bool\n\n")

	some := strings.Repeat("\tmu.Lock()\n\tmu.Unlock()\n", 2)

	for i := range functions {
		fmt.Fprintf(&text, "func call%d() {\n\tcall%d()\n\tif never { other%d() }\n%s}\n", i, i+1, i, some)
		fmt.Fprintf(&text, "func other%d() {\n%s}\n", i, strings.Repeat(some, steps))
	}

	fmt.Fprintf(&text, "func call%d() {}\n\n//tla:model\nfunc model() { call0() }\n", functions)

	prog := program{name: "", text: text.String(), others: nil}
	if rounds := len(translations(t, prog, steps)); rounds > most {
		t.Errorf("it took %d rounds, want at most %d", rounds, most)
	}
}

// TestGoesOnInSmallFunctions checks that it does not take a round for each small function that is
// called after another call returns.
func TestGoesOnInSmallFunctions(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const functions, steps, most = 12, 100, 4

	var text strings.Builder

	text.WriteString("package p\n\nimport \"sync\"\n\nvar mu sync.Mutex\nvar never bool\n\n")

	some := strings.Repeat("\tmu.Lock()\n\tmu.Unlock()\n", 2)

	for i := range functions {
		fmt.Fprintf(&text, "func call%d() {\n\tcall%d()\n\tif never { other%d() }\n\tsmall%d()\n}\n", i, i+1, i, i)
		fmt.Fprintf(&text, "func other%d() {\n%s}\n", i, strings.Repeat("\tif never { mu.Lock() }\n\tmu.Unlock()\n", steps))
		fmt.Fprintf(&text, "func small%d() {\n%s}\n", i, some)
	}

	fmt.Fprintf(&text, "func call%d() {}\n\n//tla:model\nfunc model() { call0() }\n", functions)

	prog := program{name: "", text: text.String(), others: nil}
	if rounds := len(translations(t, prog, steps)); rounds > most {
		t.Errorf("it took %d rounds, want at most %d", rounds, most)
	}
}

// TestGoesOnWhereStepsAreSplit checks that a step that ran can end at a place that the translation
// before did not have. More code can split it there, and it would take a round for each such place.
func TestGoesOnWhereStepsAreSplit(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const steps, pairs = 5, 50

	some := strings.Repeat("\tmu.Lock()\n\tmu.Unlock()\n", pairs)
	text := "package p\n\nimport \"sync\"\n\nvar mu sync.Mutex\nvar never bool\n\nfunc other() {\n" + some +
		"}\n\n//tla:model\nfunc model() {\n\tif never { other() }\n" + some + "}\n"

	prog := program{name: "", text: text, others: nil}

	pkg, err := translate.Load(t.Context(), prog.write(t))
	if err != nil {
		t.Fatal(err)
	}

	how := translate.Options{
		Wide: false, Steps: steps, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}
	_, far := round(t, pkg, how)
	how.GoOn(far)

	count := func() int {
		spec, err := pkg.Translate(t.Context(), pkg.Models[0], how)
		if err != nil {
			t.Fatal(err)
		}

		return strings.Count(spec.TLA, "\nAt_other")
	}

	if known := count(); known > 0 {
		t.Errorf("there are %d steps of the function, which did not run", known)
	}

	how.Known = how.Ran // so all others are new

	if count() == 0 {
		t.Error("there are no steps of the function, where the program may have been without a step that ends there")
	}
}

// TestRemembersOtherGoroutines checks that the code that one goroutine is about to run stays when
// another one gets to code that is not translated.
func TestRemembersOtherGoroutines(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const (
		turns, steps = 12, 20
		most         = 6
	)

	var text strings.Builder

	text.WriteString("package p\n\nvar there, back = make(chan int), make(chan int)\n\n")

	for i := range turns {
		fmt.Fprintf(&text, "func ask%d() {\n\tthere <- %d\n\t<-back\n\task%d()\n}\n", i, i, i+1)
		fmt.Fprintf(&text, "func answer%d() {\n\t<-there\n\tback <- %d\n\tanswer%d()\n}\n", i, i, i+1)
	}

	fmt.Fprintf(&text, "func ask%d() {}\nfunc answer%d() {}\n\n", turns, turns)
	text.WriteString("//tla:model\nfunc model() {\n\tgo answer0()\n\task0()\n}\n")

	prog := program{name: "", text: text.String(), others: nil}
	if rounds := len(translations(t, prog, steps)); rounds > most {
		t.Errorf("it took %d rounds, want at most %d", rounds, most)
	}
}

// TestGoesOnWhereItWas checks that the code that the program is about to run stays when more code
// splits the steps before it, as an interface can then hold more types.
func TestGoesOnWhereItWas(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const (
		steps = 500
		most  = 5
		text  = `package p

import (
	"errors"
	"fmt"
)

var errFull = errors.New("full")
var n int

//tla:model
func model() {
	inner := fmt.Errorf("a: %w", errFull)
	if err := fmt.Errorf("b: %w", inner); !errors.Is(err, errFull) || errors.Unwrap(err) != inner { n = 1 }
	if fmt.Errorf("%v", inner).Error() != "a: full" { n = 1 }
	if !errors.Is(fmt.Errorf("%w and %w", inner, errFull), errFull) { n = 1 }
	var none error
	if fmt.Errorf("%w", none).Error() != "%!w(<nil>)" { n = 2 }
}
`
	)

	if rounds := len(translations(t, program{name: "", text: text, others: nil}, steps)); rounds > most {
		t.Errorf("it took %d rounds, want at most %d", rounds, most)
	}
}

// translations returns those that it takes to check prog, which has no violations.
func translations(t *testing.T, prog program, steps int) []*translate.Spec {
	t.Helper()

	pkg, err := translate.Load(t.Context(), prog.write(t))
	if err != nil {
		t.Fatal(err)
	}

	how := translate.Options{
		Wide: false, Steps: steps, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: nil, Limits: nil, Ordered: nil, EveryOrder: false,
	}

	var all []*translate.Spec

	for {
		spec, far := round(t, pkg, how)

		all = append(all, spec)
		if far == nil {
			return all
		}

		how.GoOn(far)
	}
}

// round translates and checks the model of pkg. It returns how that got too far, if it did.
func round(t *testing.T, pkg *translate.Package, how translate.Options) (*translate.Spec, *translate.FarError) {
	t.Helper()

	spec, err := pkg.Translate(t.Context(), pkg.Models[0], how)
	if err != nil {
		t.Fatal(err)
	}

	opts := tlc.Options{Jar: tlcJar(t), Workers: 1, Results: os.Getenv("TLC_RESULTS")}

	_, err = tlc.Run(t.Context(), writeModule(t, spec.TLA, spec.Config), translate.ModuleName, opts)
	if err == nil {
		return spec, nil
	}

	failed, hasFailed := errors.AsType[*tlc.Error](err)
	if !hasFailed {
		t.Fatal(err)
	}

	far, isFar := errors.AsType[*translate.FarError](spec.Reached(failed.Output))
	if !isFar {
		t.Fatal(err)
	}

	return spec, far
}

// TestEndsBeforeTheTrace checks that nobody waits for a trace that is not used.
func TestEndsBeforeTheTrace(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const (
		module = "---- MODULE Model ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\n" +
			"Next == x' = IF x = 5 THEN %s ELSE x + 1\n====\n"
		config = "INIT Init\nNEXT Next\n"
		failed = 255 // the exit code
	)

	for _, test := range []struct {
		name, last, output string
		code               int
	}{
		{"assertion", `Assert(FALSE, <<"why", x>>)`, `<<"why", 5>>`, 14},
		{"overflow", "x * 1000000000", "Overflow when computing 5*1000000000", failed},
	} {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()

			dir := writeModule(t, fmt.Sprintf(module, test.last), config)
			_, err := tlc.Run(t.Context(), dir, "Model", tlc.Options{Jar: tlcJar(t), Workers: 1, Results: ""})

			failed, ok := errors.AsType[*tlc.Error](err)
			if !ok {
				t.Fatalf("got %v, want an error of TLC", err)
			}

			if !strings.HasSuffix(strings.TrimSpace(failed.Output), test.output) {
				t.Errorf("the output does not end with the message:\n%s", failed.Output)
			}

			if failed.ExitCode != test.code {
				t.Errorf("got exit code %d, want %d", failed.ExitCode, test.code)
			}
		})
	}
}

// writeModule writes a module and its configuration to a new directory, which it returns.
func writeModule(t *testing.T, module, config string) string {
	t.Helper()

	dir := t.TempDir()

	for name, text := range map[string]string{".tla": module, ".cfg": config} {
		err := os.WriteFile(filepath.Join(dir, translate.ModuleName+name), []byte(text), 0o600)
		if err != nil {
			t.Fatal(err)
		}
	}

	return dir
}
