package check_test

import (
	"errors"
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

	pkg, err := translate.Load(t.Context(), prog.write(t))
	if err != nil {
		t.Fatal(err)
	}

	how := translate.Options{Wide: false, Steps: steps, Around: nil, Unset: nil, EveryOrder: false}

	for range most {
		spec, err := pkg.Translate(pkg.Models[0], how)
		if err != nil {
			t.Fatal(err)
		}

		_, err = tlc.Run(t.Context(), tlcJar(t), writeModule(t, spec.TLA, spec.Config), translate.ModuleName, 1)
		if err == nil {
			return
		}

		failed, hasFailed := errors.AsType[*tlc.Error](err)
		if !hasFailed {
			t.Fatal(err)
		}

		far, isFar := errors.AsType[*translate.FarError](spec.Reached(failed.Output))
		if !isFar {
			t.Fatal(err)
		}

		how.Around = append(how.Around, far.Places)
	}

	t.Errorf("the program is not done after %d rounds", most)
}

// TestEndsAtAssertions checks that nobody waits for a trace that is not used.
func TestEndsAtAssertions(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const (
		module = "---- MODULE Model ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\n" +
			"Next == x' = IF x = 5 THEN Assert(FALSE, <<\"why\", x>>) ELSE x + 1\n====\n"
		config = "INIT Init\nNEXT Next\n"
	)

	_, err := tlc.Run(t.Context(), tlcJar(t), writeModule(t, module, config), "Model", 1)

	failed, ok := errors.AsType[*tlc.Error](err)
	if !ok {
		t.Fatalf("got %v, want an error of TLC", err)
	}

	if !strings.HasSuffix(strings.TrimSpace(failed.Output), `<<"why", 5>>`) {
		t.Errorf("the output does not end with the message:\n%s", failed.Output)
	}

	const assertion = 14
	if failed.ExitCode != assertion {
		t.Errorf("got exit code %d, want %d", failed.ExitCode, assertion)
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
