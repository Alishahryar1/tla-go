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
			_, err := tlc.Run(t.Context(), tlcJar(t), dir, "Model", 1)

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
