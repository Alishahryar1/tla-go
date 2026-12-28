package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// writeModule writes the package p and its package bank to a new directory.
func writeModule(t *testing.T, text, bank string) string {
	t.Helper()

	dir := t.TempDir()

	err := os.Mkdir(filepath.Join(dir, "bank"), 0o750)
	if err != nil {
		t.Fatal(err)
	}

	for name, text := range map[string]string{
		"go.mod":       "module p\n\ngo 1.26\n",
		"p.go":         "package p\n\n" + text,
		"bank/bank.go": "package bank\n\n" + bank,
	} {
		err := os.WriteFile(filepath.Join(dir, filepath.FromSlash(name)), []byte(text), 0o600)
		if err != nil {
			t.Fatal(err)
		}
	}

	return dir
}

func jarPath() string {
	if jar := os.Getenv("TLA2TOOLS_JAR"); jar != "" {
		return jar
	}

	return filepath.Join("..", "..", ".tools", "tla2tools.jar")
}

func TestRun(t *testing.T) {
	t.Parallel()

	const testdata = "../../internal/check/testdata/"

	endless := writeModule(t, "var x int\n\n//tla:model\nfunc model() { for { x++ } }\n", "")
	other := writeModule(t,
		"import \"p/bank\"\n\n//tla:model\nfunc model() { go bank.Add(1); bank.Add(2) }\n",
		"var total int\n\nfunc Add(n int) { total += n }\n")

	const model = "//tla:model\nfunc model() {}\n"

	two := writeModule(t, model, "var x int\n\n//tla:model\nfunc model() { go func() { x++ }(); x++ }\n")
	none := writeModule(t, "", "")
	misspelled := writeModule(t, model, "//tla:modle\nfunc model() {}\n")
	unsupported := writeModule(t, "import \"os\"\n\n//tla:model\nfunc model() { os.Remove(\"a\") }\n", model)
	partly := writeModule(t,
		"import \"os\"\n\n//tla:model\nfunc model() { os.Remove(\"a\") }\n\n//tla:model\nfunc broken() { panic(1) }\n", "")
	tested := writeModule(t, model, "")

	err := os.WriteFile(filepath.Join(tested, "p_test.go"), []byte("package p\n\n//tla:model\nfunc other() {}\n"), 0o600)
	if err != nil {
		t.Fatal(err)
	}

	tests := []struct {
		name   string
		args   []string // of the check command
		status int
		want   string
	}{
		{"broken", []string{testdata + "withdraw_broken"}, 1, "balance=-100 mu=locked"},
		{"fixed", []string{testdata + "withdraw_fixed"}, 0, "ok    twoWithdrawals"},
		{"endless", []string{"-timeout", "5s", endless}, 2, "did not finish"},
		{"other package", []string{other}, 1, "bank/bank.go:5 "},
		{"all packages", []string{two + "/..."}, 1, "bank\nFAIL  model: data race"},
		{"two directories", []string{two, two + "/bank"}, 1, "bank\nFAIL  model: data race"},
		{"all but one", []string{unsupported + "/..."}, 2, "ok    model: no violations"},
		{"all models but one", []string{partly}, 2, "FAIL  broken: panic"},
		{"annotations", []string{"-github", two + "/..."}, 1, "::error title=tla-go::model: data race%0Agoroutine"},
		{"no models", []string{none + "/..."}, 2, "no package has a //tla:model function"},
		{"misspelled", []string{misspelled + "/..."}, 2, "unknown directive //tla:modle"},
		{"in a test", []string{tested + "/..."}, 2, "p_test.go:3:1: models in _test.go files are not checked"},
		{"annotated", []string{"-github", none + "/..."}, 2, "::error title=tla-go::looking for models: "},
		{"specs of two", []string{"-spec", t.TempDir(), two + "/..."}, 2, "-spec is for one package"},
		{"no TLC", []string{"-tlc", ""}, 2, "TLC not found"},
		{"unknown flag", []string{"-fast"}, 2, "not defined: -fast"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			shard.Select(t)
			t.Parallel()
			expectRun(t, append([]string{checkCommand, "-tlc", jarPath()}, test.args...), test.status, test.want)
		})
	}

	t.Run("no command", func(t *testing.T) {
		shard.Select(t)
		t.Parallel()
		expectRun(t, nil, exitFailed, "usage:")
	})
}

func expectRun(t *testing.T, args []string, status int, want string) {
	t.Helper()

	var out strings.Builder

	got := run(args, &out, &out)
	if got != status {
		t.Errorf("status = %d, want %d", got, status)
	}

	if !strings.Contains(out.String(), want) {
		t.Errorf("output does not contain %q:\n%s", want, out.String())
	}
}
