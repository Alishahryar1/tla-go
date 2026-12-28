package check_test

import (
	"errors"
	"maps"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/txtar"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// mainFile is the file of the package p.
const mainFile = "p.go"

// A program is a module to check: the text of the package p, and the other
// files by their path.
type program struct {
	name   string
	text   string
	others map[string]string
}

// write writes the module to a new directory.
func (p *program) write(t *testing.T) string {
	t.Helper()

	files := map[string]string{"go.mod": "module p\n\ngo 1.26\n", mainFile: p.text}
	maps.Copy(files, p.others)

	dir := t.TempDir()
	for name, text := range files {
		file := filepath.Join(dir, filepath.FromSlash(name))

		err := os.MkdirAll(filepath.Dir(file), 0o750)
		if err != nil {
			t.Fatal(err)
		}

		err = os.WriteFile(file, []byte(text), 0o600)
		if err != nil {
			t.Fatal(err)
		}
	}

	return dir
}

// archives returns the files in a directory of testdata by their names.
func archives(t *testing.T, dir string) map[string]*txtar.Archive {
	t.Helper()

	files, err := filepath.Glob(filepath.Join("testdata", dir, "*.txtar"))
	if err != nil {
		t.Fatal(err)
	}

	if len(files) == 0 {
		t.Fatalf("no programs in testdata/%s", dir)
	}

	found := map[string]*txtar.Archive{}

	for _, file := range files {
		archive, err := txtar.ParseFile(file)
		if err != nil {
			t.Fatal(err)
		}

		found[strings.TrimSuffix(filepath.Base(file), ".txtar")] = archive
	}

	return found
}

// programs returns the programs in archive. A file called "name" is the package
// p of a program, and "name: file" another file of it. The file "header" is the
// beginning of every program, and other files with a "/" are in all of them.
func programs(archive *txtar.Archive) []program {
	var (
		header string
		found  []program
	)

	shared := map[string]string{}

	for _, file := range archive.Files {
		text := string(file.Data)
		_, other, ofLast := strings.Cut(file.Name, ": ")

		switch {
		case file.Name == "header":
			header = text
		case ofLast:
			found[len(found)-1].others[other] = text
		case strings.Contains(file.Name, "/"):
			shared[file.Name] = text
		default:
			found = append(found, program{file.Name, header + text, map[string]string{}})
		}
	}

	for _, prog := range found {
		maps.Copy(prog.others, shared)
	}

	return found
}

// A wish is what a check of a program must give. It is written in the first
// lines of the program:
//
//	//want ok                 there is no violation
//	//want data race: x       a violation of this kind, with x in its report
//	//want unsupported: x     an [translate.UnsupportedError] with x in its text
//	//want ErrRange           this error
//	//want error: x           any error with x in its text
//	//at b.go                 the report or the error ends in this file
//	//first x = 1             how the first state shows a variable
//	//last x = 2              how the last state shows a variable
type wish struct {
	result, text string
	file         string
	first, last  map[string]string
}

// cut removes the lines about the wish from the program and returns it.
func (p *program) cut(t *testing.T) wish {
	t.Helper()

	want := wish{result: "", text: "", file: "", first: map[string]string{}, last: map[string]string{}}

	var rest []string

	for line := range strings.Lines(p.text) {
		word, value, _ := strings.Cut(strings.TrimSpace(line), " ")
		name, shown, _ := strings.Cut(value, " = ")

		switch word {
		case "//want":
			want.result, want.text, _ = strings.Cut(value, ": ")
		case "//at":
			want.file = value
		case "//first":
			want.first[name] = shown
		case "//last":
			want.last[name] = shown
		default:
			rest = append(rest, line)
		}
	}

	if want.result == "" {
		t.Fatalf("%s does not say what it wants", p.name)
	}

	p.text = strings.Join(rest, "")

	return want
}

// TestRules checks the programs in testdata/rules.
func TestRules(t *testing.T) {
	t.Parallel()

	for group, archive := range archives(t, "rules") {
		t.Run(group, func(t *testing.T) {
			t.Parallel()

			for _, prog := range programs(archive) {
				t.Run(prog.name, func(t *testing.T) {
					shard.Select(t)
					t.Parallel()

					want := prog.cut(t)
					results, err := check.Check(t.Context(), prog.write(t), options(t))

					switch want.result {
					case "error", "unsupported", "ErrRange", "ErrPanic", "ErrFormat", "ErrFloat", "ErrEndless", "ErrWrite",
						"ErrLog":
						want.expectError(t, err)
					default:
						if err != nil {
							t.Fatal(err)
						}

						want.expectViolation(t, prog, results[0].Violation)
					}
				})
			}
		})
	}
}

func (w wish) expectError(t *testing.T, err error) {
	t.Helper()

	if err == nil || !strings.Contains(err.Error(), w.text) {
		t.Fatalf("err = %v, want one with %q", err, w.text)
	}

	kinds := map[string]error{
		"ErrRange": check.ErrRange, "ErrPanic": check.ErrPanic,
		"ErrFormat": check.ErrFormat, "ErrLog": check.ErrLog, "ErrFloat": check.ErrFloat, "ErrEndless": check.ErrEndless,
		"ErrWrite": check.ErrWrite,
	}

	kind := kinds[w.result]
	if kind != nil && !errors.Is(err, kind) {
		t.Fatalf("err = %v, want %v", err, kind)
	}

	if w.result != "unsupported" {
		return
	}

	unsupported, ok := errors.AsType[*translate.UnsupportedError](err)
	if !ok {
		t.Fatalf("err = %v, want an UnsupportedError", err)
	}

	file := mainFile
	if w.file != "" {
		file = w.file
	}

	if unsupported.Pos.Line == 0 || filepath.Base(unsupported.Pos.Filename) != file {
		t.Errorf("the error is at %q, want it in %s", unsupported.Pos, file)
	}
}

func (w wish) expectViolation(t *testing.T, prog program, violation *check.Violation) {
	t.Helper()

	kind := "ok"
	if violation != nil {
		kind = string(violation.Kind)
	}

	if kind != w.result {
		t.Fatalf("the result is %q, want %q: %+v", kind, w.result, violation)
	}

	if violation == nil {
		return
	}

	w.expectReport(t, prog, violation)

	// A panic can come before the first step.
	if len(violation.Steps) > 0 {
		expectVars(t, "first", violation.Steps[0].Vars, w.first)
		expectVars(t, "last", violation.Steps[len(violation.Steps)-1].Vars, w.last)
	} else if len(w.first)+len(w.last) > 0 {
		t.Error("the report has no states")
	}
}

// relevant returns the steps of a report that have to mention what is wrong.
func relevant(t *testing.T, violation *check.Violation) []check.Step {
	t.Helper()

	if violation.Kind != check.DataRace {
		return slices.Concat(violation.Steps, violation.Pending)
	}

	race := violation.Race
	if len(race) != 2 || race[0].Goroutine == race[1].Goroutine {
		t.Fatalf("the data race is between %+v, want two goroutines", race)
	}

	return race
}

func (w wish) expectReport(t *testing.T, prog program, violation *check.Violation) {
	t.Helper()

	files := map[string]bool{mainFile: true}
	for name := range prog.others {
		files[path.Base(name)] = true
	}

	shown := relevant(t, violation)
	actions := make([]string, 0, len(shown))

	for _, step := range shown {
		actions = append(actions, step.Action)

		if step.Pos.Line == 0 || !files[filepath.Base(step.Pos.Filename)] {
			t.Errorf("%q is reported at %q, outside the program", step.Action, step.Pos)
		}
	}

	if !strings.Contains(strings.Join(actions, "\n"), w.text) {
		t.Errorf("the report does not mention %q: %q", w.text, actions)
	}

	if w.file == "" {
		return
	}

	end := shown[len(shown)-1]
	if violation.Kind == check.Invariant {
		end = violation.Steps[len(violation.Steps)-1]
	}

	if filepath.Base(end.Pos.Filename) != w.file || !strings.Contains(end.Action, w.text) {
		t.Errorf("the report ends with %q at %s, want %q in %s", end.Action, end.Pos, w.text, w.file)
	}
}

func expectVars(t *testing.T, state string, got, want map[string]string) {
	t.Helper()

	for name, value := range want {
		if got[name] != value {
			t.Errorf("the %s state shows %s as %s, want %s", state, name, got[name], value)
		}
	}
}
