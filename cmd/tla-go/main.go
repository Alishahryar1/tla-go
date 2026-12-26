// Command tla-go model-checks Go code: it translates a package to TLA+ and has
// TLC explore every interleaving of its goroutines.
package main

import (
	"context"
	"flag"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/Alishahryar1/tla-go/internal/check"
)

const usage = `usage: tla-go check [flags] [dir]

Checks every //tla:model function of the Go package in dir (default ".")
against its //tla:invariant functions. It also looks for data races, deadlocks,
panics and unlocks of unlocked mutexes.

Exit status: 0 no violations, 1 violation found, 2 could not check.

flags:
`

func main() { os.Exit(run(os.Args[1:], os.Stdout, os.Stderr)) }

func run(args []string, stdout, stderr io.Writer) int {
	flags := flag.NewFlagSet("tla-go check", flag.ContinueOnError)
	flags.SetOutput(stderr)
	flags.Usage = func() {
		fmt.Fprint(stderr, usage)
		flags.PrintDefaults()
	}
	jar := flags.String("tlc", os.Getenv("TLA2TOOLS_JAR"), "path to tla2tools.jar (default $TLA2TOOLS_JAR)")
	spec := flags.String("spec", "", "keep the generated TLA+ in this directory")
	workers := flags.Int("workers", 1, "TLC threads; with more than 1 the trace may not be the shortest")
	timeout := flags.Duration("timeout", 10*time.Minute, "give up after this long")
	if len(args) == 0 || args[0] != "check" {
		flags.Usage()
		return 2
	}
	if err := flags.Parse(args[1:]); err != nil {
		return 2
	}
	dir := "."
	if flags.NArg() > 1 {
		flags.Usage()
		return 2
	} else if flags.NArg() == 1 {
		dir = flags.Arg(0)
	}
	if *jar == "" {
		fmt.Fprintln(stderr, "tla-go: TLC not found. Download tla2tools.jar from https://github.com/tlaplus/tlaplus/releases and pass it with -tlc or $TLA2TOOLS_JAR.")
		return 2
	}

	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	results, err := check.Check(ctx, dir, check.Options{Jar: *jar, Workers: *workers, SpecDir: *spec})
	status := 0
	for _, r := range results {
		report(stdout, r, dir)
		if r.Violation != nil {
			status = 1
		}
	}
	if err != nil {
		fmt.Fprintf(stderr, "tla-go: %v\n", err)
		return 2
	}
	return status
}

// report writes the result of checking the package in dir.
func report(w io.Writer, r check.Result, dir string) {
	v := r.Violation
	if v == nil {
		fmt.Fprintf(w, "ok    %s: no violations in any of its %d states\n", r.Model, r.States)
		return
	}
	what := string(v.Kind)
	if v.Rule != "" {
		what = fmt.Sprintf("%s %s is broken", v.Kind, v.Rule)
	}
	fmt.Fprintf(w, "FAIL  %s: %s\n\n", r.Model, what)
	for i, s := range v.Steps {
		fmt.Fprintf(w, "  %2d. %s   %s\n", i+1, line(s, dir), values(s.Vars))
	}
	if v.Kind != check.Invariant && len(v.Pending) > 0 {
		fmt.Fprintf(w, "\n  now stuck or about to run:\n")
		for _, s := range v.Pending {
			fmt.Fprintf(w, "      %s\n", line(s, dir))
		}
	}
	fmt.Fprintln(w)
}

func line(s check.Step, dir string) string {
	where := fmt.Sprintf("%s:%d", filepath.Base(s.Pos.Filename), s.Pos.Line)
	in := filepath.Dir(s.Pos.Filename)
	if abs, err := filepath.Abs(dir); err == nil && in != abs { // in another package
		where = filepath.Base(in) + "/" + where
	}
	return fmt.Sprintf("goroutine %d  %-14s %-28s", s.Goroutine, where, s.Action)
}

func values(vars map[string]string) string {
	var out []string
	for _, name := range slices.Sorted(maps.Keys(vars)) {
		out = append(out, name+"="+vars[name])
	}
	return strings.Join(out, " ")
}
