// Command tla-go model-checks Go code: it translates a package to TLA+ and has
// TLC explore every interleaving of its goroutines.
package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"log"
	"maps"
	"os"
	"os/signal"
	"path/filepath"
	"slices"
	"strings"
	"syscall"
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

// checkCommand is the only command.
const checkCommand = "check"

// The exit status.
const (
	exitOK = iota
	exitViolation
	exitFailed
)

const defaultTimeout = 10 * time.Minute

var (
	errUsage = errors.New("wrong arguments") // which usage explains
	errNoTLC = errors.New("TLC not found. Download tla2tools.jar from " +
		"https://github.com/tlaplus/tlaplus/releases and pass it with -tlc or $TLA2TOOLS_JAR")
)

func main() { os.Exit(run(os.Args[1:], os.Stdout, os.Stderr)) }

func run(args []string, stdout, stderr io.Writer) int {
	opts, err := parse(args, stderr)
	if errors.Is(err, errUsage) {
		return exitFailed
	}

	logger := log.New(stderr, "tla-go: ", 0)
	if err != nil {
		logger.Print(err)

		return exitFailed
	}

	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	context.AfterFunc(ctx, stop) // so that a second signal ends the program at once

	ctx, cancel := context.WithTimeout(ctx, opts.timeout)
	defer cancel()

	results, failure := check.Check(ctx, opts.dir, opts.check)

	status := exitOK

	var out strings.Builder

	for _, result := range results {
		report(&out, result, opts.dir)

		if result.Violation != nil {
			status = exitViolation
		}
	}

	_, err = io.WriteString(stdout, out.String())

	err = errors.Join(failure, err)
	if err != nil {
		logger.Print(err)

		return exitFailed
	}

	return status
}

// options is what the arguments ask for.
type options struct {
	dir     string
	timeout time.Duration
	check   check.Options
}

// parse reads the arguments. If they are wrong, it writes why and returns errUsage.
func parse(args []string, stderr io.Writer) (*options, error) {
	opts := &options{dir: ".", timeout: 0, check: check.Options{Jar: "", Workers: 0, SpecDir: "", EveryOrder: false}}

	flags := flag.NewFlagSet("tla-go "+checkCommand, flag.ContinueOnError)
	flags.SetOutput(stderr)
	flags.Usage = func() {
		log.New(stderr, "", 0).Print(usage)
		flags.PrintDefaults()
	}
	flags.StringVar(&opts.check.Jar, "tlc", os.Getenv("TLA2TOOLS_JAR"),
		"path to tla2tools.jar (default $TLA2TOOLS_JAR)")
	flags.StringVar(&opts.check.SpecDir, "spec", "", "keep the generated TLA+ in this directory")
	flags.IntVar(&opts.check.Workers, "workers", 1, "TLC threads; with more than 1 the trace may not be the shortest")
	flags.DurationVar(&opts.timeout, "timeout", defaultTimeout, "give up after this long")

	if len(args) == 0 || args[0] != checkCommand {
		flags.Usage()

		return nil, errUsage
	}

	err := flags.Parse(args[1:])
	if err != nil {
		return nil, fmt.Errorf("%w: %w", errUsage, err)
	}

	if flags.NArg() > 1 {
		flags.Usage()

		return nil, errUsage
	}

	if flags.NArg() == 1 {
		opts.dir = flags.Arg(0)
	}

	if opts.check.Jar == "" {
		return nil, errNoTLC
	}

	return opts, nil
}

// report writes the result of checking the package in dir.
func report(out *strings.Builder, result check.Result, dir string) {
	violation := result.Violation
	if violation == nil {
		fmt.Fprintf(out, "ok    %s: no violations in any of its %d states\n", result.Model, result.States)

		return
	}

	what := string(violation.Kind)
	if violation.Rule != "" {
		what = fmt.Sprintf("%s %s is broken", violation.Kind, violation.Rule)
	}

	fmt.Fprintf(out, "FAIL  %s: %s\n\n", result.Model, what)

	for i, step := range violation.Steps {
		fmt.Fprintf(out, "  %2d. %s   %s\n", i+1, line(step, dir), values(step.Vars))
	}

	switch violation.Kind {
	case check.Invariant: // the steps say it all
	case check.DataRace:
		writeSteps(out, "nothing orders these two", violation.Race, dir)
	case check.Deadlock, check.BadUnlock, check.Panic:
		writeSteps(out, "now stuck or about to run", violation.Pending, dir)
	}

	out.WriteString("\n")
}

func writeSteps(out *strings.Builder, title string, steps []check.Step, dir string) {
	if len(steps) == 0 {
		return
	}

	fmt.Fprintf(out, "\n  %s:\n", title)

	for _, step := range steps {
		fmt.Fprintf(out, "      %s\n", line(step, dir))
	}
}

func line(step check.Step, dir string) string {
	where := fmt.Sprintf("%s:%d", filepath.Base(step.Pos.Filename), step.Pos.Line)
	from := filepath.Dir(step.Pos.Filename)

	abs, err := filepath.Abs(dir)
	if err == nil && from != abs { // in another package
		where = filepath.Base(from) + "/" + where
	}

	return fmt.Sprintf("goroutine %d  %-14s %-28s", step.Goroutine, where, step.Action)
}

func values(vars map[string]string) string {
	out := make([]string, 0, len(vars))
	for _, name := range slices.Sorted(maps.Keys(vars)) {
		out = append(out, name+"="+vars[name])
	}

	return strings.Join(out, " ")
}
