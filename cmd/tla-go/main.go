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

const usage = `usage: tla-go check [flags] [packages]

Checks every //tla:model function of Go packages against the //tla:invariant
functions of its package. It also looks for data races, deadlocks, panics and
unlocks of unlocked mutexes. The packages are directories (default "."), or
patterns such as ./... for all that have models.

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
	errSpecs = errors.New("-spec is for one package")
	errNoTLC = errors.New("TLC not found. Download tla2tools.jar from " +
		"https://github.com/tlaplus/tlaplus/releases and pass it with -tlc or $TLA2TOOLS_JAR")
)

func main() { os.Exit(run(os.Args[1:], os.Stdout, os.Stderr)) }

func run(args []string, stdout, stderr io.Writer) int {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	context.AfterFunc(ctx, stop) // so that a second signal ends the program at once

	opts, err := parse(ctx, args, stderr)
	if errors.Is(err, errUsage) {
		return exitFailed
	}

	logger := log.New(stderr, "tla-go: ", 0)
	if err != nil {
		logger.Print(err)

		if opts != nil && opts.github {
			_, _ = io.WriteString(stdout, annotateError(repository(), err))
		}

		return exitFailed
	}

	status := exitOK

	for _, dir := range opts.dirs {
		if len(opts.dirs) > 1 {
			_, err = fmt.Fprintf(stdout, "# %s\n", dir)
		}

		found, failure := checkPackage(ctx, dir, opts, stdout)
		status = max(status, found)

		err = errors.Join(failure, err)
		if err != nil {
			logger.Print(err)

			if opts.github {
				_, _ = io.WriteString(stdout, annotateError(repository(), err))
			}

			status = exitFailed
		}

		if ctx.Err() != nil {
			break
		}
	}

	return status
}

// checkPackage checks the package in dir and reports the results. It returns the exit status
// for those, and what could not be checked.
func checkPackage(ctx context.Context, dir string, opts *options, stdout io.Writer) (int, error) {
	ctx, cancel := context.WithTimeout(ctx, opts.timeout)
	defer cancel()

	results, failure := check.Check(ctx, dir, opts.check)

	status := exitOK

	var out strings.Builder

	for _, result := range results {
		report(&out, result, dir)

		if opts.github {
			out.WriteString(annotateViolation(repository(), result))
		}

		if result.Violation != nil {
			status = exitViolation
		}
	}

	_, err := io.WriteString(stdout, out.String())

	return status, errors.Join(failure, err)
}

// options is what the arguments ask for.
type options struct {
	dirs    []string      // of the packages
	timeout time.Duration // for each package
	github  bool          // whether to write annotations for GitHub Actions
	check   check.Options
}

// parse reads the arguments. If they are wrong, it writes why and returns errUsage. If they
// do not name packages to check, it returns the options with an error.
func parse(ctx context.Context, args []string, stderr io.Writer) (*options, error) {
	opts := &options{
		dirs: nil, timeout: 0, github: false,
		check: check.Options{Jar: "", Workers: 0, SpecDir: "", Results: "", EveryOrder: false},
	}

	flags := flag.NewFlagSet("tla-go "+checkCommand, flag.ContinueOnError)
	flags.SetOutput(stderr)
	flags.Usage = func() {
		log.New(stderr, "", 0).Print(usage)
		flags.PrintDefaults()
	}
	flags.StringVar(&opts.check.Jar, "tlc", os.Getenv("TLA2TOOLS_JAR"),
		"path to tla2tools.jar (default $TLA2TOOLS_JAR)")
	flags.StringVar(&opts.check.SpecDir, "spec", "", "keep the generated TLA+ in this directory")
	flags.IntVar(&opts.check.Workers, "workers", 0,
		"how many threads TLC can use, which only matters for large models (default one for each processor)")
	flags.BoolVar(&opts.github, "github", false, "also write what is wrong as annotations for GitHub Actions")
	flags.DurationVar(&opts.timeout, "timeout", defaultTimeout, "give up on a package after this long")

	if len(args) == 0 || args[0] != checkCommand {
		flags.Usage()

		return nil, errUsage
	}

	err := flags.Parse(args[1:])
	if err != nil {
		return nil, fmt.Errorf("%w: %w", errUsage, err)
	}

	if opts.check.Jar == "" {
		return nil, errNoTLC
	}

	args = flags.Args()
	if len(args) == 0 {
		args = []string{"."}
	}

	opts.dirs, err = check.Find(ctx, args)
	if err != nil {
		return opts, fmt.Errorf("%w", err)
	}

	if len(opts.dirs) > 1 && opts.check.SpecDir != "" {
		return nil, errSpecs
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

	fmt.Fprintf(out, "FAIL  %s: %s\n\n", result.Model, summary(violation))

	for i, step := range violation.Steps {
		fmt.Fprintf(out, "  %2d. %s   %s\n", i+1, line(step, dir), values(step.Vars))
	}

	switch violation.Kind {
	case check.Invariant: // the steps say it all
	case check.DataRace:
		writeSteps(out, "nothing orders these two", violation.Race, dir)
	case check.Deadlock, check.BadUnlock, check.Panic, check.Exit:
		writeSteps(out, "now stuck or about to run", violation.Pending, dir)
	}

	out.WriteString("\n")
}

// summary says which rule was broken.
func summary(violation *check.Violation) string {
	if violation.Rule == "" {
		return string(violation.Kind)
	}

	return fmt.Sprintf("%s %s is broken", violation.Kind, violation.Rule)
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
