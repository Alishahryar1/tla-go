// Package tlc runs the TLC model checker.
package tlc

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

// Outcome is what TLC found.
type Outcome int

// What TLC can find.
const (
	Passed    Outcome = iota // every state was explored and no rule was broken
	Invariant                // an invariant was broken
	Deadlock                 // a state has no next state
)

// State is a state of the model: the values of its variables by their names.
type State map[string]Value

// Result is the result of a run that finished.
type Result struct {
	Outcome   Outcome
	Invariant string // the name of the broken invariant
	States    int    // distinct states found
	Trace     []State
}

// Error is a run that failed, so that it says nothing about the model.
type Error struct {
	ExitCode int
	Output   string
}

func (e *Error) Error() string {
	return fmt.Sprintf("TLC failed with exit code %d:\n%s", e.ExitCode, e.Output)
}

// Exit codes, from tlc2.output.EC.ExitStatus.
const (
	exitOK       = 0
	exitDeadlock = 11
	exitSafety   = 12
	exitAssert   = 14
	exitFailed   = 255
)

var (
	brokenInvariant = regexp.MustCompile(`Invariant (\S+) is violated`)
	distinctStates  = regexp.MustCompile(`([0-9,]+) distinct states found`)
	errNoStates     = errors.New("it has no states")
)

// traceFile is where TLC writes the trace, in its directory for states.
const traceFile = "trace.json"

// Run checks module.tla with module.cfg in dir.
func Run(ctx context.Context, jar, dir, module string, workers int) (*Result, error) {
	jar, err := filepath.Abs(jar)
	if err != nil {
		return nil, fmt.Errorf("finding TLC: %w", err)
	}

	meta, err := os.MkdirTemp("", "tla-go-states-")
	if err != nil {
		return nil, fmt.Errorf("making a directory for TLC: %w", err)
	}

	result, err := runIn(ctx, meta, dir, command{jar: jar, module: module, workers: max(workers, 1)})

	return result, errors.Join(err, os.RemoveAll(meta))
}

// command is a call of TLC.
type command struct {
	jar, module string
	workers     int
}

// arguments returns the arguments for java. TLC keeps its own files in meta.
func (c command) arguments(meta string) []string {
	return []string{
		// Loops in invariants are recursive. This stack is enough for the 1000 iterations that
		// they may have, however large the frames are that Java makes for them.
		"-Xss128m", "-XX:+UseParallelGC", "-Djava.io.tmpdir=" + meta,
		// The second one is for Java 18 and later. Before that, the first sets both.
		"-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8",
		// TLC prints each state of a trace, even though the trace is read from a file.
		// If it has to break the lines, that takes quadratic time.
		"-Dtlc2.value.Values.width=" + strconv.Itoa(math.MaxInt32),
		"-cp", c.jar, "tlc2.TLC",
		"-workers", strconv.Itoa(c.workers), "-metadir", meta, "-noGenerateSpecTE",
		// Which function TLC calculates fingerprints with. By default, that is a random one.
		"-fp", "0",
		"-dumpTrace", "json", filepath.Join(meta, traceFile),
		"-config", c.module + ".cfg", c.module + ".tla",
	}
}

func runIn(ctx context.Context, meta, dir string, cmd command) (*Result, error) {
	ctx, stop := context.WithCancelCause(ctx)
	defer stop(nil)

	java := exec.CommandContext(ctx, "java")
	java.Args = append(java.Args, cmd.arguments(meta)...)
	java.Dir = dir

	out := new(output)
	out.failed = func() { stop(errStopped) }
	java.Stdout, java.Stderr = out, out

	err := runWithUs(java)

	if errors.Is(context.Cause(ctx), errStopped) {
		return nil, &Error{out.code, out.text.String()}
	}

	if ctx.Err() != nil {
		return nil, fmt.Errorf("TLC did not finish: %w", context.Cause(ctx))
	}

	if _, failed := errors.AsType[*exec.ExitError](err); err != nil && !failed {
		return nil, fmt.Errorf("running TLC: %w", err)
	}

	text, code := out.text.String(), java.ProcessState.ExitCode()

	result, ok := parse(text, code)
	if !ok {
		return nil, &Error{code, text}
	}

	if result.Outcome == Passed {
		return result, nil
	}

	result.Trace, err = readTrace(meta)
	if err != nil {
		return nil, fmt.Errorf("reading TLC's trace: %w", err)
	}

	return result, nil
}

// run is like the method of cmd, but calls started once it runs.
func run(cmd *exec.Cmd, started func()) error {
	err := cmd.Start()
	if err != nil {
		return fmt.Errorf("starting it: %w", err)
	}

	started()

	err = cmd.Wait()
	if err != nil {
		return fmt.Errorf("waiting for it: %w", err)
	}

	return nil
}

// parse returns what TLC found, or false if it failed.
func parse(output string, code int) (*Result, bool) {
	result := new(Result)

	if all := distinctStates.FindAllStringSubmatch(output, -1); all != nil {
		states, err := strconv.Atoi(strings.ReplaceAll(all[len(all)-1][1], ",", ""))
		if err != nil {
			return nil, false
		}

		result.States = states
	}

	switch code {
	case exitOK:
		return result, true
	case exitDeadlock:
		result.Outcome = Deadlock

		return result, true
	case exitSafety:
		match := brokenInvariant.FindStringSubmatch(output)
		if match == nil {
			return nil, false
		}

		result.Outcome, result.Invariant = Invariant, match[1]

		return result, true
	default:
		return nil, false
	}
}

// readTrace reads the trace that TLC wrote in the directory meta.
func readTrace(meta string) ([]State, error) {
	data, err := os.ReadFile(filepath.Join(filepath.Clean(meta), traceFile))
	if err != nil {
		return nil, fmt.Errorf("TLC wrote none: %w", err)
	}

	var doc struct {
		Counterexample struct {
			State [][2]json.RawMessage `json:"state"` // number and variables
		} `json:"counterexample"`
	}

	err = json.Unmarshal(data, &doc)
	if err != nil {
		return nil, fmt.Errorf("parsing it: %w", err)
	}

	pairs := doc.Counterexample.State
	if len(pairs) == 0 {
		return nil, errNoStates
	}

	states := make([]State, len(pairs))

	for index, pair := range pairs {
		var decoded map[string]any

		err := json.Unmarshal(pair[1], &decoded)
		if err != nil {
			return nil, fmt.Errorf("parsing state %d: %w", index+1, err)
		}

		states[index] = make(State, len(decoded))
		for name, value := range decoded {
			states[index][name] = NewValue(value)
		}
	}

	return states, nil
}
