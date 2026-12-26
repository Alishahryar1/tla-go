// Package tlc runs the TLC model checker.
package tlc

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

// Outcome is what TLC found.
type Outcome int

const (
	OK        Outcome = iota // every state was explored and no rule was broken
	Invariant                // an invariant was broken
	Deadlock                 // a state has no next state
)

// State is a state of the model: its variables, decoded from JSON.
type State map[string]any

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
)

var (
	brokenInvariant = regexp.MustCompile(`Invariant (\S+) is violated`)
	distinctStates  = regexp.MustCompile(`([0-9,]+) distinct states found`)
)

// Run checks module.tla with module.cfg in dir.
func Run(ctx context.Context, jar, dir, module string, workers int) (*Result, error) {
	if workers < 1 {
		workers = 1
	}
	jar, err := filepath.Abs(jar)
	if err != nil {
		return nil, err
	}
	meta, err := os.MkdirTemp("", "tla-go-states-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(meta)
	trace := filepath.Join(meta, "trace.json")

	// Loops in invariants are recursive. This stack is enough for about 1000
	// iterations, and an endless loop still fails within seconds.
	cmd := exec.CommandContext(ctx, "java", "-Xss8m", "-XX:+UseParallelGC", "-Djava.io.tmpdir="+meta, "-cp", jar, "tlc2.TLC",
		"-workers", strconv.Itoa(workers), "-metadir", meta, "-noGenerateSpecTE",
		"-dumpTrace", "json", trace, "-config", module+".cfg", module+".tla")
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if ctx.Err() != nil {
		return nil, fmt.Errorf("TLC did not finish: %w", ctx.Err())
	}
	var exit *exec.ExitError
	if err != nil && !errors.As(err, &exit) {
		return nil, fmt.Errorf("running TLC: %w", err)
	}

	output, code := string(out), cmd.ProcessState.ExitCode()
	r := &Result{}
	if all := distinctStates.FindAllStringSubmatch(output, -1); all != nil {
		r.States, _ = strconv.Atoi(strings.ReplaceAll(all[len(all)-1][1], ",", ""))
	}
	switch code {
	case exitOK:
		return r, nil
	case exitDeadlock:
		r.Outcome = Deadlock
	case exitSafety:
		m := brokenInvariant.FindStringSubmatch(output)
		if m == nil {
			return nil, &Error{code, output}
		}
		r.Outcome, r.Invariant = Invariant, m[1]
	default:
		return nil, &Error{code, output}
	}
	if r.Trace, err = readTrace(trace); err != nil {
		return nil, fmt.Errorf("reading TLC's trace: %w", err)
	}
	return r, nil
}

func readTrace(file string) ([]State, error) {
	data, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	var doc struct {
		Counterexample struct {
			State [][2]json.RawMessage // number and variables
		}
	}
	if err := json.Unmarshal(data, &doc); err != nil {
		return nil, err
	}
	var states []State
	for _, pair := range doc.Counterexample.State {
		var s State
		if err := json.Unmarshal(pair[1], &s); err != nil {
			return nil, err
		}
		states = append(states, s)
	}
	if len(states) == 0 {
		return nil, errors.New("it has no states")
	}
	return states, nil
}
