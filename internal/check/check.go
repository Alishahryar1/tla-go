// Package check model-checks the //tla:model functions of a Go package.
package check

import (
	"context"
	"errors"
	"fmt"
	"go/token"
	"os"
	"path/filepath"
	"strings"

	"github.com/Alishahryar1/tla-go/internal/tlc"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// Kind says what sort of rule a Violation broke.
type Kind string

const (
	Invariant Kind = "invariant"
	DataRace  Kind = "data race"
	Deadlock  Kind = "deadlock"
	BadUnlock Kind = "unlock of unlocked mutex"
	Panic     Kind = "panic"
)

// Options configures Check.
type Options struct {
	Jar     string // path to tla2tools.jar
	Workers int    // TLC worker threads; 0 means 1, which gives the shortest trace
	SpecDir string // if set, the generated TLA+ is kept here
}

// Result is the outcome of checking one model. A nil Violation means that every
// reachable state of the model was explored and none broke a rule.
type Result struct {
	Model     string
	States    int
	Violation *Violation
}

// Violation is a broken rule and the steps that lead to it.
type Violation struct {
	Kind  Kind
	Rule  string // the invariant's name, for Kind Invariant
	Steps []Step
	// Pending is what each unfinished goroutine was about to do at the end.
	Pending []Step
}

// Step is one step of one goroutine. Goroutine 1 runs the model function.
type Step struct {
	Goroutine int
	Func      string
	Pos       token.Position
	Action    string
	Vars      map[string]string // package variables after the step
}

// Check model-checks every model in the package in dir.
func Check(ctx context.Context, dir string, opts Options) ([]Result, error) {
	pkg, err := translate.Load(dir)
	if err != nil {
		return nil, err
	}
	var results []Result
	for _, model := range pkg.Models {
		spec, err := pkg.Translate(model)
		if err != nil {
			return nil, err
		}
		r, err := run(ctx, model.Name(), spec, opts)
		if err != nil {
			return nil, fmt.Errorf("checking %s: %w", model.Name(), err)
		}
		results = append(results, r)
	}
	return results, nil
}

// ErrRange means that an integer left the range that TLC can represent, so the
// check could not finish.
var ErrRange = errors.New("an integer went outside the range that can be checked (about ±2 billion, and not below zero for unsigned types)")

// ErrPanic means that an invariant or package initialization would panic.
var ErrPanic = errors.New("an invariant or package initialization panics, for example with a nil pointer")

func run(ctx context.Context, model string, spec *translate.Spec, opts Options) (Result, error) {
	var dir string
	var err error
	if opts.SpecDir != "" {
		dir = filepath.Join(opts.SpecDir, model)
		err = os.MkdirAll(dir, 0o755)
	} else {
		dir, err = os.MkdirTemp("", "tla-go-spec-")
		defer os.RemoveAll(dir)
	}
	if err != nil {
		return Result{}, err
	}
	for ext, text := range map[string]string{".tla": spec.TLA, ".cfg": spec.Config} {
		if err := os.WriteFile(filepath.Join(dir, translate.ModuleName+ext), []byte(text), 0o644); err != nil {
			return Result{}, err
		}
	}

	r, err := tlc.Run(ctx, opts.Jar, dir, translate.ModuleName, opts.Workers)
	var failed *tlc.Error
	if errors.As(err, &failed) && (strings.Contains(failed.Output, "Overflow when computing") ||
		strings.Contains(failed.Output, translate.RangeError)) {
		return Result{}, ErrRange
	}
	if errors.As(err, &failed) && strings.Contains(failed.Output, translate.PanicError) {
		return Result{}, ErrPanic
	}
	if err != nil {
		return Result{}, err
	}
	result := Result{Model: model, States: r.States}
	if r.Outcome == tlc.OK {
		return result, nil
	}

	v := &Violation{Steps: steps(spec, r.Trace[1:]), Pending: pending(spec, r.Trace[len(r.Trace)-1])}
	switch {
	case r.Outcome == tlc.Deadlock:
		v.Kind = Deadlock
	case r.Invariant == translate.NoPanic:
		v.Kind = Panic
	case r.Invariant == translate.NoDataRace:
		v.Kind = DataRace
	case r.Invariant == translate.NoBadUnlock:
		v.Kind = BadUnlock
	default:
		v.Kind, v.Rule = Invariant, spec.Invariants[r.Invariant]
	}
	result.Violation = v
	return result, nil
}

// steps describes the steps that led to each of the states.
func steps(spec *translate.Spec, states []tlc.State) []Step {
	var out []Step
	for _, s := range states {
		action := s["action"].([]any)
		num := func(i int) int { return int(action[i].(float64)) }
		p := spec.Points[action[1].(string)]
		text := p.Did(num(2))
		if text == "" { // local code
			continue
		}
		if to := num(3); to > 0 {
			text += fmt.Sprintf(" (to goroutine %d)", to)
		}
		out = append(out, step(spec, s, num(0), p, text))
	}
	return out
}

// pending describes what each unfinished goroutine would do next.
func pending(spec *translate.Spec, last tlc.State) []Step {
	var out []Step
	for g, stack := range last["stacks"].([]any) {
		if frames := stack.([]any); len(frames) > 0 {
			p := spec.Points[frames[len(frames)-1].(map[string]any)["pc"].(string)]
			out = append(out, step(spec, last, g+1, p, p.Text))
		}
	}
	return out
}

func step(spec *translate.Spec, s tlc.State, goroutine int, p translate.Point, action string) Step {
	return Step{Goroutine: goroutine, Func: p.Func, Pos: p.Pos, Action: action, Vars: spec.Vars(s["mem"].([]any))}
}
