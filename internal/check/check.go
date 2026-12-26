// Package check model-checks the //tla:model functions of a Go package.
package check

import (
	"context"
	"errors"
	"fmt"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"slices"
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
		spec, err := pkg.Translate(model, false)
		if err != nil {
			return nil, err
		}
		r, err := run(ctx, model.Name(), spec, opts)
		if errors.Is(err, ErrRange) && !spec.Wide {
			if spec, err = pkg.Translate(model, true); err != nil {
				return nil, err
			}
			r, err = run(ctx, model.Name(), spec, opts)
		}
		if err != nil {
			return nil, fmt.Errorf("checking %s: %w", model.Name(), err)
		}
		results = append(results, r)
	}
	return results, nil
}

// ErrRange means that a duration left the range that a model can represent, so
// the check could not finish. Integers have the same range as in Go.
var ErrRange = errors.New("a time.Duration went outside the range that can be checked (about 68 years)")

// ErrPanic means that an invariant would panic.
var ErrPanic = errors.New("an invariant panics, for example with a nil pointer")

// ErrFormat means that the program formats a value whose text is not known.
var ErrFormat = errors.New("a value that is formatted with %v, %s or %T is not supported there (for %v and %s, an interface can hold numbers, strings, booleans and types with an Error or String method)")

// ErrEndless means that a loop in an invariant went on for too long.
var ErrEndless = errors.New("a loop in an invariant never ends, or takes too many iterations to check (the limit is about 1000)")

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
	if errors.As(err, &failed) && strings.Contains(failed.Output, translate.FormatError) {
		return Result{}, ErrFormat
	}
	if errors.As(err, &failed) && strings.Contains(failed.Output, "StackOverflowError") {
		return Result{}, ErrEndless
	}
	if err != nil {
		return Result{}, err
	}
	result := Result{Model: model, States: r.States}
	if r.Outcome == tlc.OK {
		return result, nil
	}

	v := explain(spec, r.Trace)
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

// newPanic returns the panic that unwinds the stack after a step but did not
// before it: where it happened and its value.
func newPanic(before, after any) []any {
	panics := func(stack any) (out [][]any) {
		for _, f := range stack.([]any) {
			if p, _ := f.(map[string]any)["panic"].([]any); len(p) > 0 {
				out = append(out, p)
			}
		}
		return out
	}
	old := panics(before)
	for _, p := range panics(after) {
		if !slices.ContainsFunc(old, func(q []any) bool { return reflect.DeepEqual(p[:2], q[:2]) || p[0] == q[2] }) {
			return p
		}
	}
	return nil
}

// explain describes the steps of a trace and what was about to happen after it.
//
// Some code has no position in the package: the replacements of standard
// packages and what the compiler generates. Its steps are shown at the call
// that led there.
func explain(spec *translate.Spec, trace []tlc.State) *Violation {
	stacks := func(s tlc.State) []any { return s["stacks"].([]any) }
	frame := func(f any) translate.Point { return spec.Points[f.(map[string]any)["pc"].(string)] }
	initializing := func(s tlc.State) bool {
		first := stacks(s)[0].([]any)
		return len(first) > 0 && first[0].(map[string]any)["pc"] == spec.Begin
	}
	last := trace[len(trace)-1]
	latest := map[int]token.Position{} // of each goroutine, at first where it was started
	position := func(g int, stack any) token.Position {
		frames := stack.([]any)
		for i := len(frames) - 1; i >= 0; i-- {
			if p := frame(frames[i]); p.Pos.IsValid() {
				return p.Pos
			}
		}
		return latest[g]
	}
	step := func(g int, p translate.Point, pos token.Position, action string, s tlc.State) Step {
		return Step{Goroutine: g, Func: p.Func, Pos: pos, Action: action, Vars: spec.Vars(s["mem"].([]any))}
	}

	v := &Violation{}
	for i, s := range trace[1:] {
		before := trace[i]
		action := s["action"].([]any)
		num := func(i int) int { return int(action[i].(float64)) }
		g, p := num(0), spec.Points[action[1].(string)]
		pos := position(g, stacks(before)[g-1])
		latest[g] = pos
		if n := len(stacks(s)); n > len(stacks(before)) {
			latest[n] = pos
		}
		if initializing(before) && !initializing(last) && action[1] != spec.Begin {
			continue
		}
		if text := p.Did(action[2], s["mem"].([]any)); text != "" {
			if to := num(3); to > 0 {
				text += fmt.Sprintf(" (to goroutine %d)", to)
			}
			v.Steps = append(v.Steps, step(g, p, pos, text, s))
		}
		// The step may have gone on to code that panics.
		if panicked := newPanic(stacks(before)[g-1], stacks(s)[g-1]); panicked != nil {
			at := spec.Points[panicked[0].(string)]
			if !at.Pos.IsValid() {
				at.Pos = pos
			}
			text := at.Next(map[string]any{"val": panicked[1]}, s["mem"].([]any))
			v.Steps = append(v.Steps, step(g, at, at.Pos, text, s))
		}
	}
	for i, stack := range stacks(last) {
		if frames := stack.([]any); len(frames) > 0 {
			top := frames[len(frames)-1]
			p := frame(top)
			if p.Idle {
				continue
			}
			v.Pending = append(v.Pending, step(i+1, p, position(i+1, stack), p.Next(top.(map[string]any), last["mem"].([]any)), last))
		}
	}
	return v
}
