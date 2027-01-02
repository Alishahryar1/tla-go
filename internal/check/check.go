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

	"golang.org/x/tools/go/ssa"

	"github.com/Alishahryar1/tla-go/internal/tlc"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// Kind says what sort of rule a Violation broke.
type Kind string

// What a model can break. All but the invariants are rules for every Go program.
const (
	Invariant Kind = "invariant"
	DataRace  Kind = "data race"
	Deadlock  Kind = "deadlock"
	BadUnlock Kind = "unlock of unlocked mutex"
	Panic     Kind = "panic"
	Exit      Kind = "exit with an error"
)

// Options configures Check.
type Options struct {
	Jar     string // path to tla2tools.jar
	Workers int    // how many threads TLC can use; 0 means one for each processor
	SpecDir string // if set, the generated TLA+ is kept here
	Results string // if set, a directory where TLC's results are kept, see tlc.Options
	// EveryOrder tries every order of the steps, see translate.Options.
	EveryOrder bool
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
	// Race has the two accesses of a data race. If one came first, it is the first.
	Race []Step
}

// Step is one step of one goroutine. Goroutine 1 runs the model function.
type Step struct {
	Goroutine int
	Func      string
	Pos       token.Position
	Action    string
	Vars      map[string]string // package variables after the step
}

var (
	// ErrRange means that a duration left the range that a model can represent, so
	// that TLC could not go on.
	ErrRange = errors.New("a time.Duration went outside the range that can be checked (about 68 years)")

	// ErrPanic means that an invariant panics.
	ErrPanic = errors.New("an invariant panics, for example with a nil pointer")

	// ErrWrite means that an invariant changes memory that it did not make.
	ErrWrite = errors.New("an invariant changes something other than its own variables")

	// ErrFormat means that how fmt formats a value is not known.
	ErrFormat = errors.New("a value that is formatted with %v, %#v, %s or %T is not supported there " +
		"(for %v and %s, an interface can hold numbers, strings, booleans and types with an Error or String method)")

	// ErrFloat means that the result of something depends on the processor, or has no model.
	ErrFloat = errors.New("a floating-point number does not fit the integer type that it is converted to, " +
		"or NaN or -0 is the key of a map")

	// ErrEndless means that a loop in an invariant went on for too long.
	ErrEndless = errors.New("a loop in an invariant never ends, or takes too many iterations to check " +
		"(the limit is 1000)")
)

// Find returns the directories of the packages that args name, which can also be patterns
// such as ./... for all packages that have models.
func Find(ctx context.Context, args []string) ([]string, error) {
	dirs, err := translate.Find(ctx, args)
	if err != nil {
		return nil, fmt.Errorf("looking for models: %w", err)
	}

	return dirs, nil
}

// Check model-checks every model in the package in dir. If some cannot be checked, it also
// returns the results of the others.
func Check(ctx context.Context, dir string, opts Options) ([]Result, error) {
	pkg, err := translate.Load(ctx, dir)
	if err != nil {
		return nil, fmt.Errorf("loading the package: %w", err)
	}

	var errs []error

	results := make([]Result, 0, len(pkg.Models))

	for _, model := range pkg.Models {
		result, err := checkModel(ctx, pkg, model, opts)
		if err != nil {
			errs = append(errs, fmt.Errorf("checking %s: %w", model.Name(), err))
		} else {
			results = append(results, result)
		}

		if ctx.Err() != nil {
			break
		}
	}

	return results, errors.Join(errs...)
}

// checkModel checks a model with small integers and few steps if that is possible, since
// TLC is faster with those.
func checkModel(ctx context.Context, pkg *translate.Package, model *ssa.Function, opts Options) (Result, error) {
	const steps = 500 // most models have less than half of that

	how := translate.Options{
		Wide: false, Steps: steps, Around: nil, Others: nil, Ran: nil, Known: nil,
		Unset: map[string]translate.UnsupportedError{}, Limits: nil, EveryOrder: opts.EveryOrder,
	}

	for {
		spec, err := pkg.Translate(ctx, model, how)
		if err != nil {
			return Result{}, fmt.Errorf("translating it: %w", err)
		}

		result, err := run(ctx, model.Name(), spec, opts)

		far, isFar := errors.AsType[*translate.FarError](err)
		unset, isUnset := errors.AsType[*translate.UnsetError](err)
		late, isLate := errors.AsType[*translate.LimitError](err)

		switch {
		case isFar:
			how.GoOn(far)
		case isUnset:
			for _, name := range unset.Vars {
				how.Unset[name] = unset.Why
			}
		case isLate:
			how.Limits = append(how.Limits, late.Limit)
		case errors.Is(err, ErrRange) && !spec.Wide:
			how.Wide = true
		default:
			return result, err
		}
	}
}

// run runs TLC on spec.
func run(ctx context.Context, model string, spec *translate.Spec, opts Options) (Result, error) {
	if opts.SpecDir != "" {
		return runIn(ctx, filepath.Join(opts.SpecDir, model), model, spec, opts)
	}

	dir, err := os.MkdirTemp("", "tla-go-spec-")
	if err != nil {
		return Result{}, fmt.Errorf("making a directory for the module: %w", err)
	}

	result, err := runIn(ctx, dir, model, spec, opts)

	return result, errors.Join(err, os.RemoveAll(dir))
}

// runIn runs TLC on spec, which it writes to dir.
func runIn(ctx context.Context, dir, model string, spec *translate.Spec, opts Options) (Result, error) {
	err := write(dir, spec)
	if err != nil {
		return Result{}, fmt.Errorf("writing the module: %w", err)
	}

	how := tlc.Options{Jar: opts.Jar, Workers: opts.Workers, Results: opts.Results}

	found, err := tlc.Run(ctx, dir, translate.ModuleName, how)
	if err != nil {
		return Result{}, reason(spec, err)
	}

	result := Result{Model: model, States: found.States, Violation: nil}
	if found.Outcome != tlc.Passed {
		result.Violation = explain(spec, found)
	}

	return result, nil
}

func write(dir string, spec *translate.Spec) error {
	const ownDir, ownFile = 0o750, 0o600

	err := os.MkdirAll(dir, ownDir)
	if err != nil {
		return fmt.Errorf("making a directory: %w", err)
	}

	module := filepath.Join(dir, translate.ModuleName)

	return errors.Join(
		os.WriteFile(module+".tla", []byte(spec.TLA), ownFile),
		os.WriteFile(module+".cfg", []byte(spec.Config), ownFile),
	)
}

// reason returns what the Go code did if that is why TLC failed.
func reason(spec *translate.Spec, err error) error {
	failed, ok := errors.AsType[*tlc.Error](err)
	if !ok {
		return fmt.Errorf("checking the module: %w", err)
	}

	stop := spec.Reached(failed.Output)
	if stop != nil {
		return fmt.Errorf("the program gets to code that cannot be checked: %w", stop)
	}

	for _, known := range []struct {
		text string
		err  error
	}{
		{"Overflow when computing", ErrRange},
		{translate.RangeError, ErrRange},
		{translate.PanicError, ErrPanic},
		{translate.WriteError, ErrWrite},
		{translate.FormatError, ErrFormat},
		{translate.FloatError, ErrFloat},
		{translate.LoopError, ErrEndless},
		{"StackOverflowError", ErrEndless},
		{tlc.NoMemory, tlc.ErrMemory},
		{"Java ran out of memory", tlc.ErrMemory},
	} {
		if strings.Contains(failed.Output, known.text) {
			return known.err
		}
	}

	return fmt.Errorf("checking the module: %w", err)
}
