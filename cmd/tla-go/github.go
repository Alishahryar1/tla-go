package main

import (
	"errors"
	"fmt"
	"go/token"
	"os"
	"path/filepath"
	"strings"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// GitHub Actions shows lines that start with ::error next to the code that they name.

// repository returns the directory that GitHub takes the names of files from.
func repository() string {
	if root := os.Getenv("GITHUB_WORKSPACE"); root != "" {
		return root
	}

	return "."
}

// annotateViolation returns an annotation for the violation in a result, if there is one.
func annotateViolation(root string, result check.Result) string {
	violation := result.Violation
	if violation == nil {
		return ""
	}

	var steps []check.Step

	switch violation.Kind {
	case check.Invariant:
		steps = violation.Steps[max(0, len(violation.Steps)-1):] // the one that broke it
	case check.DataRace:
		steps = violation.Race
	case check.Deadlock, check.BadUnlock, check.Panic, check.Exit:
		steps = violation.Pending
	}

	var (
		text  strings.Builder
		place token.Position
	)

	text.WriteString(result.Model + ": " + summary(violation))

	for _, step := range steps {
		fmt.Fprintf(&text, "\ngoroutine %d at %s:%d: %s",
			step.Goroutine, filepath.Base(step.Pos.Filename), step.Pos.Line, step.Action)

		if within(root, step.Pos.Filename) != "" {
			place = step.Pos
		}
	}

	return annotation(root, place, text.String())
}

// annotateError returns an annotation for each error that err joins.
func annotateError(root string, err error) string {
	if joined, ok := err.(interface{ Unwrap() []error }); ok {
		var out strings.Builder
		for _, one := range joined.Unwrap() {
			out.WriteString(annotateError(root, one))
		}

		return out.String()
	}

	var place token.Position

	if unsupported, ok := errors.AsType[*translate.UnsupportedError](err); ok {
		place = unsupported.Pos
	}

	if directive, ok := errors.AsType[*translate.DirectiveError](err); ok {
		place = directive.Pos
	}

	return annotation(root, place, err.Error())
}

// annotation returns an error at place, which is left out if it is not in the repository.
func annotation(root string, place token.Position, text string) string {
	where := ""
	if name := within(root, place.Filename); name != "" {
		where = fmt.Sprintf("file=%s,line=%d,", escapeProperty(name), place.Line)
	}

	return fmt.Sprintf("::error %stitle=tla-go::%s\n", where, escape(text))
}

// within returns the name of a file as seen from root, or nothing if it is not in there.
func within(root, file string) string {
	from, err := filepath.Abs(root)
	if err != nil || file == "" {
		return ""
	}

	name, err := filepath.Rel(from, file)
	if err != nil || !filepath.IsLocal(name) {
		return ""
	}

	return filepath.ToSlash(name)
}

// escape does what the runner undoes, see escapeData in @actions/core.
func escape(text string) string {
	return strings.NewReplacer("%", "%25", "\r", "%0D", "\n", "%0A").Replace(text)
}

func escapeProperty(text string) string {
	return strings.NewReplacer(":", "%3A", ",", "%2C").Replace(escape(text))
}
