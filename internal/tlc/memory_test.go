package tlc_test

import (
	"errors"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// TestTraceWithoutMemory checks the reason if Java had enough memory to find a violation, but not
// to write its trace.
func TestTraceWithoutMemory(t *testing.T) {
	t.Parallel()

	const (
		code   = 12
		output = "Error: Invariant Fine is violated.\nError: Evaluating postcondition _JsonTrace failed.\n"
	)

	_, err := tlc.ResultOf(code, output+"Java heap space\n", nil)
	if !errors.Is(err, tlc.ErrMemory) {
		t.Errorf("err = %v, want %v", err, tlc.ErrMemory)
	}

	_, err = tlc.ResultOf(code, output, nil)
	if err == nil || errors.Is(err, tlc.ErrMemory) {
		t.Errorf("err = %v, want another one without a trace", err)
	}
}
