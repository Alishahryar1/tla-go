package check_test

import (
	"fmt"
	"path/filepath"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/tlc"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// Memory only grows, so a trace with all of it in each state would grow with the square
// of the number of steps. TLC once ran out of memory while writing one.
func TestTraceHasOnlyChanges(t *testing.T) {
	shard.Select(t)
	t.Parallel()

	const code = `package p

var kept []byte

//tla:model
func model() {
	for range 100 { kept = make([]byte, 100) }
	panic("done")
}
`

	prog := program{name: "", text: code, others: nil}
	opts := options(t)
	opts.SpecDir = t.TempDir()

	results, err := check.Check(t.Context(), prog.write(t), opts)
	if err != nil {
		t.Fatal(err)
	}

	violation := results[0].Violation
	if violation == nil || violation.Kind != check.Panic {
		t.Fatalf("got %+v, want a panic", violation)
	}

	how := tlc.Options{Jar: opts.Jar, Workers: 1, Results: opts.Results}

	found, err := tlc.Run(t.Context(), filepath.Join(opts.SpecDir, "model"), translate.ModuleName, how)
	if err != nil {
		t.Fatal(err)
	}

	const most = 300_000
	if length := len(fmt.Sprint(found.Trace)); length > most {
		t.Errorf("the trace of %d states has %d characters", len(found.Trace), length)
	}
}
