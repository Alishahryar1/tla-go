//go:build !windows

package main

import (
	"os"
	"os/signal"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/Alishahryar1/tla-go/internal/shard"
)

// A check that is told to stop must stop TLC and remove its files. This test does not
// run in parallel, because the signal is for the whole program.
func TestStopsOnSignal(t *testing.T) {
	shard.Select(t)

	temp := t.TempDir()
	endless := writeModule(t, "var x int\n\n//tla:model\nfunc model() { for { x++ } }\n", "")
	t.Setenv("TMPDIR", temp)
	t.Setenv("TLA2TOOLS_JAR", jarPath())

	received := make(chan os.Signal, 1) // so that the signal never ends the test
	signal.Notify(received, syscall.SIGTERM)

	defer signal.Stop(received)

	const untilTLCRuns = 3 * time.Second

	time.AfterFunc(untilTLCRuns, func() {
		err := syscall.Kill(os.Getpid(), syscall.SIGTERM)
		if err != nil {
			t.Error(err)
		}
	})

	var out strings.Builder

	status := run([]string{checkCommand, endless}, &out, &out)
	if status != exitFailed || !strings.Contains(out.String(), "did not finish: terminated") {
		t.Errorf("status %d, output:\n%s", status, out.String())
	}

	left, err := filepath.Glob(filepath.Join(temp, "tla-go-*"))
	if err != nil || len(left) > 0 {
		t.Errorf("left %v, %v", left, err)
	}
}
