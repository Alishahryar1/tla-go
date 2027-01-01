//go:build linux || windows

package tlc_test

import (
	"context"
	"errors"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
	"testing/fstest"
	"time"

	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// The test runs its own program again under the name java: first as a program that runs
// TLC, and that one then runs it as TLC. This variable tells them which one they are.
const roleVar = "TLA_GO_TEST_ROLE"

// beats is a file that the pretended TLC adds to for as long as it runs.
const beats = "beats"

const pause = 10 * time.Millisecond

func TestMain(m *testing.M) {
	switch os.Getenv(roleVar) {
	case "parent":
		err := os.Setenv(roleVar, "tlc")
		if err == nil {
			_, err = tlc.Run(context.Background(), ".", "Model", tlc.Options{Jar: "none.jar", Workers: 1, Results: ""})
		}

		panic(err)
	case "tlc":
		beat()
	default:
		os.Exit(m.Run())
	}
}

// beat ends by itself after a while, in case the test fails.
func beat() {
	const most = 3000

	for range most {
		file, err := os.OpenFile(beats, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o600)
		if err != nil {
			panic(err)
		}

		_, err = file.WriteString(".")

		err = errors.Join(err, file.Close())
		if err != nil {
			panic(err)
		}

		time.Sleep(pause)
	}
}

// A program that is killed cannot stop TLC any more, which would then run on for as
// long as the model takes.
func TestStopsWithItsParent(t *testing.T) {
	t.Parallel()

	java := pretendJava(t)
	dir := filepath.Dir(java)

	parent := exec.CommandContext(t.Context(), "java")
	parent.Path, parent.Err = java, nil // not the real one, which may be missing
	parent.Dir = dir
	parent.Env = append(os.Environ(), roleVar+"=parent", "PATH="+dir, "TMPDIR="+dir, "TMP="+dir)

	err := parent.Start()
	if err != nil {
		t.Fatal(err)
	}

	waitFor(t, "TLC to start", func() bool { return countBeats(t, dir) > 0 })

	err = parent.Process.Kill()
	if err != nil {
		t.Fatal(err)
	}

	err = parent.Wait()
	if err == nil {
		t.Fatal("the parent was not killed")
	}

	waitFor(t, "TLC to stop", func() bool {
		const several = 50

		before := countBeats(t, dir)

		time.Sleep(several * pause)

		return countBeats(t, dir) == before
	})
}

// pretendJava copies this program to a new directory as java. It returns its path.
func pretendJava(t *testing.T) string {
	t.Helper()

	self, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}

	program, err := fs.ReadFile(os.DirFS(filepath.Dir(self)), filepath.Base(self))
	if err != nil {
		t.Fatal(err)
	}

	name := "java"
	if runtime.GOOS == "windows" {
		name += ".exe"
	}

	dir := t.TempDir()

	file := new(fstest.MapFile)
	file.Data, file.Mode = program, 0o700

	err = os.CopyFS(dir, fstest.MapFS{name: file})
	if err != nil {
		t.Fatal(err)
	}

	return filepath.Join(dir, name)
}

func countBeats(t *testing.T, dir string) int64 {
	t.Helper()

	info, err := os.Stat(filepath.Join(dir, beats))
	if errors.Is(err, fs.ErrNotExist) {
		return 0
	}

	if err != nil {
		t.Fatal(err)
	}

	return info.Size()
}

func waitFor(t *testing.T, what string, happened func() bool) {
	t.Helper()

	const patience = 10 * time.Second

	for start := time.Now(); !happened(); time.Sleep(pause) {
		if time.Since(start) > patience {
			t.Fatalf("waited too long for %s", what)
		}
	}
}
