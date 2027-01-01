package tlc

import (
	"bytes"
	"cmp"
	"compress/gzip"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
)

// TLC says the same each time that it gets the same. So what it says can be stored under a
// fingerprint of all that it depends on, like the results of tests by the go command. That is
// what TLC says and not what this package makes of it, which can change.

// answer is what TLC says.
type answer struct {
	Code   int    `json:"code"` // its exit code
	Output string `json:"output"`
	Trace  []byte `json:"trace"` // the file that it writes if it finds a violation
}

// lasts reports whether TLC would say the same on any computer. It fails with the same code if
// it cannot calculate something as if it runs out of memory, so such an answer does not count.
func (a *answer) lasts() bool {
	return slices.Contains([]int{exitOK, exitDeadlock, exitSafety, exitAssert}, a.Code)
}

// answerIn returns what the command says in dir. That is a stored answer if there is one.
func (c command) answerIn(ctx context.Context, dir string, begun func()) (*answer, error) {
	if c.results == "" {
		return c.ask(ctx, dir, begun)
	}

	name, err := c.fingerprint(ctx, dir)
	if err != nil {
		return nil, fmt.Errorf("finding a stored result: %w", err)
	}

	file := filepath.Join(c.results, name)

	stored, err := load(file)
	if err == nil {
		return stored, nil
	}

	// If there is one that cannot be read, such as half of it, a new one replaces it.
	said, err := c.ask(ctx, dir, begun)
	if err != nil || !said.lasts() {
		return said, err
	}

	err = said.store(file)
	if err != nil {
		return nil, fmt.Errorf("storing a result: %w", err)
	}

	return said, nil
}

// fingerprint returns text that differs if anything does that the answer in dir depends on.
func (c command) fingerprint(ctx context.Context, dir string) (string, error) {
	java, err := javaVersion(ctx)
	if err != nil {
		return "", err
	}

	jar, err := os.ReadFile(c.jar)
	if err != nil {
		return "", fmt.Errorf("reading TLC: %w", err)
	}

	sum := sha256.New()

	// The names of the files that differ each time are not part of it.
	err = json.NewEncoder(sum).Encode([]any{java, sha256.Sum256(jar), command{"", c.module, "", c.workers}.arguments("")})
	if err != nil {
		return "", fmt.Errorf("writing the arguments: %w", err)
	}

	err = addModules(sum, dir)
	if err != nil {
		return "", err
	}

	return hex.EncodeToString(sum.Sum(nil)), nil
}

// addModules writes all files in dir that TLC can read.
func addModules(out io.Writer, dir string) error {
	files, err := os.ReadDir(dir)
	if err != nil {
		return fmt.Errorf("listing the modules: %w", err)
	}

	for _, file := range files {
		if !slices.Contains([]string{".tla", ".cfg"}, filepath.Ext(file.Name())) {
			continue
		}

		text, err := os.ReadFile(filepath.Join(filepath.Clean(dir), file.Name()))
		if err != nil {
			return fmt.Errorf("reading a module: %w", err)
		}

		_, err = fmt.Fprintf(out, "%q %d\n%s", file.Name(), len(text), text)
		if err != nil {
			return fmt.Errorf("writing a module: %w", err)
		}
	}

	return nil
}

// javaVersion returns what java says about itself, which includes options in the environment.
func javaVersion(ctx context.Context) (string, error) {
	text, err := exec.CommandContext(ctx, "java", "-version").CombinedOutput()
	if err != nil {
		return "", fmt.Errorf("finding the version of java: %w", err)
	}

	return string(text), nil
}

// load returns the answer in file.
func load(file string) (*answer, error) {
	zipped, err := os.ReadFile(filepath.Clean(file))
	if err != nil {
		return nil, fmt.Errorf("reading it: %w", err)
	}

	unzipped, err := gzip.NewReader(bytes.NewReader(zipped))
	if err != nil {
		return nil, fmt.Errorf("unzipping it: %w", err)
	}

	data, err := io.ReadAll(unzipped) // up to the checksum at the end
	if err != nil {
		return nil, fmt.Errorf("unzipping it: %w", err)
	}

	stored := new(answer)

	err = json.Unmarshal(data, stored)
	if err != nil {
		return nil, fmt.Errorf("parsing it: %w", err)
	}

	return stored, nil
}

// store writes the answer to file, which others only see once it is whole.
func (a *answer) store(file string) error {
	const ownDir = 0o750

	err := os.MkdirAll(filepath.Dir(file), ownDir)
	if err != nil {
		return fmt.Errorf("making a directory: %w", err)
	}

	out, err := os.CreateTemp(filepath.Dir(file), "new-")
	if err != nil {
		return fmt.Errorf("making a file: %w", err)
	}

	zipped := gzip.NewWriter(out)

	err = cmp.Or(json.NewEncoder(zipped).Encode(a), zipped.Close(), out.Close())
	if err == nil {
		err = os.Rename(out.Name(), file)
	}

	if err != nil {
		return errors.Join(fmt.Errorf("writing it: %w", err), os.Remove(out.Name()))
	}

	return nil
}
