package check_test

import (
	"errors"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/tlc"
)

// TestTooLittleMemory checks that a check says so if Java runs out of memory, and what to do.
func TestTooLittleMemory(t *testing.T) {
	shard.Select(t)
	t.Setenv("JDK_JAVA_OPTIONS", "-Xmx32m")

	prog := program{
		name:   "",
		text:   "package p\n\nvar xs []int\n\n//tla:model\nfunc model() { n := 1 << 22; xs = make([]int, n) }\n",
		others: nil,
	}

	_, err := check.Check(t.Context(), prog.write(t), options(t))
	if !errors.Is(err, tlc.ErrMemory) {
		t.Errorf("err = %v, want %v", err, tlc.ErrMemory)
	}
}
