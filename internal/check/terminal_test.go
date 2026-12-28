package check_test

import (
	"errors"
	"testing"

	"github.com/Alishahryar1/tla-go/internal/check"
	"github.com/Alishahryar1/tla-go/internal/shard"
	"github.com/Alishahryar1/tla-go/internal/translate"
)

// TestTerminal checks that programs run without a terminal, on Linux. They ask the system
// about it, often with functions in assembly that jump to those of package syscall.
func TestTerminal(t *testing.T) {
	shard.Select(t)
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")

	const header = `package p

import (
	"os"
	"syscall"
	"unsafe"
)

var _ = os.Stdin

func jumps(trap, a1, a2, a3 uintptr) (r1, r2 uintptr, err syscall.Errno)

func ask(file, request uintptr) error {
	var size [4]uint16
	if _, _, err := jumps(syscall.SYS_IOCTL, file, request, uintptr(unsafe.Pointer(&size))); err != 0 { return err }
	return nil
}

//tla:model
`

	const assembly = `#include "textflag.h"

TEXT ·jumps(SB),NOSPLIT,$0-56
	JMP	syscall·Syscall(SB)
`

	for _, test := range []struct {
		name, model string
		unsupported bool
	}{
		{"standard files", `for _, file := range []*os.File{os.Stdin, os.Stdout, os.Stderr} {
			for _, request := range []uintptr{syscall.TCGETS, syscall.TIOCGWINSZ} {
				err := ask(file.Fd(), request)
				if err != syscall.ENOTTY || err.Error() != "inappropriate ioctl for device" { panic("terminal") }
			}
		}`, false},
		{"another file", "ask(3, syscall.TCGETS)", true},
		{"another request", "ask(1, syscall.TCSETS)", true},
		{"an address", "var x int; if uintptr(unsafe.Pointer(&x))%8 == 0 { return }", true},
		{"a nil pointer", "var x *int; if unsafe.Pointer(x) != nil || unsafe.Pointer(new(int)) == nil { panic(1) }", false},
	} {
		prog := program{
			name:   "",
			text:   header + "func model() {\n" + test.model + "\n}\n",
			others: map[string]string{"p.s": assembly},
		}

		results, err := check.Check(t.Context(), prog.write(t), options(t))

		_, unsupported := errors.AsType[*translate.UnsupportedError](err)
		if unsupported != test.unsupported || !unsupported && (err != nil || results[0].Violation != nil) {
			t.Errorf("%s: got %v and %v, want an error for what is not supported: %t",
				test.name, results, err, test.unsupported)
		}
	}
}
