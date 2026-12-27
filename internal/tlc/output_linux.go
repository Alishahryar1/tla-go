package tlc

import (
	"os/exec"
	"runtime"
	"syscall"
)

// outputOf runs java and returns what it writes. Linux kills java when this program is
// killed.
func outputOf(java *exec.Cmd) ([]byte, error) {
	// To Linux, the parent is the thread that starts java. See go.dev/issue/27505.
	runtime.LockOSThread()

	defer runtime.UnlockOSThread()

	java.SysProcAttr = new(syscall.SysProcAttr)
	java.SysProcAttr.Pdeathsig = syscall.SIGKILL

	return combinedOutput(java, func() {})
}
