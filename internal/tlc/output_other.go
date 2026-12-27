//go:build !linux && !windows

package tlc

import "os/exec"

// outputOf runs java and returns what it writes. There is no way to have java stopped
// when this program is killed.
func outputOf(java *exec.Cmd) ([]byte, error) { return combinedOutput(java, func() {}) }
