//go:build !linux && !windows

package tlc

import "os/exec"

// runWithUs runs java. There is no way to have java stopped
// when this program is killed.
func runWithUs(java *exec.Cmd) error { return run(java, func() {}) }
