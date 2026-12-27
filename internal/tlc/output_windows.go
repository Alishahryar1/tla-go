package tlc

import (
	"errors"
	"fmt"
	"math"
	"os/exec"
	"reflect"
	"runtime"

	"golang.org/x/sys/windows"
)

// outputOf runs java and returns what it writes. Java and what it starts are in a job,
// which Windows ends when this program is killed, because that closes its only handle.
func outputOf(java *exec.Cmd) ([]byte, error) {
	job, err := newJob()
	if err != nil {
		return nil, err
	}

	out, err := combinedOutput(java, func() {
		// This fails if java has ended. If it fails for another reason, the check
		// works as well, but java can outlive this program.
		_ = java.Process.WithHandle(func(process uintptr) {
			_ = windows.AssignProcessToJobObject(job, windows.Handle(process))
		})
	})

	return out, errors.Join(err, windows.CloseHandle(job))
}

func newJob() (windows.Handle, error) {
	job, err := windows.CreateJobObject(nil, nil)
	if err != nil {
		return 0, fmt.Errorf("making a job: %w", err)
	}

	info := new(windows.JOBOBJECT_EXTENDED_LIMIT_INFORMATION)
	info.BasicLimitInformation.LimitFlags = windows.JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE

	// The function takes the address as a number, which does not keep info in place.
	var pinner runtime.Pinner

	pinner.Pin(info)
	defer pinner.Unpin()

	size := min(reflect.TypeOf(*info).Size(), math.MaxUint32)

	_, err = windows.SetInformationJobObject(job, windows.JobObjectExtendedLimitInformation,
		reflect.ValueOf(info).Pointer(), uint32(size))
	if err != nil {
		return 0, fmt.Errorf("setting up a job: %w", errors.Join(err, windows.CloseHandle(job)))
	}

	return job, nil
}
