package tlc

import (
	"bytes"
	"errors"
)

// errStopped reports that TLC was stopped, as it had said why it failed.
var errStopped = errors.New("TLC has failed")

const (
	// asserted is what TLC writes before the line with the message of an Assert that failed.
	// A trace, which can have any text in it, only comes after that.
	asserted = "\nError: The first argument of Assert evaluated to FALSE; the second argument was:"
	// traced is what it writes before a trace, and deadlocked before that of a deadlock.
	traced     = "\nError: The behavior up to this point is:"
	deadlocked = "\nError: Deadlock reached."
	// initial is what it writes before it goes from the initial state to others.
	initial = "\nFinished computing initial states:"
)

// output is what TLC writes, up to why it failed. TLC then prints all states up to there,
// which nobody reads and which can take longer than the rest. If it found a violation, that
// is no failure, and the output is all that TLC writes.
type output struct {
	text     bytes.Buffer
	failed   func() // called once TLC has failed
	code     int    // the exit code that it would end with then
	start    int    // where the message of an Assert starts, once there is one
	violated bool   // whether it found a violation
	begun    func() // called once TLC has read the module, and is nil after that
}

func (o *output) Write(data []byte) (int, error) {
	if o.code != exitOK {
		return len(data), nil
	}

	from := max(o.text.Len()-len(asserted), 0)
	o.text.Write(data)

	if o.begun != nil && bytes.Contains(o.text.Bytes()[from:], []byte(initial)) {
		o.begun()
		o.begun = nil
	}

	if o.violated {
		return len(data), nil
	}

	if o.start == 0 {
		if index := bytes.Index(o.text.Bytes()[from:], []byte(asserted)); index >= 0 {
			o.start = from + index + len(asserted)
		}
	}

	if o.start > 0 {
		o.endAssert()
	} else if index := bytes.Index(o.text.Bytes()[from:], []byte(traced)); index >= 0 {
		o.endBefore(from + index)
	}

	return len(data), nil
}

// endAssert ends the output after the message of an Assert, if that is all there.
func (o *output) endAssert() {
	const lines = 2 // the rest of the first one, and the message

	rest := o.text.Bytes()[o.start:]
	if bytes.Count(rest, []byte("\n")) >= lines {
		first := bytes.IndexByte(rest, '\n') + 1
		o.stop(o.start+first+bytes.IndexByte(rest[first:], '\n')+1, exitAssert)
	}
}

// endBefore ends the output before a trace, unless that is one of a violation.
func (o *output) endBefore(trace int) {
	why := o.text.Bytes()[:trace]

	o.violated = brokenInvariant.Match(why) || bytes.Contains(why, []byte(deadlocked))
	if !o.violated {
		o.stop(trace+1, exitFailed)
	}
}

func (o *output) stop(end, code int) {
	o.text.Truncate(end)
	o.code = code
	o.failed()
}
