package tlc

import (
	"bytes"
	"errors"
)

// errAsserted reports that an Assert of the module failed.
var errAsserted = errors.New("an Assert failed")

// asserted is what TLC writes before the line with the message of an Assert that failed.
// A trace, which can have any text in it, only comes after that.
const asserted = "\nError: The first argument of Assert evaluated to FALSE; the second argument was:"

// output is what TLC writes, up to the message of an Assert that failed. TLC then prints
// all states up to there, which nobody reads and which can take longer than the rest.
type output struct {
	text   bytes.Buffer
	failed func() // called once an Assert has failed
	start  int    // where the message starts, once there is one
	done   bool
}

func (o *output) Write(data []byte) (int, error) {
	if o.done {
		return len(data), nil
	}

	before := o.text.Len()
	o.text.Write(data)

	if o.start == 0 {
		from := max(before-len(asserted), 0)

		index := bytes.Index(o.text.Bytes()[from:], []byte(asserted))
		if index < 0 {
			return len(data), nil
		}

		o.start = from + index + len(asserted)
	}

	const lines = 2 // the rest of the first one, and the message

	rest := o.text.Bytes()[o.start:]
	if bytes.Count(rest, []byte("\n")) >= lines {
		first := bytes.IndexByte(rest, '\n') + 1
		o.text.Truncate(o.start + first + bytes.IndexByte(rest[first:], '\n') + 1)

		o.done = true
		o.failed()
	}

	return len(data), nil
}
