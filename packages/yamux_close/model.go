// Package yamux_close models github.com/hashicorp/yamux.
package yamux_close

import (
	"io"

	"github.com/hashicorp/yamux"
)

// conn is a connection on which nothing arrives until the other side hangs up.
type conn struct {
	hungUp <-chan struct{}
	closed chan struct{}
}

func (c *conn) Read([]byte) (int, error) {
	select {
	case <-c.hungUp:
	case <-c.closed:
	}

	return 0, io.EOF
}

func (c *conn) Write(data []byte) (int, error) { return len(data), nil }

func (c *conn) Close() error {
	close(c.closed)

	return nil
}

// Model closes a session while the other side hangs up.
//
// want 6616 states
//
//tla:model
func Model() {
	hungUp := make(chan struct{})

	config := yamux.DefaultConfig()
	config.EnableKeepAlive = false
	config.LogOutput = io.Discard

	session, err := yamux.Client(&conn{hungUp: hungUp, closed: make(chan struct{})}, config)
	if err != nil {
		panic(err)
	}

	go func() { close(hungUp) }()

	if session.Close() != nil || !session.IsClosed() {
		panic("not closed")
	}
}
