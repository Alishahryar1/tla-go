# tla-go

Finds concurrency bugs in Go code by translating it to
[TLA+](https://github.com/tlaplus/tlaplus) and checking every interleaving of
its goroutines with the TLC model checker.

Mark a scenario and a rule in your package:

```go
type Account struct {
	mu      sync.Mutex
	balance int
}

func (a *Account) Withdraw(n int) bool { /* ... */ }

var acct = &Account{balance: 100}

//tla:model
func threeWithdrawals() {
	for range 3 {
		go acct.Withdraw(60)
	}
}

//tla:invariant
func nonNegative() bool { return acct.balance >= 0 }
```

Install it (it also needs Java and
[tla2tools.jar](https://github.com/tlaplus/tlaplus/releases) v1.8.0):

```shell
go install github.com/Alishahryar1/tla-go/cmd/tla-go@latest
```

Then run it:

```shell
tla-go check -tlc path/to/tla2tools.jar ./your/package
```

It prints the steps that break the rule, and also reports data races, deadlocks,
panics (such as a send on a closed channel) and unlocks of unlocked mutexes. A
goroutine that is stuck forever counts as a deadlock, even if the model function
has returned. "ok" covers only the scenario you wrote.

**Early stage.** It supports integers, booleans, structs, pointers, functions and
methods, captured variables, `defer`, goroutines, channels, `select`,
`sync.Mutex` and `sync.WaitGroup`. It does not yet support other `sync` types,
slices, maps, strings, interfaces (including `error` and `context.Context`),
`recover`, division, or calls to other packages. Code that is not supported is an
error, never ignored, unless it only initializes variables that cannot affect the
model.

One kind of data race is missed: when two accesses are kept apart only by a
`select` that took its `default` case because a buffer was full or empty.

To run the tests, put `tla2tools.jar` in `.tools/` and run `go test ./...`.
