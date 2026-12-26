# tla-go

Finds concurrency bugs in Go code by translating it to
[TLA+](https://github.com/tlaplus/tlaplus) and checking every interleaving of
its goroutines with the TLC model checker.

Mark a scenario and a rule in your package:

```go
//tla:model
func twoWithdrawals() {
	go Withdraw(100)
	go Withdraw(100)
}

//tla:invariant
func nonNegative() bool { return balance >= 0 }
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

It prints the steps that break the rule, and also reports data races, deadlocks
and unlocks of unlocked mutexes. "ok" covers only the scenario you wrote.

**Early stage.** It supports integers, booleans, control flow, functions,
goroutines and package-level `sync.Mutex` variables. Anything else, such as
`defer`, structs and channels, is reported as an error, never skipped.

To run the tests, put `tla2tools.jar` in `.tools/` and run `go test ./...`.
