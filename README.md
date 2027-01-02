# tla-go

[![CI](https://github.com/Alishahryar1/tla-go/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Alishahryar1/tla-go/actions/workflows/ci.yml)

Finds concurrency bugs in Go code. It translates your code to
[TLA+](https://github.com/tlaplus/tlaplus) and has the TLC model checker try
every interleaving of its goroutines that can matter.

> **Early stage.** Only [part of Go](#what-it-supports) is supported so far. Code
> that is not supported is an error, never silently ignored.

## Example

The balance of this account should never go below zero:

```go
package bank

import "sync"

type Account struct {
	mu      sync.Mutex
	balance int
}

func (a *Account) Balance() int {
	a.mu.Lock()
	defer a.mu.Unlock()
	return a.balance
}

func (a *Account) Withdraw(n int) bool {
	if a.Balance() < n {
		return false
	}
	a.mu.Lock()
	defer a.mu.Unlock()
	a.balance -= n
	return true
}

var acct = &Account{balance: 100}

//tla:model
func twoWithdrawals() {
	go acct.Withdraw(60)
	go acct.Withdraw(60)
}

//tla:invariant
func nonNegative() bool { return acct.balance >= 0 }
```

- `//tla:model` marks a scenario to check.
- `//tla:invariant` marks a rule that must hold after every step.

`tla-go check` finds that both goroutines can check the balance before either one
withdraws, and prints the steps that lead there (shortened here):

```text
FAIL  twoWithdrawals: invariant nonNegative is broken

   ...
   6. goroutine 2  bank.go:13     read a.balance                 acct=&{mu:locked balance:100}
   ...
   9. goroutine 3  bank.go:13     read a.balance                 acct=&{mu:locked balance:100}
   ...
  13. goroutine 2  bank.go:22     write a.balance                acct=&{mu:locked balance:40}
   ...
  17. goroutine 3  bank.go:22     write a.balance                acct=&{mu:locked balance:-20}
```

With the check and the withdrawal under the same lock, it passes:

```text
ok    twoWithdrawals: no violations in any of its 27 states
```

"ok" covers only the scenario you wrote.

## What it finds

- Broken invariants
- Data races
- Deadlocks, including a goroutine that is stuck forever after the model function
  has returned
- Panics, such as a send on a closed channel
- Unlocks of unlocked mutexes

## Getting started

You need Go 1.26 or newer, Java, and `tla2tools.jar` v1.8.0 from the
[TLA+ releases](https://github.com/tlaplus/tlaplus/releases).

Install `tla-go`:

```shell
go install github.com/Alishahryar1/tla-go/cmd/tla-go@latest
```

Check all packages that have models:

```shell
tla-go check -tlc path/to/tla2tools.jar ./...
```

You can also name one or more packages by their directories, such as `./your/package`.
Models have to be outside of `_test.go` files.

| Flag       | Meaning                                                                | Default          |
| ---------- | ---------------------------------------------------------------------- | ---------------- |
| `-tlc`     | Path to `tla2tools.jar`                                                | `$TLA2TOOLS_JAR` |
| `-timeout` | Give up on a package after this long                                   | `10m`            |
| `-workers` | How many threads TLC can use. The result is the same with any number    | all processors   |
| `-github`  | Also write what is wrong as annotations for GitHub Actions             |                  |
| `-spec`    | Keep the generated TLA+ of one package in this directory               |                  |

The exit status is 0 if there are no violations, 1 if there is one, and 2 if
something could not be checked.

Java uses up to a quarter of the computer's memory. If that is too little for a large model, set the
environment variable `JDK_JAVA_OPTIONS` to `-Xmx8g`, for example.

## In CI

This workflow for GitHub Actions checks all packages that have models, and shows what is
wrong next to the code of a pull request:

```yaml
name: tla-go
on: pull_request
permissions:
  contents: read
jobs:
  check:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - uses: Alishahryar1/tla-go@v0.16.0
```

It installs Go, Java, TLC and `tla-go` in the versions that were tested together, so the
same code gives the same result. These inputs are optional:

| Input               | Meaning                                                             | Default |
| ------------------- | ------------------------------------------------------------------- | ------- |
| `packages`          | Directories or patterns, with spaces between them                   | `./...` |
| `working-directory` | Where to run the check, which is in the module of the packages      | `.`     |
| `timeout`           | Give up on a package after this long                                | `10m`   |
| `go-version`        | The version of Go. If it is empty, the job has to set up Go itself  | tested  |

## What it supports

| Area              | Supported                                                                                                                                                                                                       | Not yet                                         |
| ----------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------- |
| Concurrency       | Goroutines, channels, `select`, `sync` and `sync/atomic`                                                                                                                                                        |                                                 |
| Types             | Integers, floating-point numbers, booleans, structs, pointers, slices, arrays, maps, interfaces                                                                                                                 | Complex numbers                                 |
| Strings           | Everything, including `[]byte` and `[]rune` conversions and loops over runes                                                                                                                                    |                                                 |
| Functions         | Methods, closures, `defer`, `panic`, `recover`, `min`, `max`                                                                                                                                                    |                                                 |
| `runtime`         | `Goexit`, `Gosched`, `GOMAXPROCS`, `NumCPU`, `Version`, `GC`, `KeepAlive`, `SetFinalizer`, `LockOSThread`, `ReadMemStats`, `Caller`, `Callers`, `Stack`. In `runtime/debug`: `Stack`, `ReadBuildInfo`           | Everything else                                 |
| `unique`          | Everything                                                                                                                                                                                                      | `Make` with a type parameter                    |
| `unsafe`          | `Slice`, `SliceData`, `String`, `StringData`, `Sizeof`, `Alignof`, and `Pointer` to keep an address, or use it as a pointer to a type with the same layout. A change of bytes that a string shares is an error  | Arithmetic, the bytes of a number               |
| Arithmetic        | `+`, `-`, `*`, `/`, `%`, and all bit operators                                                                                                                                                                  |                                                 |
| `strings`         | Everything, including `Builder`, whose misuse by several goroutines is found                                                                                                                                    | `Builder.Cap`                                   |
| `unicode`         | Everything, as in `unicode/utf8`, but its tables, such as `Han`, make a check slow                                                                                                                              | `CaseRanges`                                    |
| `math`            | Everything, as in `math/bits`                                                                                                                                                                                   |                                                 |
| `math/rand`       | Everything, as in `math/rand/v2`. Also `Read`, `Reader` and `Text` of `crypto/rand`                                                                                                                             |                                                 |
| `bytes`           | Everything, including `Buffer` and `Reader`                                                                                                                                                                     |                                                 |
| Hashes            | `crypto/md5`, `crypto/sha1`, `crypto/sha256`, `crypto/sha512`, `crypto/hmac`, `hash/crc32` and `hash/fnv`                                                                                                       | Everything else                                 |
| `encoding/binary` | Everything                                                                                                                                                                                                      |                                                 |
| `embed`           | Everything: files in strings, `[]byte` and `embed.FS`                                                                                                                                                           |                                                 |
| `errors`          | Everything                                                                                                                                                                                                      |                                                 |
| `reflect`         | All but what the next column has: types, reading and setting values, `DeepEqual`                                                                                                                                | `Call`, methods, `Select`                       |
| `fmt`             | Everything: all verbs and flags, values of any type, also if the format is in a variable, and reading, such as `Sscan`                                                                                          | Complex numbers, texts of pointers              |
| `log`             | Everything. The file and line in a text are always the same                                                                                                                                                     |                                                 |
| `log/slog`        | Everything                                                                                                                                                                                                      | Methods that encode JSON, of parts of values    |
| `os`              | `Exit`, `Args`, environment variables, errors, files, directories, temporary files, `DirFS`, `CopyFS`. `Stdout` and `Stderr`, and `Stdin` if unread. If they are terminals                                      | Links, owners, pipes, `Root`                    |
| `os/signal`       | `Notify`, `NotifyContext`, `Stop`, `Ignore`, `Ignored`, `Reset`                                                                                                                                                 | All signals at once                             |
| `context`         | Everything                                                                                                                                                                                                      |                                                 |
| `net`             | Addresses, networks, `SplitHostPort`, `Pipe`, errors, and all of `net/netip` and `net/url`                                                                                                                      | Real connections, looking up names              |
| `time`            | Timers, tickers, `After`, `AfterFunc`, `Tick`, `Sleep`, durations, `Now`, `Since`, `Until`, dates and their parts, `Unix` times, `Format`, `Parse`, `ParseDuration`, `Truncate`, `Round`, comparing times       | Time zones other than UTC, `==`                 |

Calls to other packages are followed into their source: other packages of your
module, its dependencies, and packages of the standard library such as
`container/list`, `flag`, `net/http`, `path` and `sort`. Packages of the standard library that use
`unsafe`, such as `os`, are not supported, except for what the table lists.

HTTP handlers can be checked with `httptest.NewRequest` and `httptest.NewRecorder`. But they
use so much code that even a small check takes about a minute.

Unsupported code matters only if the program can get to it. Then the check fails
with an error that names the line, so a model never passes because something was
left out. In invariants, unsupported code is always an error.

## What a check can miss

Code that `tla-go` cannot check is reported. But a check can pass although there is a bug if
the bug

- needs a certain random number, other than those that a check tries,
- needs a certain moment that the code neither has nor makes in one of the usual ways: a limit
  such as `limit - 5`, more than eight different limits worked out at one place, a date that is
  worked out after the clock was read or is hundreds of years away, or a second of the day, a
  date or a text of a time that the program puts together from pieces,
- is a data race between accesses that are kept apart only by something that Go does not count
  as synchronization: a `select` that took its `default` case, a `TryLock` that failed, or the
  `len` of a channel,
- is a panic in the initialization of a package, in code that the model does not use,
- needs a finalizer to run, which Go does not promise,
- needs a file that something else has made or changes, or a disk that is full: files are kept
  in memory, there are none at the start, and only what the program does with them can fail,
- or is behind a state that TLC takes for another one, as it tells them apart by 64-bit
  fingerprints. For a million states, the chance of that is less than one in ten million.

## Good to know

- **Results** are the same each time.
- **Linux:** `tla-go` runs on Linux, macOS and Windows, and always checks code as it runs on
  Linux. So the same code gives the same result on all of them. It does not check files that
  are only for other systems, such as `file_windows.go`, nor find what goes wrong only there.
- **Interleavings** differ only in the order of locks, channel operations and whatever
  else synchronizes goroutines. The order of other steps cannot matter unless there is
  a data race, which is an error in itself. So of these orders, only one is tried, except
  for what an invariant can notice and in loops that may never end.
- **Invariants** may call functions and use loops, for example to check every
  element of a slice. They cannot change anything except what they made themselves,
  such as their own variables, slices and maps.
- **Programs that end** with `os.Exit(0)` stop there, with all of their goroutines. Any other
  status, such as that of `log.Fatal`, is reported like a panic.
- **Package initialization** runs only the code that sets what the model uses.
- **Environment variables** are a part of the scenario. There are none at the start, so set
  what the code needs with `os.Setenv` in the model. The program starts in the
  root directory, which it can write to, and the user is not `root`.
- **Arguments:** `os.Args` has only the name of the program. If the code needs more, set
  `os.Args` in the model, before `flag.Parse`.
- **Assembly and C** have no model, so packages are read with the build tags `purego`, `netgo` and
  `osusergo`. With them, those for cryptography, `net`, `os/user` and many others use code in Go
  that does the same. Your own build tags count too, if `go env GOFLAGS` has them.
- **Loops over maps** are checked for every order that Go allows, and an invariant
  must hold for all of them. That is fast for up to 7 entries, but an invariant
  that loops over 9 can take a minute. If the order cannot matter, as in a loop that only
  fills another map or adds up numbers, the size does not matter either. In a package with
  invariants, that is so only for loops that run before the model starts.
- **Time** is simulated. A timer or timeout can fire at any moment, whatever its
  length, so a check also finds what happens only when the machine is very slow.
  `time.Now` returns the same moment as before, one just after it, or one at or just
  after each deadline: a time made with `Add`, or now plus a duration that your code
  has or works out.
- **Dates:** programs always start on Tuesday, 14 November 2023, at 22:13:20 UTC. The clock
  gets to the dates that your code makes, and to the times that it waits for: 3 o'clock,
  a Sunday, 29 February, the text `03:00` or the second 34200 of a day.
- **Texts of times** are as in Go, but that of a time from `time.Now` is without the reading
  of the monotonic clock, `m=`.
- **Logs** that go to the terminal or nowhere cost little, as nobody in the program sees their
  text. If a handler of `log/slog` writes to a file or a buffer, each line takes longer.
- **Directories:** `ReadDir` of a file, `Readdir` and `Readdirnames` return names in any order, so
  a check tries all. That is slow for many files. Those of `os.ReadDir` are sorted, as in Go.
- **Temporary files** have numbers in their names that count up, while those in Go are random.
- **Times of files** can be a little before a time that the program read earlier, as on a real
  disk, where they come from a clock that moves only every few milliseconds.
- **Deadlines of contexts** make a check much slower if several contexts with
  timeouts are nested, so they are kept only if the program calls `Deadline` or
  `WithDeadline`.
- **Endless loops** can be checked if they come back to an earlier state. One that
  makes a new timer or channel each time around, such as with `time.After`, never
  does. Then the check gives up after `-timeout`.
- **Times** count by how far they are from now, so that a loop with a ticker comes
  back to an earlier state. It never does if the program can tell how long ago
  something was, however long. That is so if it stores or prints the result of
  `time.Since` instead of comparing it with a duration, keeps adding to an old time,
  uses fixed dates, looks at a date, more than at the hour or weekday, instead of only
  printing it, or does more with `Unix` times than add, subtract and compare.
- **The version of Go** is the one that `go` uses in the module, even if another one is
  installed. The one that `tla-go` was built with must be at least as new. If it is not,
  update Go and install `tla-go` again.
- **Timers in old modules:** if the `go` line in `go.mod` is below 1.23, stopping or
  resetting a timer can leave a value in its channel, as in Go.
- **Large integers** wrap around as in Go. If one needs more than 32 bits, the
  check starts again in a mode that is slower. Durations are limited to
  68 years, apart from the longest one, `math.MaxInt64`.
- **`append`** picks the new capacity that Go's runtime chooses on 64-bit
  machines. The compiler can choose more for slices that never leave their
  function.
- **`recover`** works as in Go. If no deferred call can recover, a panic is reported
  where it happens, without running the deferred calls. The messages of Go's own
  panics lack details such as the index, so do not compare those.
- **Processors:** `runtime.NumCPU` returns 2, and so does `GOMAXPROCS` until the program
  sets it.
- **Stack traces** have no real content: `runtime.Caller`, `runtime.Callers` and
  `debug.Stack` return a placeholder, which is the same wherever the program is.
- **Memory:** `runtime.ReadMemStats` finds no memory in use, and `runtime.GC` does nothing.
- **`Signal`** of a `sync.Cond` wakes the goroutine that has waited longest. That is
  what Go does, though its documentation does not promise it.
- **`sync.Pool`** may return any of its items or a new one each time, as Go promises
  nothing else. This finds items that are not reset, or are used after `Put`.
- **Random numbers** are chosen by the model checker, even if the seed is known. It
  tries every number below a limit of up to 8, and the lowest, the middle and the
  highest one below a larger limit. Two numbers without a limit, such as those of
  `rand.Int`, are never the same, and an endless loop that draws them never comes back
  to an earlier state. Random bytes, such as those of `crypto/rand`, are multiples of 17,
  and the first eight of them are never the same twice.
- **Signals** that the program asks for with `signal.Notify` can arrive at any moment, and
  more than once. So a program that waits for Ctrl+C is not stuck, and a check finds what
  goes wrong if it comes early. One that nobody asked for never arrives.
- **Terminals:** programs run without one, as in CI. Asking the system whether
  `os.Stdin`, `os.Stdout` or `os.Stderr` is a terminal fails. Other calls of the system
  are not supported.
- **Copying** a value that has a `sync.Mutex` or the like in it is supported only
  where `go vet` allows it: when the value is new.
- **The text of a pointer** is another one each time a Go program runs, so a check stops
  with an error if the program makes one, unless it only prints it. What `%v` shows of
  a pointer to a struct, slice, array or map is no address, and works.
- **Printing a map** sorts its keys, but a check tries each order in which Go may read
  them first. That is slow for maps with many keys.
- **Panics while formatting:** if the `Error` or `String` method of an argument of
  a function of `fmt` panics, that can be reported as a panic. Go puts it in the text
  instead.
- **Floating-point numbers** have exactly the values that they have in Go on amd64.
  On processors where Go fuses a product and a sum, such as arm64, the last bit can
  differ. A few functions of `math`, such as `Exp`, are written in assembly on some
  processors, and models use the version in Go. Their last bit can differ too, and on
  amd64, [`Log`](https://github.com/golang/go/issues/56600) of tiny numbers and
  [`Exp`](https://github.com/golang/go/issues/81995) of numbers over 709.4 are wrong
  in Go, but not in models. The bits of a NaN that a calculation
  gives can also differ. The check stops with an error if a number does not fit the integer type that
  it is converted to, since the result depends on the processor, and if NaN or -0 is
  the key of a map.
- **Printing** to `os.Stdout` or `os.Stderr` works with every format. What is printed
  is not part of the model, unless the program uses the results of the call. But
  the model does read what Go reads to print it, so it finds data races there.

## Contributing

`tla-go` aims to be, with the most important first if two of these conflict:

1. **Correct**: it should miss no bug, report no false one, and say so if it cannot check something.
2. **Generic**: it should support what Go has, without special cases for any library.
3. **Deterministic**: the same code should give the same result every time.
4. **Fast**: checks should be quick enough to run for each change.
5. **Easy to use**: it should take little to set up, on your machine and in CI.

To run the tests, put `tla2tools.jar` in `.tools/` and run:

```shell
go test ./...
```

Many tests compare a model with the same program on Linux. On other systems, they need a
program `go_linux_amd64_exec` that runs one for Linux, for example in WSL or Docker. See
`go help run`.

Install [pre-commit](https://pre-commit.com) and turn on the hooks, which run
`go fmt`, `go mod tidy` and `golangci-lint` before each commit:

```shell
pre-commit install
```

`packages` has models of open-source packages, and says how many states each one has.
After each merge, GitHub checks that this is still so. If a change is meant to alter
them, check them before and write down the new numbers:

```shell
cd packages && go test -parallel 4 .
```

Each pull request also shows how long checks take before and after it. To compare two
builds of `tla-go` on your machine, run:

```shell
packages/speed.sh old/tla-go new/tla-go
```

Changes reach `main` only through pull requests, which are squashed.

## License

[MIT](LICENSE)
