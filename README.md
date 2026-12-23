# proof

Bounded formal verification for ordinary Go code, backed by [Z3](https://github.com/Z3Prover/z3).

## Install

You need Go 1.24 or newer and a `z3` binary in `PATH`:

```sh
brew install z3        # macOS
sudo apt install z3    # Debian/Ubuntu
```

Add the library to your module, and optionally install the CLI:

```sh
go get github.com/cheetahbyte/proof
go install github.com/cheetahbyte/proof/cmd/proof@latest
```

`go install` puts `proof` in `$(go env GOPATH)/bin`, which must be in your `PATH`.

## Usage

Write `Proof*` functions in a `_test.go` file next to your code:

```go
import (
	"testing"

	"github.com/cheetahbyte/proof"
)

func ProofSpend(requests, limit int) {
	proof.Requires(requests >= 0 && limit >= 0)
	allowed := Spend(requests, limit)
	proof.Assert(allowed == (limit == 0 || requests < limit))
}

func TestProofs(t *testing.T) { proof.Verify(t) }
```

Then run either of these:

```sh
go test ./...
proof -v ./...    # -h lists the flags
```

## Is my proof strong enough?

A proof only checks the rules you wrote. `-mutate` plants small bugs in the code your proofs reach, one at a
time, and lists those that no proof notices:

```sh
proof -mutate ./...
proof -mutate -run '^ProofSpend$' ./...    # judge a single proof
```

It works in memory and never changes your files. For each missed bug it shows an input where the changed
function behaves differently, which tells you what rule to add:

```
MISSED  admission.go:57 (Admit): tree.Active >= MaxActive  =>  tree.Active >= MaxActive-1
        with     parent.Depth = 0, tree.Active = 3, ...
        yours    Level.Depth = 1, error = nil
        changed  Level.Depth = 0, error = ErrLimit
```

If that input is excluded by your `Requires`, there is nothing to add. Changes proven to make no difference are
reported as harmless and not counted. Missed bugs do not affect the exit code. `-v` lists every planted bug.

## What PASS means

- Every `Assert` holds for all inputs that satisfy the `Requires`/`Assume` conditions.
- No such input panics: division by zero, array bounds, nil dereference, negative shift, `panic`.
- No loop exceeds `-unwind` iterations, and no recursion exceeds depth 32. Exceeding a bound is a failure.
- Every `Cover` has a witness, and at least one input reaches the end of the proof.

A solver timeout (`-timeout`, default 30s) is a failure, never a pass.

Integers wrap exactly as in Go. `-check-overflow` reports wraparound as an error.
`-math-ints` uses unbounded integers instead, so a pass there does **not** rule out overflow bugs.

## Supported Go

Booleans, integers, strings, structs (including embedding), fixed-size arrays, pointers, errors, `time.Time`, methods, generics
over supported types, `if`, `switch`, `for`, and `range` over integers and arrays.

Not supported, and reported as an error: slices, maps, floats, interfaces other than `error`, closures,
`defer`, goroutines, labels, variadic calls, other package-level variables, and other standard library calls.

**Errors** come from `errors.New` or `fmt.Errorf` (including `%w`), either in a function or, for
`errors.New`, in a package-level variable that is never reassigned in the code being checked. They can be compared with `==`, `errors.Is` and `switch`.
`error` parameters are not supported; custom error types can only be compared with `nil`.

**Strings** support `==`, `switch`, `len`, `strings.TrimSpace`, `ToLower`, `ToUpper`, `HasPrefix`, `HasSuffix`,
`Contains` and `utf8.ValidString`. Contents are abstract: an `Assert` that passes holds for every real string,
but a counterexample, a `Cover` witness or the check that some input reaches the end may rely on a
combination of properties that no real string has. Indexing, slicing, concatenation and `<` are not supported.

**`time.Time`** is modelled as an instant, with `Before`, `After`, `Equal`, `Compare`, `IsZero`, `Add`, `Sub`
and `time.Now` (any instant). Instants are assumed to be consistently ordered, which Go does not guarantee
when mixing times with and without a monotonic clock reading. `==` is rejected; use `Equal`.
