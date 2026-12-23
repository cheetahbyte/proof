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

## What PASS means

- Every `Assert` holds for all inputs that satisfy the `Requires`/`Assume` conditions.
- No such input panics: division by zero, array bounds, nil dereference, negative shift, `panic`.
- No loop exceeds `-unwind` iterations, and no recursion exceeds depth 32. Exceeding a bound is a failure.
- Every `Cover` has a witness, and at least one input reaches the end of the proof.

A solver timeout (`-timeout`, default 30s) is a failure, never a pass.

Integers wrap exactly as in Go. `-check-overflow` reports wraparound as an error.
`-math-ints` uses unbounded integers instead, so a pass there does **not** rule out overflow bugs.

## Supported Go

Booleans, integers, structs (including embedding), fixed-size arrays, pointers, methods, generics
over supported types, `if`, `switch`, `for`, and `range` over integers and arrays.

Not supported, and reported as an error: slices, maps, strings, floats, interfaces, closures,
`defer`, goroutines, labels, variadic calls, package-level variables, and calls into the standard library.
