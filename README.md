# Luminus

A small dependently typed language with linear resources and zero-cost proofs.
What you read is what runs: fixed integers, addresses, moves, jumps, no GC,
no hidden calls, no implicit destructors. Proofs and linearity sit on top and
are erased before codegen. The target writer is a language model.

This is the first implementation. [luminus2](https://github.com/felipebetcher/luminus2)
is a rewrite of the compiler from nothing.

**Against C:** [17 programs measured against `clang -O2`](bench/RESULTS.md),
6% fewer instructions on the geometric mean.

## A look

A binary search, from `examples/binary_search.lus`. Its type says what C's
does not: every read is inside the array, `lower + (upper - lower) / 2` and
`mid + 1` do not overflow, an index that comes back holds the key, the array
comes back as it was, and the loop ends. None of it is checked at runtime.

```
public binary_search = function (
    T: free Type = _,
    items: List(T) = _,
    values: Pointer(Array(T, length(items))),
    read: Access(values, items) = _,
    count: u64,
    count_ok: count == length(items) = _,
    key: T,
    decidable_order: constant DecidableOrder(T) = _,
    sorted: Sorted(decidable_order.order.Less, items),
    solid: Solid(T) = _,
) -> (found: Found(items, key), read = _) {
    place: Found(items, key) = loop (
        lower: u64 = 0,
        upper = count,
        upper_ok: upper <= length(items),
    ) {
        .Yes = lower < upper else {
            .No { .None }
        };
        mid = lower + { upper - lower } / 2;
        probe = values[mid];
        match decidable_order.decide(a = probe, b = key) {
            .Equal(proof = same) {
                .Some(value = (index = mid, holds = .Holds(_, same)))
            }
            .Greater { self(lower, upper = mid) }
            .Less { self(lower = mid + 1, upper) }
        }
    };
    (found = place)
};
```

Writing `mid` where `mid + 1` is, the classic way to hang a binary search,
does not compile:

```
error[LUS5005]: cannot prove that it ends: no state of this loop goes down
structurally, and none of the 3 candidate measures goes down at every call
```

One turn of the loop compiles to a compare, a subtract, a shift, an add, a
load, the two compares of the order and a jump, with no bounds check and no
overflow check. `read`, `Holds`, `Sorted`, the measure of the loop and every
proof are gone.

## Status

A research prototype. The language and the compiler change without notice,
and nothing here is stable.

## The map

| | |
|---|---|
| `docs/lang.md` | the language reference: the rules, the grammar, the errors. The source of truth |
| `docs/rationale.md` | why each rule is what it is, under the same section numbers |
| `docs/compiler.md` | what the compiler is: crates, pipeline, command line, errors, limits, tests |
| `std/` | the standard library, in `.lus` |
| `examples/` | whole programs |
| `bench/` | programs in Luminus, each beside the same program in C, and `run.sh`, which builds and measures them; `bench/RESULTS.md` has the last measures against C |
| `compiler/` | the compiler `lus`, a Cargo workspace: its crates in `compiler/crates/`, its test programs in `compiler/tests/` |
| `model/` | the model in Rocq over Iris that proves what `std/` assumes of memory and of concurrency; `model/README.md` has the versions and the build |

## Checking, building and running

The compiler needs the Rust toolchain that `compiler/rust-toolchain.toml`
names. Building a program needs `clang` on the path, or named in
`LUS_CLANG`; `docs/compiler.md` says which version.

```
cd compiler
cargo build

# check the library and the examples
target/debug/lus check --root std=../std --root examples=../examples ../std ../examples

# run a program
target/debug/lus run --root std=../std ../examples/hello.lus

# build a program
target/debug/lus build --root std=../std -o hello ../examples/hello.lus
./hello
```

`--root NAME=DIR` names a directory: `std.array_list` is then `array_list.lus` of the root
`std`. `lus` with no argument prints every command.

## Tests

`compiler/check.sh` runs format, lints and every test. It needs
[cargo-nextest](https://nexte.st), and runs the tests in the profile
`checked`: `cargo nextest run --workspace --cargo-profile checked` runs
them alone. `LUS_BLESS=1` in the environment writes every snapshot file
again: `LUS_BLESS=1 cargo nextest run --workspace --cargo-profile checked
--no-fail-fast`, then read `git diff`. `compiler/bench.sh` measures a check of the library: instructions,
time and the counts of the work, against a saved baseline.
`bench/run.sh` measures the code `lus build` makes: each program of
`bench/` built with the facts of its proofs, built with `--no-attributes`,
and its C file through the same `clang`, by instructions and time, against
a saved baseline.

## The library

`prelude.lus` and `fixed_integers.lus` are in scope in every file. Every other file
is reached by a path, `std.array_list`.

| File | What it holds |
|---|---|
| `std/prelude.lus` | base types and lemmas that every other file assumes |
| `std/fixed_integers.lus` | fixed integers: one type for each sign and width, and their operations |
| `std/rationals.lus` | the rationals of either sign, with their laws proved: what a proof reads a float as |
| `std/floats.lus` | `f32` and `f64` as data: their bits, the sign, the classes, the order, and the conversions to and from integers |
| `std/rounding.lus` | the error of a rounding, proved: the relative error of each operation, the exact cases (a float rounds to itself, small integers, Sterbenz), that a fused multiply-add rounds once, and that a square root is the float nearest the exact root |
| `std/simd.lus` | vectors: a fixed count of lanes of one integer type, and the operations on every lane at once |
| `std/memory.lus` | memory: an address is a `Pointer(T)`, and the right to use it is a token |
| `std/bytes.lus` | raw memory: a value in a cell is its bytes |
| `std/device.lus` | the registers of the hardware |
| `std/effects.lus` | the host, and what opens from it |
| `std/system.lus` | the operating system: errors, files, time, the environment and TCP sockets, over its C functions |
| `std/orders.lus` | orders built from orders: reversed, by a key, of pairs, of lists, and the partial order of an order |
| `std/decidable_orders.lus` | orders that run, built from orders that run, and the equality an order decides |
| `std/classical.lus` | choice, and excluded middle proved from it: what a proof imports to be classical, and no file of `std/` does |
| `std/stream.lus` | a stream of bytes, as a trait, over a file, a TCP socket or an array in memory, and a copy between any two |
| `std/array_list.lus` | a growable array |
| `std/chain.lus` | a linked stack of `u64` |
| `std/linked_list.lus` | a doubly linked list of `u64` |
| `std/logical.lus` | ghost state: tokens that stand for no memory |
| `std/prophecy.lus` | a token for values the program has not computed yet |
| `std/trade.lus` | a trade: whoever gives a `Give` gets a `Get`, once |
| `std/invariant.lus` | a content that several holders share, each of whom opens it for a moment |
| `std/atomic.lus` | cells that several threads read and write, each with one instruction |
| `std/threads.lus` | threads: `spawn` and `join` |
| `std/mutex.lus` | a mutex: a flag, and an invariant that holds what the flag guards |
| `std/channel.lus` | a channel: a bounded ring of messages with no lock, a rising count on each side, from one sender to one receiver, with a bell for each side |
| `std/arc.lus` | a value shared by a count of handles |
| `std/driver.lus` | a driver: what runs the steps of tasks and performs what they ask |
| `std/inline.lus` | the driver that performs every request at once, on the thread that asks |
| `std/workers.lus` | the driver that runs each spawned task on a thread of its own |
| `std/evented.lus` | the driver that runs its tasks on one thread over the readiness queue of the system |
| `std/ring.lus` | the driver that runs its tasks on one thread over io_uring, on Linux |
| `std/poller.lus` | the readiness queue of the system: epoll on Linux, kqueue on macOS |
| `std/uring.lus` | io_uring, reached with `syscall` and `mmap` and no C library |
| `std/io.lus` | async functions over the requests of a driver: write all of a buffer, fill one, read a line |
| `std/group.lus` | the async side of a task group: the wait for a member's end |

## The examples

| File | What it shows |
|---|---|
| `examples/hello.lus` | a whole program: `main` takes the host and gives it back |
| `examples/binary_search.lus` | binary search over an array, generic in the order, measured against `examples/binary_search.c` |
| `examples/heap.lus` | a program that allocates |
| `examples/lend.lus` | one element of a `ArrayList`, lent in place and taken back |
| `examples/counter.lus` | a counter in a cell of static memory |
| `examples/table.lus` | a table the checker builds, read from two functions |
| `examples/widths.lus` | one use of each integer type, of each operator and of each operation of bits |
| `examples/bits.lus` | one use of each operation on integers called by name, with a proof that rests on what it gives |
| `examples/floating.lus` | one use of each operation on floats, with proofs that rest on what they give |
| `examples/error.lus` | the error of a sum, an exact difference and a fused multiply-add, proved of floats the program reads |
| `examples/lanes.lus` | one use of each operation on vectors, with proofs that rest on one lane |
| `examples/words.lus` | a `u64` read as eight `u8`, and read as a `u64` again |
| `examples/exposed.lus` | an address that goes through a number and comes back |
| `examples/tagged.lus` | a tag in the low bit of an address |
| `examples/files.lus` | C's files, through two declared functions |
| `examples/halves.lus` | the two halves of an array, summed by two threads |
| `examples/flag.lus` | a flag that one thread sets when it ends, and that another waits for |
| `examples/mutex_counter.lus` | two threads add one to a counter, under a mutex |
| `examples/arc_shared.lus` | one value, shared by four threads through an `Arc` |
| `examples/slots.lus` | a table of slots, who holds each, and a setting that every holder knows |
| `examples/same_cell.lus` | whether two addresses are the same one, by `decide_address_equal` |
| `examples/register.lus` | a word the linker gives, read and written through its `Device` |
| `examples/seq_cell.lus` | one sequential cell, and each `seq_*` instruction on it |

## License

No license yet: all rights reserved. `model/theories/gpfsl/` is a copy of
gpfsl and keeps its BSD licence (`model/theories/gpfsl/LICENSE`).
