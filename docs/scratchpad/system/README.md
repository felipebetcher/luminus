# System

What this round decides and builds: programs that talk to the machine and
to the operating system, measured against C. Decided here, written in
`lang.md` and `rationale.md` as each piece lands. The notes of the rounds
before are deleted; `git show 005069cb:docs/scratchpad/externs/README.md`
and `git show 005069cb:docs/scratchpad/speed/README.md` read them.

## Where it starts

Trunk `externs` at c9111a40. `lus check` of `std/` and `examples/`,
release, quiet machine: 24.29 G instructions, 181 MB peak, 1.34 s. 7,785
tests green. 205 externs in `std/`, 158 with a statement, each with a
lemma of the same statement in `model/`.

## The measure

A change to the checker is read off `compiler/bench.sh`: it enters when
instructions fall at least 0.5% and the peak rises at most a few MB; a
change that costs instructions enters only when the peak falls at least
10% per 1% of instructions and cycles do not rise. A change to the code
the compiler makes is read off the runtime suite this round builds:
instructions and time of each program, built with its facts and with
`--no-attributes`, against the same program in C through the same clang.

## Decided

1. **Measure first, and hand LLVM every proven fact.** A suite of
   programs in Luminus and C, one runner. Facts not yet written: `range`
   on values with a proved bound, `nofree` and `captures(none)` on
   addresses, `memory(argmem: read)` on pure functions, `dead_on_return`
   on consumed outputs, `cold` on paths that stop the program, alias
   scopes on slices proved apart. Each fact is measured by the suite.
2. **Scalars.** `not`, `popcount`, `clz` and `ctz` total (the width at
   zero, as Rust and Zig), `bswap`, `bitreverse`, rotations, `min`, `max`,
   a 64 by 64 multiplication with a 128-bit result, add with carry; no
   `i128` (its ABI was wrong until LLVM 18, and its division is a hidden
   call). `usize` is `u64` while every target is 64-bit. Floats `f32` and
   `f64` as data: bits in and out as a bijection; `+ - * / sqrt fma` with
   the statement "where the exact result is not NaN, the bits are its
   IEEE rounding; else some NaN", which is what LLVM promises without
   fast-math. In a proof a finite float reads as a rational, `m * 2^e`,
   and `round` is a function, so exactness, order and a single rounding
   error are provable; compound error bounds are out.
3. **`exit` gives a type that only it gives.** Working name `Exited`: no
   constructor in the program, no `match` on it, so it proves nothing;
   the one thing done with it is to give it back. `exit: function (host:
   Host, status: u64) -> Exited`. A function that may stop the program
   says so in its result, `Result(T, Exited)` or `Exited`, and its caller
   passes the `.Error` up, to `main` if need be. At run time `exit` never
   returns, so no `.Error(Exited)` is built: `Result(T, Exited)` has the
   layout of `T` and the `.Error` branch is `unreachable`. A path that
   gives an `Exited` leaves what it holds, as a `match` with no branches
   does today. `abort` goes. "May not end" stays as it is, for servers.
4. **C stays private.** The raw declarations of the system live in one
   file of the library and are not `pub`; what is `pub` is an API of the
   library, typed with tokens, as `Allocator` hides `malloc` and `spawn`
   hides pthread today. Only what the operating system obliges comes in:
   files (`open`, `read`, `write`, `close`, `fstat`), sockets (`socket`,
   `bind`, `listen`, `accept`, `connect`, `send`, `recv`, `setsockopt`),
   `poll`, `clock_gettime`, `nanosleep`, `mmap`, `munmap`, `getenv`, the
   arguments. What they need of the compiler: linking libraries and
   objects from the command line; calling variadic functions, since
   `open` and `fcntl` are variadic and Apple arm64 passes variadic
   arguments on the stack; `errno` read right after the call, ordered by
   the `Host`; sizes and constants per target; the structs `sockaddr_in`,
   `timespec`, `pollfd`, `stat` with their layout checked. No header
   import, no callbacks, no unions, no `printf`: formatting is written in
   the language.
   The syntax settled for this piece: variadic calls use a pinned, typed
   tail, `...` once inside an `extern function`, marking where the normal
   C arguments end; the parameters after it are the variadic tail, named
   and typed, passed by the variadic ABI (Apple arm64 stack, x86-64 `al`).
   One declaration per call shape (Ada `C_Variadic_N`, Haskell `capi`); a
   tail type narrower than 32 bits is refused (write `u32`, as Rust does);
   `...` is legal nowhere else, and such a function is not a plain
   function value. `errno` needs no new syntax: a plain extern reads it,
   called right after the failing call and ordered by the `Host`, as
   Rust's `last_os_error` is by convention, but here checked by the type.
   Names: the raw externs are private and may keep the C symbol name; the
   public API uses full words, `last_os_error`, not `errno`. Linking: `-l`,
   `-L` and extra inputs on the command line, nothing in the source.
   Per-target values: a `std.target` module the compiler writes per build,
   the library choosing sizes and constants by `match target`.

5. **The `Host` carries what the program did.** `Host(done)` with `done:
   0 List(Event)`, as `Access(at, content)` carries the content of its
   cell; each effect gives `Host(snoc(done, event))` back, with what it
   read inside the event. `main` and a server can then state a property
   of `done`. The runtime of I/O, blocking, threads or evented, is a
   value of the library chosen by key, as `Allocator(id)`. From Zig:
   asynchronous apart from concurrent, cancellation as a result, an
   implementation that records for tests.
6. **SIMD.** A vector of `n` lanes over an integer type; each operation
   an `extern` whose statement is the scalar statement lane by lane
   (HACL×N: one specification, every width). In: lane-wise arithmetic
   and bits, splat, extract and insert with a proof of the index, shuffle
   with constant indices, compare to a mask, select, reductions, aligned
   load and store with a proof. Out: gather, scatter, lane division,
   shuffle by a runtime index. Vectors of floats after 2; vectors never
   cross the C ABI; one feature set per build.
7. **Cost in types**, later: bounds on steps, allocations and bytes
   moved of the abstract machine, never cycles. After 2 and 6.
8. **Separate compilation and a cache by content**, a later round: units
   with a boundary, and checked definitions kept by the hash of their
   content, so that many near-identical trees share almost everything.

Out, by decision: a verified backend, liveness of servers, compound
rounding error, `i128`, `printf`, closures across the C boundary.

## Pieces of work, in order

Each piece is one branch and one commit series: `lang.md` and
`rationale.md` in place, the `.lus`, the model's lemma where an extern
changes, the compiler. A branch is checked narrowly while it is built;
`compiler/check.sh` whole runs once when the pieces of a wave are joined.

Wave 1, independent of each other:

- **Bench.** The runtime suite and its runner.
- **Scalars.** The integer operations of 2, and `usize`.
- **Exited.** 3, whole.

Wave 2, each as a piece of wave 1 lands:

- Facts to LLVM, measured by Bench.
- Floats as data, on the pattern of Scalars.
- The C mechanics of 4 in the compiler; then the system layer of 4.
- The trace of 5, once the system layer gives it events.
- SIMD, after floats.

## Found while building

**Bench**, landed at 41a88c43, eleven programs. Nine match C within
0.8% of instructions. `scan` is 3.3 times C and `sieve` 1.8: a `loop`
whose `match` ends each branch in its own `self` lowers to two back
edges, and LLVM does not vectorize it; with one `self` both match C.
That is a piece of lowering, in progress. The facts written today buy
nothing on the suite: with and without `--no-attributes` the counts are
equal within 0.4%, since every function is inlined into `main` and LLVM
sees what the facts say. What the checker refused, with a reproduction
in the shared file `f_5h4pvhrjzv` for 1, 2 and 6:

**Lowering**, landed at 64e4156f: a `loop` with several `self` calls
lowers to one back edge, through a join block. `scan` 7.37 G to 2.22 G
and `sieve` 3.52 G to 1.95 G, C's counts; the other nine within noise;
all eleven between 0.992 and 1.004 of C. The same join block for a
function's tail calls to itself, 0bc64c29: a recursive count written as
a function went from 7.37 G to 2.22 G.

**Exited**, landed at b482936c. `pub Exited = tracked type { }` in
`effects.lus`; `exit` gives one; a `match` on it is LUS2042, dropping it
LUS4001; a path that ends in one, bare or in a constructor, excuses what
it holds; a type whose every constructor but one holds a type of no
constructor is laid out as that one. `bench.sh`: instructions +0.16%,
peak +1 MB, with `halves` and `arc_shared` rewritten. A probe that types
a function ending in `exit` as `-> Empty` is refused (LUS2001), so an
`Exited` is never a proof. A thread stops the program through its result
(5ef38b9f): `R(state)` a `Result(T, Exited)` that `join` hands up, the
stopping path of `run` owing no `Host` and no `Mask` by the same 2.6 end
rule; `halves.lus` stops from whichever thread overflows. `rep` is stuck
at a type laid out as one constructor alone.

**Six programs where a fact matters**, landed at 430a41a3, none with
several `self` in a loop. Luminus against C in instructions: `kinds`
0.753 (a `match` with no other branch is an `unreachable` default and
LLVM makes a table), `jump` 0.714 and `scatter` 0.611 (`noalias` on the
arrays a round reads lets LLVM vectorize a gather; C needs `restrict`),
`windows` 0.780 (`nuw` on a 32-bit sum), `first` 1.000, `buckets` 1.127
and five times slower in time: a width proved a power of two is not
passed to LLVM, so `%` is a division per key. Found: the alias walk of
`lus_core` does not know `cast`, so no array a function writes ever gets
`noalias`; `dereferenceable` is not written for a block of runtime size.
Both are the piece "facts to LLVM", in progress. Found no gap at this
LLVM: linear streams over several arrays, sentinel scans, masks and
alignment, a field stable through a loop.

What the checker refused while writing the suite:

1. LUS7001: the kernel refuses a content equation the checker wrote at
   the `self` of a loop that fills a heap block. A disagreement between
   the two checkers; the first to fix.
2. LUS4020: a recursive function with an inferred measure that takes the
   `Host` or the `Heap` sees the token twice. A written `fuel` avoids it.
3. LUS4005: a read at `i * dim + k` under `Eq(nat(dim), 128)` has its
   bound decided and its cell not found full.
4. LUS9002 on a CRC table as a `const`: an `xor` with a 32-bit literal
   reads too deep.
5. LUS9002 on `[0; 4096]` filled by a loop.
6. A loop whose array state starts from a closed `[0; 256]` checks in
   over 30 s at 64 cells, 3 s at 16.
7. The fill example of lang.md 2.14 does not check as written:
   `[value; nat(i)]` needs `.Init`, and the exit needs `no_spare`.
8. LUS4001: a token taken out of a loop result whose type mentions an
   erased field of that result reads as used twice; LUS2002 if implicit.
9. LUS4018: a range search cannot name the second half `[c, 2c)` of a
   block of `2 * c`; an explicit `cut` with `offset_of_offset` works.
10. LUS9002: cutting a block whose count is a closed constant computes
    the content cell by cell.
11. LUS4001 with a clear reproduction: a recursive function that takes
    an `Access` and lets the checker infer its fuel reads the token as
    used twice, and the "first use" named is the definition itself; with
    the fuel written it passes. The same as 2.
12. The RIR snapshot test passes when the snapshot file is missing.
13. LUS7001, found while adding the integer operations: a local binding
   `top = 0 function (d: Nat) -> Nat { match d { ... } }` passes the
   checker and the kernel refuses it, "a class written on a type does
   not fit the type"; the same lambda inline as an argument passes.

## Where wave 2 stands

**Scalars**, landed at 6011bbfa. `not`, `popcount`, `clz`/`ctz` (total,
width at zero), `bswap`, `bitreverse`, rotations, `min`/`max`,
`mul_wide`, `add_carry`, `sub_borrow`, each an `extern` of `machine.lus`
with a statement over `Nat`, a row in the backend's table lowering to one
LLVM instruction, equations on literals, a lemma in `widths.v` (the model
compiled), and a use in `examples/bits.lus`. `usize` is a name of `u64`.
`bench.sh`: the checker costs +0.7% from the larger prelude; the new
`bits.lus` adds +2.7% of its own, checked work, not a regression. Open:
signed `min`/`max` give holes nothing unless the operands are literals.


**Floats as data**, on `feat/floats`. `f32` and `f64` are one former
`Float(precision)` of `std/floats.lus`, reached by `std.floats`, laid out
as the unsigned integer of their width. Every statement is over the bits
through `bits_of`: `to_bits`/`from_bits` with `bits_inj` a bijection;
`negate`, `abs`, `copysign`, `is_negative` on the sign bit; `is_nan`,
`is_infinite`, `is_zero`, `is_subnormal` by `class_of`; `less`,
`less_equal`, `equal` over `order_key`, false at a NaN; `to_integer`
saturating (`llvm.fptosi.sat`) and `from_integer` rounding to even, each
statement the whole function in `Nat`. Each is one LLVM instruction with
no flag. A float literal is `from_bits(lit).x`, a value form, and the
operations that give a float or an integer reduce on literals in the
checker and in the kernel, each computed apart. `floats.v` proves all
sixteen statements over the words of the machine, with no theory of the
reals. A float crossing to C is LUS6012 for now. `bench.sh` against
005bdf0c: instructions 25.44 G to 25.83 G, +1.54%, peak 189 to 191 MB.
The new compiler on the old files gives 25.42 G, -0.08%: the whole
difference is the checked work of `floats.lus` and `floating.lus`, not a
regression. The example is `examples/floating.lus`: two files of one name
under `std/` and `examples/` share a snapshot.

Not done, by decision: the arithmetic, `+ - * / sqrt fma`. Flocq 4.2.2
installs into `luminus-model` with three packages (`coq-flocq`,
`coq-core` 9.2.0, `conf-clang`) and no rebuild: `opam install
--switch=luminus-model coq-flocq coq-core.9.2.0 rocq-core.9.2.0
rocq-runtime.9.2.0 rocq-stdlib.9.1.0 conf-clang`. What it does not give is
the statement in the language: the exact result as a rational, and for
`sqrt` not even that, with the rounding as a function the language names,
and a proof that joins it to Flocq's rounding over the reals. A piece of
its own.

Found while building floats:

1. An operator gave its keys as written in the type of its operand, so
   `back == k` with `back: Integer(.Unsigned, width_of(.Double))` handed
   the key `width_of(.Double)` to `eq`, and the kernel refused it
   (LUS7001). Fixed: the key is the value form it computes to.
2. A projection of a call that is not a path had no reading at runtime in
   the usage counts of both checkers; a float literal is one, and is read
   as a literal.
3. The C ABI of floats: a float in a register of its own kind on both
   targets, homogeneous aggregates on arm64, the SSE class on x86-64. Not
   in the C mechanics piece; LUS6012 stands until it is. A variadic `f32`
   is promoted by C and is to be refused then, as Rust's E0617 does.

**Facts to LLVM**, landed at c64b9ec5. `buckets` now matches C, 320 ms
to 70 ms: a word a proof says is a power of two becomes
`llvm.assume(ctpop(x) == 1)` at the entry (compiler.md 3.7, LLVM reads it
since 20). `noalias` now reaches arrays a function writes, by following a
token through `cast`/`cast_with` and past class `0` bindings; 15 of 17
programs gain it, but none moves, since all inline into `main`. `first`
stays a tie: a `dereferenceable` kept it out of line gives 0.836 of C,
but inlined into a function that frees, LLVM 21 drops the fact. `range`
not written: the suite's bounds are on parameters, and `nuw` already
gives what a `range` would; the plumbing was not worth it here. State of
the suite against C in instructions: `scatter` 0.61, `jump` 0.71,
`kinds` 0.75, `windows` 0.78, `trees` 0.99, the other twelve within
0.5% of C.

**C interop mechanics**, landed at e4f552d2. Verified on both targets:
the Apple arm64 variadic trap is closed, `open(path, flags, mode)` emits
`call i32 (ptr, i32, ...) @open(...)`, the `mode` goes to the stack on
arm64 and `%al` is 0 on x86-64. Settled:
- Linking: `-l`, `-L` and `.c`/`.o`/`.a` inputs on the command line.
- `extern name: T = "symbol";` names the C symbol apart from the Luminus
  name, for any extern.
- Variadic: a pinned typed tail after `...`; LUS6006 relaxed so one
  symbol takes many shapes that agree before `...`; LUS6013 refuses a
  tail narrower than 32 bits or a token; LUS6014 refuses a C function as
  a value. `...` may come last with an empty tail.
- errno needs no compiler support: the library declares `__error` and
  `__errno_location` by symbol, `match target` picks one, the cell is
  read with the `Host` the failing call returned.
- `std.target` written per build, `lus check` gains `--target`; a value
  whose type differs by machine writes its type as a function of
  `Target`. A `match` on a top-level constant lowers to the taken branch.
`bench.sh` unchanged. Left for the library piece: the private system file
with full-word names over the symbols, `last_os_error`, the per-target
constants; `stat` and unions untested.

**Rat and float arithmetic**, on `feat/rat-floats`. `Rat` of
`std/rationals.lus` is zero or a `Part` with a sign, so equal rationals
are one term; its field and order laws are lemmas, proved over new laws
of `mul`, `div`, `rem` and `int_mul` in the prelude and of `part_fraction`
in `memory.lus`, and the model reads it as a `Qc` (`std/rationals.v`).
`floats.lus` gives the value of a finite float as a fraction and as a
`Rat`, `round_fraction`/`round` in four modes, and `sum`, `difference`,
`product`, `quotient`, `square_root` and `fused_multiply_add`, each one
LLVM instruction with no flag, owing nothing, giving `Gives` of its
outcome: the bits, or any NaN. The checker computes literals with Rust's
floats, the kernel with its own transcription over big integers, held
against the library's outcome by conversion. Float literals (`2.0`,
`1e-9`) and `+ - * / < ==` on floats landed; clang is given
`-ffp-contract=off`. `model/theories/rounding.v` proves `value` is
Flocq's `B2R`, `round_fraction` to the nearest Flocq's `round` with its
bits, and each of the six outcomes the bits of Flocq's operation for any
NaN; these rest on the real-number axioms of Rocq's library. `bench.sh`
against c0b76d51: the compiler alone +0.02% on the old library; the new
library adds 25.87 G to 28.37 G instructions, +9.7%, and 187 to 213 MB of
its own checked work.

Not done there: the error lemmas over `Rat` in the language.

**Float error lemmas**, on `feat/float-lemmas`. `std/rounding.lus`, reached
by `std.rounding`, proves them in Luminus with no `extern`: `length_of`,
`floor_log2` (its bounds, that they determine it, that it reads only the
ratio), the bounds of the digits `round_magnitude` keeps and the value of
its bits, `round_fraction` reading only the ratio (`round_fraction_round`);
then `round_error` (`|x| u + 2^-point`), `round_error_normal` (`|x| u`),
`round_exact`, `round_value` (a float but -0.0 rounds to itself),
`round_integer`; of `sum`, `difference`, `product`, `quotient` and `fused`
the lemmas `_rounded` (rounded once), `_error`, `_error_normal`;
`sum_error_relative` and `difference_error_relative` (relative alone in
every range); `sum_integer` and the like; `sterbenz`; `square_root_midpoint`
(the exact root strictly between the midpoints around the result, the one
below from the float below). New laws of `Rat`
(sign, magnitude, inverse, integers, order) are in `rationals.lus`, and
`mul_swap` in the prelude. `length_of` recurses by a fuel of `n`, as the
model's does, so a proof unfolds it; the model is unchanged.
`examples/error.lus` uses three of them on floats it reads. The file costs
about 9 s of checking on its own (the library with examples, about 6 s before,
about 15 s with it), the most of the library: each `_` reads
every hypothesis in scope, and the proofs are long. Not done: monotony of
the rounding.

Found while building:

1. LUS7001 again, in a recursive lemma whose branches hold many decided
   holes (`length_below_spec` written in one body); the same proof split
   into one lemma per branch passes both checkers. The kernel says "the
   type of this term is not the type its place asks for". This file shows
   it against `std/` at fc659fc, checked with `lus check --root std=std`:

   ```
   (length_below) = std.floats;
   (pow2_pos, pow2_add, mul_lt_cancel) = std.rounding;
   pub length_below_spec = function (k: Nat, n: Nat, some: Lt(0, n), fits: Lt(n, pow2(pow2(k)))) -> (
       below: Lt(n, pow2(length_below(k, n))),
       above: Le(pow2(length_below(k, n)), mul(2, n)),
   ) {
       match k {
           .Zero {
               match n {
                   .Zero { absurd() }
                   .Succ(n1) {
                       match n1 {
                           .Zero { (_, _) }
                           .Succ(n2) { absurd() }
                       }
                   }
               }
           }
           .Succ(k1) {
               H = pow2(pow2(k1));
               split = div_rem(H, pow2_pos(pow2(k1)), a = n);
               square = pow2_add(pow2(k1), pow2(k1));
               match div(n, H) {
                   .Zero {
                       rest = self(k1, n, some, _);
                       // length_below(k, n) is a match on div(n, H), which the
                       // checker does not take apart where it is no constructor.
                       none: Eq(div(n, H), 0) = _;
                       step: Eq(length_below(.Succ(k1), n), length_below(k1, n)) = cong(
                           0 function (h: Nat) -> Nat {
                               match h {
                                   .Zero { length_below(k1, n) }
                                   .Succ(_) { add(pow2(k1), length_below(k1, h)) }
                               }
                           },
                           none,
                       );
                       power = cong(function (m) { pow2(m) }, step);
                       (_, _)
                   }
                   .Succ(h1) {
                       high = div(n, H);
                       small: Lt(mul(high, H), mul(H, H)) = _;
                       turn = mul_comm(high, H);
                       under = mul_lt_cancel(high, H, H, small);
                       rest = self(k1, high, _, under);
                       Lh = length_below(k1, high);
                       known: Eq(div(n, H), .Succ(h1)) = _;
                       step: Eq(length_below(.Succ(k1), n), add(pow2(k1), Lh)) = trans(
                           cong(
                           0 function (h: Nat) -> Nat {
                               match h {
                                   .Zero { length_below(k1, n) }
                                   .Succ(_) { add(pow2(k1), length_below(k1, h)) }
                               }
                           },
                           known,
                       ),
                           cong(function (h) { add(pow2(k1), length_below(k1, h)) }, sym(known)),
                       );
                       power = cong(function (m) { pow2(m) }, step);
                       whole = pow2_add(pow2(k1), Lh);
                       up = mul_le_left(H, rest.below);
                       down = mul_le_left(H, rest.above);
                       twice = mul_assoc(2, high, H);
                       flip = mul_comm(pow2(Lh), H);
                       (_, _)
                   }
               }
           }
       }
   };
   ```

2. LUS7001, "a class written on a type does not fit": a local `0
   function` lambda bound to a name and passed to `cong` (finding 13
   above). The same lambda written inline as the argument passes both.
   This file, with no import, shows it:

   ```
   pub step = function (n: Nat, k: Nat, at: Eq(n, 0)) -> Eq(match n { .Zero { k } .Succ(_) { 0 } }, k) {
       pick = 0 function (h: Nat) -> Nat {
           match h {
               .Zero { k }
               .Succ(_) { 0 }
           }
       };
       cong(pick, at)
   };
   ```

3. A function recursing by an inferred measure (through `Acc`) cannot be
   unfolded on a variable: `length_of` was rewritten with a fuel.
4. Inside `match precision`, a term `mul(LITERAL, x)`, `add(LITERAL, x)` or
   `sub(x, LITERAL)` unfolds the literal in unary when a type is compared:
   minutes, then LUS9002. Products are written with the closed factor
   second.
5. A conversion that computes the spelling of `rat_fraction(.NonNeg(.Succ(p)),
   d)` costs about 0.25 s; three of them tripled the check of one lemma.
6. 3.1 does not take congruence at depth (`Eq(x, y)` gives nothing of
   `mul(n, x)`), does not see `pow2(sub(a, b))` as 1 from `Eq(sub(a, b), 0)`,
   and reads `int_mul(.NonNeg(a), .NonNeg(b))` as an atom, not as
   `.NonNeg(mul(a, b))`.

Found while building:

1. LUS7001 (the kernel refuses what the checker accepts): a `match` on a
   local binding `B = above_fraction(rest).bottom`, with a hole that
   mentions `B` passed to `fraction_frac`. Inlining the expression avoids
   it. The same family as the two before.
2. LUS9002 in the kernel alone: a local binding whose value is a `match`
   on a closed `Int` (`top = match last { ... }`) is not read as a closed
   number, so `div` on it counts in unary. The two shifts, one of them by
   zero, avoid it.
3. LUS9002 in the kernel alone: `round(rat_fraction(951316, 840381))`
   through a function parameter. The cost grows as about 3 to the length of
   the continued fraction: `above_fraction` uses its local `inner` three
   times, and the kernel seems to recompute it. The same call on literals
   at the top passes. The float operations compute on fractions and never
   normalize a `Rat`, so they do not meet it.
4. Fixed here: the checker did not run a call of a program function on
   closed arguments inside a builtin, so `pow2(length_of(n))` unfolded
   `pow2` in unary; `int_diff` was not computed in binary.
5. A closed computation whose outcome is a NaN cannot run: it depends on
   nothing (LUS2028), and a `const` of it is stuck (LUS2029). A program
   writes a NaN by its bits.
6. A recursion of `length_of` digit by digit is past the depth of the
   checker at 2,000 digits; it halves the width instead, 16 steps.
**Stream**, on `feat/stream`. `std/stream.lus`: the trait `Stream(T)`
with `Open: function (stream: T) -> tracked Type`, `read`, `write` and
`flush`; `of_file` and `of_socket` are the functions of `system.lus` as
they are; `of_memory` over an array with a `Span` of two places in a
cell; `write_all` and `copy`, each proved, `copy` total by its `limit`.
No new syntax. The build test `system_streams` runs all three, and every
call through the trait is direct. Written in lang.md 1.3, 4.7, 6 and 7,
and rationale.md 4.7 and 6.

Found while building it:

1. LUS7001: the kernel refused `of_file.Open(file)` in a type, since
   `holds_action` read the whole instance and found `read_bytes`. Fixed
   in the kernel: a projection of a global that is a constructor reads
   that one field (rule 6 of 1.3), with a test in `action_calls.rs`.
2. LUS4001, near 8 above: a loop that writes through one access while it
   reads through another captured one gives a value whose token, found
   implicitly by a constructor after the loop, reads as used twice. The
   same token named, `.Held(data = done.stored)`, passes. Thirty lines
   reproduce it: a `tracked type` holding an array's access, a loop
   copying `from[i]` into `at[i]`, then `(held = .Holds)`.

**SIMD**, on `feat/simd`. `Vector(sign, width, lanes)` of `std/simd.lus`,
reached by `std.simd`, with no new syntax: an `extern` former as `Float`,
and 30 operations, each an `extern` whose statement is a function of the
lane, `function (i: Nat, below: Lt(i, count(lanes))) -> P(i)`, over the
functions of `machine.lus`. Laid out as one scalar of `count * bytes`, at
the lesser of its size and 16. Each is one LLVM instruction or intrinsic,
and splat, compare and select are two. `simd.v` proves every statement,
and `examples/lanes.lus` uses each. What waits on a decision, a vector
literal above all, is in `simd.md`. On `feat/simd-ops`, five more:
`shuffle` with a key array of indices, one `shufflevector`, and
`load_lanes`, `store_lanes` and their aligned forms at an index into an
array of integers, one vector load or store each; `simd.md` 3 and 4 say
how, and what is left.

## Under discussion

- A later round: sweep the names inherited from C, the terse
  abbreviations that made sense for a human typist and not for an LLM
  writer, and give the public API full words. The raw C externs stay
  private with their symbol names; only what is `pub` is renamed.

Carried from the rounds before, undecided:

- `Part` with its laws proved in Luminus: one spelling for each ratio is
  proved now, and the laws of `part_sum` and `part_of` are not yet. The
  content of an array as a list, always.
- A typed `print`: `fmt` as a closed list of characters and the fields as
  keys; needs `Char` and types from data.
- A variable of a thread, `thread_static`, which `errno` may need.
- `pop` for `Vec`; `rc.lus` and `pool.lus`; lazy iterators.
- Speed: elaborating the leaves of `examples/` in parallel is the one
  lever left above 10% of the run; it costs 100 to 150 MB.
