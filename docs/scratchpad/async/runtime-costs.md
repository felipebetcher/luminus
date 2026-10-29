# Run-time costs a proof could erase: an audit of the language and the library

Tree: branch `research/async-qsadst` at `0bca728`. Compiler: `compiler/target/checked/lus`, built from that tree. Machine: x86_64 Linux, clang 21. Nothing in the repository was changed.

How it was measured. `lus build --emit-ir`, then `clang -O2 -S`. Instruction counts come from `valgrind --tool=callgrind` over 1,000,000 rounds, minus a 10-round run of the same binary. Bytes come from the `malloc` size of `memory.alloc(T = X)` in the IR. Time was not measured. The async part was measured by me. The rest of `std/` was audited by three helpers, and I checked their main claims against the source. The probes are listed at the end.

## 0. The two ranked lists

Ranked by saving per unit of work. The details follow in sections 1 and 2.

**A. Library or compiler only**

| # | Place | Saving | Work |
|---|---|---|---|
| A1 | `system.wait_until` reads the clock when `until = never` (`system.lus:1524`) | one clock read per request with no deadline, on every Read, Write and Accept on `inline` | 2 lines |
| A2 | `mutex.lock` uses `failure = .Relaxed` (`mutex.lus:303`, `:206`) | on arm64, one inline-asm branch with a memory clobber per lock attempt | 2 lines |
| A3 | `inline` polls before each Write and each Accept (`driver.lus:674-687`) | one `poll` syscall and one clock read per write or accept that is ready | about 20 lines |
| A4 | `arc.clone` guesses a count of 1 (`arc.lus:878`) | one failed locked CAS per clone of an Arc that is already shared | about 10 lines and a lemma |
| A5 | Cells zeroed before C writes them (`system.lus` 618, 715, 800, 1227, 1309) | 144 bytes of stores per `file_status`; 16 per `now`, `accept_connection`, `local_endpoint` | extern types and an `alloca` |
| A6 | A `Vec` never says its capacity (`vec.lus:74-91`, `:284-309`) | a push loop goes from 8 to 2–4 instructions per element and vectorizes | facts that only `vec.lus` can write |
| A7 | A frame sums its callees' slots | 120 bytes measured where 88 do; it grows with each kind of child | compiler; `lang.md` 4.11 already allows it |
| A8 | The `.Ok` of a checked multiply loses `nuw` (`lus_backend/src/lower/externs.rs:4007`, `:4105`) | 71 → 60 instructions in a push probe (cold path) | backend |
| A9 | `guess == 0` in the `clone` loop (`arc.lus:882`) | one compare and branch per turn | about 25 lines |
| A10 | `nanoseconds_of` (`system.lus:693-703`) | 3 branches → 0 per `now` | library, plus a POSIX fact on the extern |

**B. Needs a rule of `lang.md`**

| # | Place | Saving | Work |
|---|---|---|---|
| B1 | The step moves its whole state out and back at each stop (`lang.md` 4.11, 2.10) | about 2,070–3,090 instructions per await for a 4 KiB state, against 18; plus `malloc`+`free` per spawn from an async body | large: rule and `machine.rs` |
| B2 | A stopped read must give the buffer back "at its content before" (`lang.md` 4.11) | lets `inline` read first, saving a `poll` per read; `evented` and `ring` cannot be written as specified without it | a rule sentence and `perform` |
| B3 | Every failure reads `errno` and walks a table into a 16-byte `Error` (`lang.md` 6) | about 11 instructions, a call and an indirect branch per failure; 700 bytes of code; 8 bytes in every `Result(T, Error)` | rule and library |
| B4 | The shield is a word of `Bound` (`lang.md` 4.11) | 8 bytes per `Request` and per `Step` (48→40, 56→48) | rule text, library |
| B5 | A `TaskCell` header is 32 bytes on every driver (`lang.md` 4.11) | 32 bytes per cell on `inline`, 24 on `workers` | rule; already weighed in the rationale |
| B6 | Read buffers must be full (`lang.md` 6) | one `memset` of the buffer per buffer made | reverses a recorded trade |
| B7 | `to_integer` always clamps (`lang.md` 5) | up to 6 instructions per float conversion that a fact already bounds | new instruction row |
| B8 | A niche only for a bare address (`lang.md` 5) | `Option(Vec)` 32 → 24 bytes; `Result(Unit, Errno)` one word | layout rule, prelude and `bytes.lus` proofs |
| B9 | Two fences in a row on arm64 (`lang.md` 5 lowering text) | one `dmb ish` per Dekker-style step | peephole; check with herd7 first |
| B10 | `set_nonblocking` is two `fcntl` (`lang.md` 5, variadic binders) | one syscall per call | rule for an erased binder after `...` |

B1 is the largest saving found. A1 to A3 cost the least for what they save.

## 1. Library or compiler only

### A1. A wait with no deadline reads the clock

- **Place:** `system.wait_until`, `std/system.lus:1513-1536`. `driver.ready` (`driver.lus:626`) calls it before every `.Read`, `.Write` and `.Accept` on `inline`.
- **What runs:** each turn calls `now(.Monotonic)` first, then `poll`. With `until = never`, `timeout_to` gives -1 whatever the clock said. The asm of `ready` has the `clock_gettime` before the `cmpq $-1` on `until`. A helper measured `[clock_gettime 1] [poll -1]` for one `wait_until(never)`.
- **Fix:** test `until == never` first and call `wait_for` with -1. This needs no proof. The rationale (6) says a wait with no bound costs "one compare more"; today it costs a clock read more.
- **Saving:** one vDSO clock read per request with no deadline. It also removes a failure path from a wait that needs no clock.

### A2. `mutex.lock` fails at `.Relaxed`

- **Place:** `std/mutex.lus:303` and `:206`.
- **What runs:** a read at `.Relaxed` gets the no-load-buffering branch of `lang.md` 5 on arm64. That is inline asm with a memory clobber after every lock attempt.
- **Fix:** `failure = .Acquire`. It compiles to the same instruction on every target (`casa`, `ldaxr`/`stxr`, `lock cmpxchg`), and the asm goes. The proof does not change.
- **Saving:** one branch and one compiler barrier per lock attempt on arm64. On x86, nothing.

### A3. `inline` polls before a write or an accept

- **Place:** `driver.perform`, `driver.lus:674-687`.
- **What runs:** `ready` (a clock read, then `poll`), then `write_bytes` or `accept_connection`. It is the same for a socket that has room.
- **Fix:** call `write` or `accept4` first, and call `ready` only on `.WouldBlock`. A write gives its buffer back at `cells` whether it ran or not, and an accept holds no buffer. So no fact is missing, and both replies type as today. A read is different: see B2.
- **Saving:** one `poll` syscall and one clock read per write or accept that is ready, which is most writes. A write that would block pays one extra failed `write`.

### A4. `arc.clone` guesses a count of 1

- **Place:** `std/arc.lus:878`, `loop (guess: u64 = 1, ...)`.
- **What runs:** every clone of an Arc that is already shared does one failed locked compare-and-exchange first. In `examples/arc_shared.lus`, `main` has 5 locked CAS where 3 do.
- **Fix:** seed the guess with one relaxed load. A lemma, `found_above`, shows the loaded value is above zero. A prototype checks, and `arc_shared` built against it still exits 28.
- **Saving:** one locked CAS per clone of a shared Arc, about 20–40 cycles.

### A5. Cells that C writes are zeroed first

- **Place:** `file_status` (`system.lus:618`, 144 bytes), `now` (715, 16), `sleep_to` (800, 16; C never writes it under `TIMER_ABSTIME`), `local_endpoint` (1227, 16), `accept_connection` (1309, 16).
- **What runs:** `xorps` and nine `movaps` before `fstat`, and one pair before each of the others. clang keeps them, because the address goes to C.
- **The proof:** take the cell `.Uninit` from `alloca(count = 1)`, and let the extern say what C leaves, `.Init(after)` where the status is 0 and `.Uninit` otherwise. A probe checks and builds today: `clock_gettime`, a test and one load, with no store before. POSIX lets `rmtp` be NULL, so `sleep_to` needs no cell at all.
- **Trust:** the extern then says that C writes the whole struct on success. Linux copies a whole zeroed `struct stat`. This needs checking on macOS.

### A6. A `Vec` never tells its caller its capacity

- **Place:** `vec.new` (`vec.lus:74-91`) gives `Option(Vec(.Nil))` with nothing about `cap`. `push`, `set` and `clear` give back a Vec whose type says nothing of its capacity. A program outside `vec.lus` cannot name the fields, so it calls `grow` before each push (`examples/lend.lus:27`).
- **What runs:** 8 instructions per element in a push loop: compare length with capacity, branch, store, increment, loop test. The loop keeps the `realloc` path, so it does not vectorize. C vectorizes to about 2 instructions per element.
- **The proof:** facts that only `vec.lus` can write, since only it sees the constructor. `new` gives `cap = n` and `len = 0`; `push`, `set`, `clear` and `lend` keep the capacity; an erased lemma ties `len` to `length(items)`; `reserve(extra)` gives `length(items) + extra <= cap`.
- **Saving:** a load, a compare and a branch per push; 2–4 instructions per element once it vectorizes; about 50 instructions of grow path out of the loop.

### A7. A frame sums the slots of its callees

- **Place:** the `Slots` record of a machine, built by `machine.rs`. `lang.md` 4.11 already says "the slots of different machines may share one area, whose size is that of the deepest path". The README of the round lists it as later (L2).
- **Measured:** a parent that awaits `first` then `second`, each with a 32-byte frame, is a 120-byte `TaskCell`. One that awaits only `first` is 88. The two awaits run one after the other, so one area of the larger slot does.
- **The proof:** already in the language: a child ends and empties its slot before the next `.await` starts, and `emptied` takes the slots back whole.
- **Saving:** (k − 1) slots per frame for k kinds of child awaited in turn, at every level of nesting. No instruction changes.

### A8. A checked multiply forgets that it did not wrap

- **Place:** `lus_backend/src/lower/externs.rs:4007` and `:4105`.
- **What runs:** `resize_array` takes `llvm.umul.with.overflow`, then tests the product for 0 to call `malloc(0)`. The extracted value has no `nuw` flag, so LLVM keeps a dead block in `vec.grow`.
- **Fix:** in the branch where the product fitted, emit `mul nuw`. Do the same for the `.Ok` of `add_checked`, `sub_checked` and `mul_checked`. The overflow test is the proof.
- **Measured:** a hand edit of `vpush.ll` goes from 71 to 60 instructions and from 3 `malloc` call sites to 2. All of it is on the cold path.

### A9. `guess == 0` in the `clone` loop

- **Place:** `std/arc.lus:882`.
- **What runs:** `testq`/`je` on x86 and `cbz` on arm64 at every turn. No turn can find 0.
- **The proof:** carry `Lt(0, nat(guess))` through the loop with `found_above`.
- **Saving:** one compare and branch per turn. The x86 loop goes from 7 instructions to 5.

### A10. `nanoseconds_of` tests four things where one compare decides

- **Place:** `std/system.lus:693-703`, on every `now`.
- **What runs:** 21 instructions and 3 conditional branches: two sign tests, a 128-bit `mulq` with its overflow check, and an add with its carry check.
- **The proof:** test `seconds < 18446744073` first; then the checker accepts exact `*` and `+`. A probe checks: 17 instructions, no branch. With a POSIX fact on the extern (`0 <= tv_nsec < 1e9` on success), about 14.
- **Saving:** 4–7 instructions and 3 branches per `now`. That is small next to the clock call.

### Smaller library items

- `vec.grow` checks `cap + cap` for overflow (`vec.lus:211`). `memory.placed` bounds it for elements of 2 bytes or more. 2 instructions, cold.
- `bench/crc.lus:65` zeroes a 1 KiB table that `fill_table` then writes whole. Start it `.Uninit`. One `memset` per run.
- `wait_until` reads the clock again after a `poll` timeout (`system.lus:1530`). An extern fact on `poll` would remove it. It is one read per timed-out wait.
- `now` cannot fail for the library's clock ids: `EINVAL` and `EFAULT` are both excluded. An extern fact removes the test and the cold `errno` path.
- `examples/counter.lus:38` tests at run time that the count is 3, which `bump`'s type proves. `examples/mutex_counter.lus:62` uses a checked add that a ghost bound would make exact.

## 2. Needs a rule of `lang.md`

### B1. The step copies its whole state at each stop

- **Place:** `lang.md` 4.11, "The state of a task": the step moves the state out where it starts and writes the next one back at each stop. Also 2.10: a local with an address lives across an `await` by value, and the step gives it a cell again where it binds it. `machine.rs` lowers both.
- **The rationale's claim:** "one move and one store, as a copyable state costs" (rationale 4.11, "A task's state is a value its frame owns"). That holds for a word, and it holds per word.
- **Measured:** a task that awaits `yield_now` in a loop, 1,000,000 times on `inline`:

  | What the state keeps | Instructions per await |
  |---|---|
  | a counter | 18 |
  | the counter and an `Array(u64, 512)` it reads at a constant index | 2,071 |
  | the same array read at `mine[left % 512]` | 3,090 |

  In the IR, the step function has 1,539 loads and 2,055 stores: the 512 words are moved out, written back, and once more stored to a stack cell so that a variable index has an address. No `memcpy` is called; it is all scalar loads and stores.
- **What runs:** about 4 instructions per 8-byte word of live state at each await, 6 where a value needs a cell. C, and Rust's generators, read the frame in place and touch only what they use.
- **The same rule also costs a heap block per spawn.** A cell that must not move cannot be a local of an async body that awaits (4.11), so a child's `TaskCell` comes from `malloc`. A spawn and a join from an async parent on `inline` measure 356 instructions per round: 93 in the program and 260 in two `malloc` and two `free`, one pair for the root and one for the child. The child's pair is about 130, which is more than all the machinery. The cell also brings a `.None` branch.
- **The proof that erases it:** the frame does not move. A `TaskCell` stays put from the spawn to the join, and a child's slot stays put in its parent's frame while the child runs. So the step can hold the access to `at.state` at its constructor and read and write the fields there. A value that lives across several awaits takes the same offset in every state that holds it, so a stop writes only the tag and what changed. A local with an address gets its cell in the frame and keeps it. A spawned child's `TaskCell` becomes a slot of the parent's frame: its `Task` is linear and is joined before the parent ends, so the slot outlives the child. This is the "region of the frame read in place" left open in the round's README, section 6.
- **What it needs:** in `lang.md` 4.11, a step that reads and writes the state in place instead of `move_out` and a write back, and a frame region for spawned cells and group cells. In 2.10, a local with an address across an `await` that lives in the frame. In the checker, the cut of a sum-typed cell's access at its constructor. In `machine.rs`, the layout of the states with shared offsets.
- **Saving:** O(state) per await falls to O(what is touched): for a 4 KiB state, about 2,000–3,000 instructions per await fall to about 20. It also removes `malloc`, `free` and the `.None` path per spawn from an async body; `prepare` and `block_on`'s write of the first state, which the first step reads straight back; and the cap on what a task can afford to keep by value.

### B2. A stopped read must give its buffer back at its old content

- **Place:** `lang.md` 4.11, "Cancel safety": the reply of a stopped read "gives the buffer back at its content before". The extern `read` (`system.lus:373`) says that on a failure C "may have written some first cells all the same", so nothing says that a failed read left the buffer as it was.
- **What runs on `inline`:** every `.Read` is `clock_gettime`, `poll`, then `read`. This is in the asm of `perform` and `ready`. The order is forced: once `read` has run and failed with `.WouldBlock`, a later timeout must answer `.ReadStopped` with the access at `before`, and no fact gives it.
- **Who else pays:** `lang.md` 4.11 says `evented` calls a read at once and parks the task where it would block. A stop or a deadline on that parked read must answer `.ReadStopped` at `before` after a failed read, and no fact allows it. So `evented` cannot be written as specified; it would have to poll before every read. `ring` hits the same wall: a read cancelled with `-ECANCELED` must hand the buffer back at `before`. A regular file adds two more syscalls. No function gives an `Open(file, .Never)`, so a task reads a file through `set_nonblocking` (two `fcntl`), then `poll`, then `read`. `file_status` already knows `kind`, which could give `.Never`.
- **Two fixes:**
  1. Recommended: a rule change in `lang.md` 4.11. `.ReadStopped` gives the buffer back full, at a content it does not name, and no bytes. A stopped read still consumed nothing from the stream, which is what cancel safety protects. It adds no trust and covers io_uring.
  2. Or an extern fact: a `read` that returns -1 wrote no cell. POSIX says this for `EAGAIN`, and it holds for a buffer that an `Access` proves valid. It is a trust change at the boundary.
- **Without either:** a read with no deadline on `inline` can already read first, since `poll(-1)` never times out and a `poll` failure can be answered as `.Read` with the error. Only a read with a deadline or a stop needs B2.
- **Saving:** one `poll` syscall and one clock read per read that is ready on `inline`, plus two `fcntl` per regular file once `.Never` is given. On `evented` and `ring`, the design becomes writable at all.

### B3. Every failure reads `errno` at once and walks a table

- **Place:** `Error` (`system.lus:28-59`, 30 names and `Other(i32)`), `error_of` (98-141), `last_os_error` (160-168); `lang.md` 6.
- **What runs:** about 14 instructions per failure (two calls, a load, a range check and an indirect jump through a 115-entry table), and 700 bytes per program. Every `Result(T, Error)` is 24 bytes; `Stopped` is 24; `Reply` is 40. In `system_files`, 12 sites read `errno` and 3 use it; clang cannot drop the others.
- **The proof:** carry `Errno(number: i32)` and name it only where a program matches a name, with one constant per name for a direct test (`would_block`). A failure the program ignores then runs nothing. The `.WouldBlock` path of every non-blocking call becomes one compare.
- **Saving:** about 11 instructions and an indirect branch per failure; 8 bytes per `Result(T, Error)` (24 → 16); 700 bytes of code.
- **What it needs:** a rule in `lang.md` 6, and the rationale entry "A failing call gives a named `Error`" edited in place.

### B4. The shield is a full word of every request

- **Place:** `Bound(until: Instant, shielded: Shielded)` (`driver.lus:112`, `lang.md` 4.11). `Shielded` has two constructors, so it is a tag word of 8 bytes.
- **Measured:** `Request` 48 = `Op` 32 + `Bound` 16; `Step` 56; `Shielded` 8.
- **On `inline`:** no instruction. LLVM narrows the field to an `i1` and drops it from `perform`'s arguments, since nothing reads it.
- **The cheaper form:** put the shield in the `Step` tag, `Step = { Done, Wait(want), WaitShielded(want) }`. Every driver already reads that tag to tell `.Done` from `.Wait`, so the shield costs nothing to read, and the request names what it is either way.
- **Saving:** `Request` 48 → 40 and `Step` 56 → 48 bytes. On a driver that keeps a parked request, that is 8 bytes per parked request.
- **What it needs:** the text of 4.11 and the rationale entry "A shield is a field of the bound".

### B5. The `TaskCell` header is 32 bytes on every driver

- **Place:** `Header` (`driver.lus:528`), `lang.md` 4.11. `inline` never writes it, and `workers` uses one word.
- **Measured:** `TaskCell(echo, 7)` is 48 bytes, 32 of them the header. For glibc that is a 64-byte chunk where 32 would do.
- **The rationale weighed it:** "Rejected: a former `D.Header` in the record, which makes every body that spawns name its driver." Since D10, an async function takes its keys as parameters of its machine. A body generic in `D: const Driver` could lay out `TaskCell(F, args, D.Header)`. That does make the spawning body name `D`, which the rationale refused.
- **Saving:** 32 bytes per cell on `inline` and 24 on `workers`. If B1 makes a child's cell a slot of its parent's frame, the saving is in the parent's frame instead of a heap chunk.

### B6. A buffer goes into a read full

- **Place:** `read_bytes` (`system.lus:450`), `receive_bytes` (1361), `write_bytes` (493), `send_bytes` (1404); `lang.md` 6; rationale "A buffer goes into a read full and comes back full".
- **What runs:** `[0; n]` is a `memset` of `n` bytes for each buffer made. A write of `count` cells also owes the cells past `count`.
- **The proof:** a read into `.Uninit` cells. Reading cell `i` then owes `i < count`, which a parser loop already holds; a write owes `FilledCells(take(count, cells))`.
- **Saving:** `n` bytes of stores per buffer made, not per read.
- **What it needs:** it reverses a recorded trade. The two forms can stand side by side as two functions.

### B7. `to_integer` always clamps

- **Place:** `std/floats.lus:353-358`; the row in `lang.md` 5.
- **Measured:** f64 → i64 is 7 instructions plus a constant load, against one `cvttsd2si` in C. f64 → u32 is 5 against 1.
- **The proof:** a `to_integer_exact` that takes the fact that the value is not NaN and that its truncation is in range, lowered to a plain `fptosi` or `fptoui`. The fact is what keeps the result defined.
- **Saving:** up to 6 instructions per conversion.

### B8. A niche only for a bare address

- **Place:** `lang.md` 5, the one-word rule, which holds for a constructor whose one leaf is an address.
- **Measured:** a `Vec` is 24 bytes and `Option(Vec)` is 32. `vec.new` gives `{ i64, i64, i64, ptr }`.
- **The rule:** let a record that holds a `Ref` at a fixed offset use zero there for the other constructor. A `Ref` is never zero (2.10), so the fact is already a rule. Rust's `Option<Vec<T>>` is 24 bytes. The same niche with `Lt(0, number)` makes `Result(Unit, Errno)` one `i32`, as C's `close` gives.
- **Saving:** 8 bytes per stored option of a record with an address, one store and one register.
- **Work:** the most of any item in this list: the rule, the backend layout, `Layout.OneWord` in the prelude, and the `Reads`, `Pads` and `serialize` proofs in `bytes.lus`.

### B9. Two fences in a row on arm64

- **Place:** the arm64 lowering bullets of `lang.md` 5 (lines 11077–11085) and rationale 1756–1758.
- **What runs:** a sequential write followed by a sequential read is `stlr; dmb ish; ldar`. Armv8 orders a store-release before a later load-acquire already.
- **Fix:** a peephole, and the text of section 5. The meaning of a program does not change.
- **Saving:** one full barrier per Dekker-style step.
- **Caveat:** the helper was sure of the `stlr`→`ldar` case and did not check two `ldaddal` in a row. Run herd7 before changing anything.

### B10. Non-blocking mode costs two `fcntl`

- **Place:** `mark_nonblocking` (`system.lus:251-257`), used by `set_nonblocking` and, on macOS, by every non-blocking socket and every accepted connection.
- **What runs:** `F_GETFL`, then `F_SETFL`.
- **Fix:** `ioctl(FIONBIO)` does it in one call. It cannot be declared today: its `int *` goes after `...`, and a token after `...` is LUS6013. The rule needed is in `lang.md` 5: an erased binder or a token after `...` crosses as nothing.
- **Library only, on macOS:** a fresh socket's flags are known, so one `F_SETFL` does it.
- **Saving:** one syscall per call; up to two per accepted connection on macOS.

### Larger changes, small gains

- **The thread block holds the code address of `run`, and the call goes through it** (`lang.md` 4.2, 5). Making `run` a key saves 8 bytes and one indirect call per thread. That is nothing next to `pthread_create`.
- **One `malloc` per thread.** A `spawn_in` that takes a cell the caller owns would remove it, since linearity already proves the thread is joined. It is about 1% of a thread start.
- **`clone` as one add.** It needs a bound on live handles, which the rationale rejected (`rationale.md:1588`).

## 3. The seeds

1. **"A task opens its own `Heap` per child."** Dismissed as a cost. `open_heap` and `close_heap` are tracked functions and produce no code. The heap itself costs nothing. What costs is the `malloc` and `free` of the child's cell: about 130 of the 356 instructions of a spawn and join on `inline`. A result type that carried tokens would not remove it. B1 does, by giving the cell a slot in the parent's frame. A result already holds tokens beside a value of the program, since `4ca8391`.
2. **"`Step` and `Request` are copied at each stop."** Dismissed on `inline`. A task that only yields costs 18 instructions per await, all in registers, with no 48- or 56-byte copy. What is left is the union of the op's fields zeroed for the phi, the `Step` tag test, and one indirect jump through a table on the op tag. Where the step stays out of line (a parent with a child, `step_machine` in `a_child_awaited_twice`), it returns `{ i64, i64, i32, ptr, i64, ptr, i64, i1 }` through an `sret` block: about 8 stores and 8 loads per step. That is small, and no proof removes it, since the driver needs the request at run time.
3. **"`Bound` carries `shielded` as a value."** Confirmed as 8 bytes of every `Request`, with no instruction on `inline`. The cheaper form is B4, the `Step` tag. An erased fact cannot replace it: a stop is a run-time event from another task, so the driver must know at run time which requests a stop reaches.
4. **"The driver reads a stop bit before each request."** Dismissed for `inline`: `perform` never reads the header, and nothing of it is in the asm. On `evented` and `ring`, a stop comes at run time from another task, so one load of the flags per request is needed there.
5. **"A tag or a word that a key or a proof fixes."** Found:
   - the shield (B4) and the header (B5);
   - the second slot of a frame (A7);
   - a whole state copied where it does not move (B1).

   `Wake`'s tag is not one of these: the step's `.Start = got else { match same {} }` lowers to a branch to `unreachable`, and clang removes the test.

## 4. Checked and already tight

- **Async machinery on `inline`:** `open`, `close` and the `Idle` loop are 0 bytes and no code. `Future` holds its arguments and nothing else. `prepare`'s invariant, `Stake`, views, `fork_host`, `join_host` and `Own` produce no code. A spawn and a join no longer ring a bell or make a futex call; the 1,440-instruction syscall of the earlier audit is gone. `run_task` of a `{ n }` child folds to 2 instructions. It is still called through a code address, which LUS5004 forces and which costs what tokio's vtable call costs.
- **Arc:** `new` is `malloc(16)` and two stores. `get` is one load. `drop` is `lock dec`, or `ldaddl` with `dmb ishld` on the last handle on arm64, as in Rust.
- **Mutex:** `unlock` is one store or `stlr`. A mutex is its one `u64`.
- **Lists:** `chain` and `dlist` push, pop and drain match C instruction for instruction.
- **Vec:** `get`, `set`, `lend` and `free` are as `vec.lus:463-479` says. A `get` loop vectorizes.
- **`ord`, `floats` tests and `bytes`:** `ord` calls through a key are direct. `bytes_of`, `pack` and `unpack` produce no code. `copy_bytes` is one `memcpy`.
- **`buckets`:** `key % size` becomes an `and`, through `llvm.assume` of the power-of-two fact.
- **System:** `open_file`'s flags fold to immediates. `Option((file, open))` is one word. `read_bytes`' `convert_checked(got)` is C's own failure test. `alloca(count = 1)` is a fixed alloca. Tokens are absent from every prototype.
- **Benches:** `jump`, `scatter`, `windows` and `crc`'s inner loop are at or below C.

## 5. Defects found on the way (follow-ups)

1. **A `.Read` request awaited in an async body exhausts the checker's memory.** `lus check` grew past 9 GB in two minutes; under a 4 GB cap it aborts in `lus_core::quote::quote_terms`. It happens with a let-else or a `match` on the reply, and with a buffer of 4 bytes as of 64. Repro: `scratchpad/async/rd/main.lus` and `small.lus`. So no async body in the repository can read through a request today.
2. **A child whose state holds an array cannot be awaited.** It fails with LUS4005: "`first.State(ra#0)` holds an array: nothing says its cells are full". Repro: the first version of `scratchpad/async/slots/main.lus`, with an `Array(u64, 64)` local kept across a yield.
3. **A `self` inside a `match` branch after an `await` in a loop** gives LUS2020, "missing `from# = ...`", which names an internal binder.
4. **A heap `TaskCell` kept across awaits in a loop loses its `Alloc`.** It fails with LUS4018, "no `memory.Alloc(f#6)`". The same body without the loop checks. Repro: `scratchpad/async/spawn/main.lus`.
5. **`memory.size_word` of a class-0 type is LUS9003.** For example `Option(Unit)` gives "the checker and the backend give a type two layouts".
6. **A variadic extern cannot give the access to a `Ref` passed after `...`.** So `ioctl`, and `fcntl` with a pointer argument, cannot be declared.
7. **`bench/*.lus` and `bench/report.lus` no longer build.** They write `host: Host`, which is now `Host(done)` (LUS2001).
8. **No function gives `Open(file, .Never)`.** So `.Never` is unreachable, and a regular file reaches a request only as `.NonBlocking` (see B2).

## 6. Probes

All under `/tmp/claude-0/-workspace-luminus/be063890-62d9-5b89-9d27-b7a0210ba81a/scratchpad/`:

- `async/yield/`: 1M yields, 18 per await.
- `async/arr/`: a 4 KiB state. `main.lus` uses a variable index (3,090 per await), `const.lus` a constant index (2,071), `none.lus` keeps it unread.
- `async/spawn/once.lus`: a spawn and a join per round, 356 instructions.
- `async/sizes/`: type sizes.
- `async/slots/`: summed slots, 120 against 88.
- `async/rd/`: the checker blow-up.
- `a/`: the data structures, with patched bench copies, `vpush`, `vpush_nuw.ll` and `pushc.c`.
- `b/`: the concurrency library, with prototypes in `stdx/arc.lus` and `stdx/mutex.lus` and the diffs `arc_clone.diff` and `mutex_lock.diff`.
- `c/`: the system library, with the `LD_PRELOAD` counter `shim/count.c`, `alloca/now.lus`, `nanos/`, `fionbio/` and `sizes/`.
