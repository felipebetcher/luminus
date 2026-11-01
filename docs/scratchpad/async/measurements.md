# Async cost today: step, spawn, join, open/close — `inline` and `threads`

Branch `research/concurrency` at 791ef0b8, compiler `compiler/target/release/lus` as built. Nothing in the repository was changed. Scratch is under `$CLAUDE_JOB_DIR/tmp` (programs in `p/`, builds in `b2/`, scripts `gen.sh`, `count.awk`, `asmcount.awk`).
Machine: arm64 Apple, Apple clang 21. Numbers are for this machine only.

## 0. How the cost was read

- `lus build --emit-ir` writes the IR **before** optimisation (`OUT.ll`); `clang -O2` is then run on it (docs/compiler.md 3.8). So there are three views:
  1. **pre-O2**: IR instructions of the `.ll` the compiler emits (what the code says);
  2. **O2**: `clang -O2 -S` of that `.ll`, the real result, count of asm instructions;
  3. **NI**: the same with `noinline` added to every `define`, so each function stays one function and its own cost shows. Interprocedural dead-argument removal and constant propagation still ran, so NI is a lower bound on a function's cost, not what it costs unoptimised.
- Dynamic: `/usr/bin/time -l` "instructions retired" of a loop of 1,000,000 (inline) or 20,000 (threads) spawn+join rounds, minus the empty-process baseline (10.8M). Retired includes the kernel side of syscalls.
- Programs (all use the fixtures' C file for the bell, `tasks_written_with_await.c`):

| name | task body | awaits |
|---|---|---|
| open_close | no task | 0 |
| zero | `{ 7 }` | 0 |
| pause1 / pause2 | `driver.pause().await` once / twice | 1 / 2 |
| sleep1 | one `driver.sleep(1ms).await` | 1 |
| child0 / child1 | `c().await` where `c` is `{7}` / awaits one pause | 1 child |
| race | `.Any(sleep, sleep).await` then `.Resume(rest).await` | 2 |
| two | pause1 task and a `{9}` task, spawned one after the other | — |

## 1. Bytes of state (measured by `memory.alloc(T = X)` and reading the `malloc` size in the IR)

| type | bytes | note |
|---|---|---|
| `Bell` | 16 | `count`, `waiter` (two u64) |
| `TaskCell`, task `{7}` | 24 | result 8 + bell 16, state 0 |
| `TaskCell`, pause1 / sleep1 / race | 32 | state 8 + result 8 + bell 16 |
| `TaskCell`, child0 (child `{7}`) | 56 | 8+8+16 + slot 24 |
| `TaskCell`, child1 (child awaits a pause) | 64 | 8+8+16 + slot 32 |
| state of a task (`F.State`) | 0 for `{7}`, 8 for pause1 and for race | a tag; nothing is kept across these awaits, and the kept `Later` is erased |
| `Slot` of a child that awaits a pause | 32 | the child's whole cell (state 8, result 8, bell 16) |
| `Future(t, .Args)` | 0 | `Pending` and the equation have no bytes; args are the only content |
| `Leaf` | 32 | |
| `Request(Kept)` | 72 | tag 8 + two leaves 64 (the `Any` case) |
| `Reply(want)` | 72 | same for `.Pause`, `.Sleep` and the race: the layout does not follow the index |
| `Wake` | 80 | tag 8 + `Reply` 72, same for `.None`, `.Some(Pause)`, `.Some(race)` |
| `Step(Kept)` | 80 | tag + `Request` |
| `Kept(leaf)` | 32 | the leaf |
| `Instance(D, inst, thread)`, both drivers | 1 | the `Loop` is a `u8` |
| `Loop` / `Shared` of `inline` | 1 / 1 | `Shared` is one static byte, `@d.0` |
| `Loop` / `Shared` of `threads` | 1 / 1 | same, also one static byte |
| `Handle` | 8 | the `Ref` to `Shared`; `Right` is a token, 0 bytes |
| `Task` on `inline` | 0 | `Finished` is all tokens; `spawn` returns only `(rt, on)` (`{ i8, ptr }`) |
| `Ticket` on `inline` (`NoTicket`) | 0 | no constructor, never built |
| `Waiting` (ticket of `threads`) | 72 | holds the `Request(Kept)` |
| `Job` (what a worker is given) | 88 | |
| `Task` on `threads` = `Worker` | 96 | `Started(thread)` / `Unstarted(Job)` / `Ended` in one sum; it is the by-value `Task` that flows from `spawn` to `join` |
| thread start block (`malloc` in `std.threads.spawn`) | 104 | `Job` 88 + 16; only when a task parks |

`Task` itself cannot be allocated: `memory.alloc(T = Task(inline, inst, cell0))` is accepted by `lus check` and refused by the kernel (LUS7001), see follow-ups. Its size is read from the `spawn` signature instead.

## 2. Instructions

### 2.1 Whole programs, emitted code (clang -O2)

| program | pre-O2 IR instr / funcs | O2 asm instr | `__text` bytes |
|---|---|---|---|
| open_close (both drivers) | 44 / 6 | 2 | 100 |
| zero, inline | 1179 / 40 | 34 | 228 |
| zero, threads | 2255 / 44 | 34 | 228 |
| pause1, inline | 1234 / 41 | 35 | 232 |
| child0 / child1, inline | 1419 / 48, 1474 / 49 | 37 / 37 | 240 (child1) |
| sleep1, inline | 1234 / 41 | 47 | 280 |
| pause2, inline | 1269 / 41 | 355 | 1512 |
| race, inline | 1355 / 40 | 562 | 2340 |
| pause1, threads | 2310 / 45 | 649 | 2688 |
| sleep1, threads | 2310 / 45 | 653 | — |
| child1, threads | 2550 / 53 | 686 | — |
| race, threads | 2431 / 44 | 1047 | 4280 |

Reading it:
- `open` + `close` of either driver is nothing: the whole program is `ret` (2 instructions). The `rt` byte and the `Shared` byte are dead (see 2.4, Q1).
- A task that never asks (`zero`) is folded away completely on both drivers. What remains in `main` is: `malloc(24)`, two stores that zero the bell, `bl lus_wake_event`, `bl lus_wait_event`, the load of the result, `puts`, `free`. Nothing of `spawn_step`, `submit`, `perform`, the state or the step survives.
- A task with one `pause` on `inline` folds as well (35 instr): `perform` of `.Pause` is a constant reply once everything is inlined.
- From two awaits (pause2) or one real leaf with a runtime result (race) the optimiser stops folding and keeps: the step as a state machine, `perform_leaf` (138), `last_os_error` (130, the errno table).
- On `threads` any request makes the worker loop (`thread_entry` 144, park lambda 131) reachable, with `perform_leaf` (138) and `last_os_error` (130): about 540 of the 649 instructions of pause1 are the worker plus the generic leaf matrix, and the leaf matrix is reached by every `threads` program whatever it awaits.

### 2.2 Per function (NI view, asm instr; pre-O2 IR instr in brackets)

`inline`:

| function (std/driver.lus unless noted) | zero | 1 pause | 2 pauses | race |
|---|---|---|---|---|
| `spawn` | 2 (13) | 3 (16) | 3 (15) | 3 (15) |
| `join` | 2 (20) | 2 (20) | 2 (20) | 2 (20) |
| `wait_event` / `wake_event` (tail-jump to C) | 1 / 1 (6 / 2) | 1 / 1 | 1 / 1 | 1 / 1 |
| `spawn_step` (the loop that runs the steps) | 12 (61) | 64 (61) | 64 (61) | 64 (61) |
| the task's step (`T#step#lambda`) | 3 (20) | 39 (60) | 55 (96) | 148 (194) |
| `inline.submit` | — | 24 (8) | 24 | 24 |
| `inline.perform` | — | 115 (129) | 115 | 115 |
| `inline.perform_leaf` (all six leaf kinds) | — | 72 (223) | 72 | 72 |
| `open` / `close` (driver.lus + inline.lus) | 0 / 0 (19+4 / 2+1) | | | |
| `go` (the program: alloc, spawn, join, free) | 24–28 | 24 | 24 | 24 |

`child1` (a parent that awaits a child that awaits a pause): parent step 74 (179), child step 39 (60), plus `step_child` (26) and `step_machine` (27) at pre-O2 that fold into the steps.

`threads` (task that parks, pause1; the same rows as `inline` for `spawn`, `join` and the step):

| function | asm (pre-O2) |
|---|---|
| `spawn_step` | 200 (333) |
| `workers.park` | 157 (264) |
| `workers.work` (the worker loop) | 56 (53) |
| `thread_entry` + `t.thread_entry` | 143 + 5 (225 + 2) |
| `workers.submit` (makes the ticket) | 94 (183) |
| `workers.claim` | 19 (29) |
| `join` | 11 (20) |
| `perform` + `perform_leaf` (shared with inline) | 115 + 72 |

### 2.3 Dynamic, retired instructions per spawn+join round (1M rounds on `inline`)

Baseline subtracted (empty process 10.8M); `nowake` is the same binary with `__ulock_wake` removed from the C file (copy in `tmp/bell_nowake.c`).

| program | with the C bell as is | `nowake` bell |
|---|---|---|
| malloc(24)+free alone, no lus | — | 228 |
| zero | 1681 | 243 |
| pause1 | 1683 | 244 |
| child0 | 1690 | 251 |
| child1 | 1691 | 252 |
| pause2 | 1734 | 296 |

- So everything of `open`, `spawn`, the step, the bell stores, `join`, `close`, once the compiler has folded it, is **about 15 instructions** over `malloc`+`free` for `zero`; one more `pause` await costs about +1; a child await about +8 to +9; the second pause +52.
- The rest, about **1440 retired instructions per round, 85% of the whole**, is the one `__ulock_wake` syscall in `lus_wake_event`, issued every time a task ends, with no waiter (the ring is called unconditionally by `spawn_step`).
- `threads`, 20,000 rounds: `zero` (no request, never parks) about 1885 per round (same code as `inline`, within warm-up noise); `pause1` (parks: `pthread_create`, worker loop, `pthread_join`, bell) **about 92,600 retired instructions per task, 11.5 µs wall**. I did not split that between kernel and user.
- The fold of `pause1` into 1 instruction is an artefact of a whole program the optimiser can see through. A step that hands up a leaf with a runtime reply costs what 2.2 shows (a 39–148 instruction step, `submit` 24, `perform` 115).

### 2.4 The two extra questions of `audit.md`

**Q1. `rt: Instance(D,inst,thread)` (u8) and `on: Handle` (Ref(u8)).**

| where | do they survive? |
|---|---|
| pre-O2 `.ll` | yes. `go(i8, ptr) -> {i8, ptr}`, `spawn(ptr cell, i8, ptr) -> {i8, ptr}`, `join(ptr, ptr) -> ptr`, `close(i8, ptr)`, `open() -> {i64, i8, ptr}` (the `Option` tag, rt, at), `spawn_step(ptr, i8, ptr, ptr step) -> {i8, ptr}`. Seven functions carry them in the `zero` program, and they are phi'd and re-inserted into structs at each call |
| O2 (full) | no. Not one instruction: `rt` is the constant 0 and `on` is `@d.0`, both folded; `open` is a constant, `close` is empty (`ret`) |
| NI (no inlining) | no. Dead-argument elimination takes them out even there: `spawn` is `stp xzr,xzr,[x0,#8]; b spawn_step` (2 instr), `join` is `add x0,x0,#8; b wait_event`; `go` takes no argument. In `threads` also gone from `spawn`/`join` in the asm; `join` takes the pieces of the `Worker` (`x1`, `x2`) instead |
| stores to the static byte | none. Nothing writes `@d.0`; `open` returns the constant address; `Handle`'s `Right` is erased |

So the cost of `rt` and `on` is in the emitted IR (the `.ll` text and compile time), and no instruction or register after `clang -O2`. They are not free at the IR level: seven functions, extractvalue/insertvalue chains, three phis.

**Q2. `ended: Bell` on `inline`.**

| item | cost |
|---|---|
| bytes | 16 per task cell (24-byte cell: 16 are the bell; 67%) and 16 per `Slot` of a child, which is a whole cell |
| instructions in the program | 2 stores to zero it (`str xzr` ×2, `stp` at pre-O2 in `spawn`) + 2 `mov x0` + `bl lus_wake_event` + `bl lus_wait_event`: 6 in `main` of `zero` out of 34 |
| `lus_wake_event` | 6 instructions (`ldaddl` atomic add, then a **tail call to `__ulock_wake`**, a syscall). Always. About 1440 retired instructions, measured |
| `lus_wait_event` | 3 instructions when the count is not 0 (`ldapr; cbz; ret`) and no syscall. It is still a call across the C boundary |
| `join` on `inline` when the task already ended | **yes, it still calls `lus_wait_event`**, every time. `inline` runs every task to its end inside `spawn`, so the bell has always rung before `join`; the call returns after 3 instructions without a syscall. Neither `lus_wait_event` nor `lus_wake_event` is visible to the optimiser (extern, in another object), so neither is removed. `wake_event` also stays: it is the only part with a syscall |
| `make_event`/`end_event` | tokens, no instruction |
| `event`/`close_event` (std/inline.lus, a bell made by a program) | `malloc(16)` + `free` + 2 stores; not on the path of a spawn |

## 3. Where the cost is

1. **Emitted code, as written.** For a task that never asks the emitted IR is 1179 instructions in 40 functions on `inline` and 2255 in 44 on `threads`. About 1000 of them are the I/O surface of `inline.perform_leaf` (223), `system.error_of` (148), `driver.cancelled` (137), `perform` (129), `accept_connection` (64), `read_bytes`/`write_bytes`/`sleep`/`wait_for` (~33 each), the three `failed` copies (25, 19, 19) and so on, which no request of the program can reach. `spawn_step` is 61 (`inline`) and 333 (`threads`). Everything else on the spawn/join path is 2–20 each.
2. **After `clang -O2`.**
   - `inline` and a task that does not ask or asks in a way the optimiser can evaluate: all of it folds, the remaining cost is `malloc` + `free` + the bell calls.
   - `inline` and a real step: the step function (39–148), `spawn_step` (64), `submit` (24), `perform` (115) and `perform_leaf` (72, or 138 with the error table) remain. The generic driver pieces `submit`, `perform`, `perform_leaf` exist once. They take `Request(Kept)` by 11–12 scalars, and the step returns a 12-scalar struct (about 100 bytes), which on arm64 goes back through memory.
   - `threads`: `spawn_step` (200), `park` (157), `work` (56), `thread_entry` (143), `submit` (94), `claim` (19), `join` (11), plus `perform` and `perform_leaf` again, plus a `Worker` of 96 bytes passed by value from `spawn` to `join`.
3. **The bell on `inline`** (see Q2): 1 syscall per task end.
4. **Monomorphisation.** `spawn`, `join`, `spawn_step`, `park`, `work` and `claim` are instantiated **per task** (the compiler names them `_d6`, `_d9`, ...). In the `two` program: `spawn_step` ×2 (64 asm each on `inline`, 234 each on `threads`), `park` ×2 (157), `work` ×2 (56), `claim` ×2 (19), `join` ×2, `spawn` ×2. Shared, not per task: `submit`, `perform`, `perform_leaf`, `try_claim`, `later`, `kept`, `open`, `close`. The reason is that `spawn_step` takes the cell's type (state size, offsets) and is instantiated at each. The step is already passed by pointer, so the per-task copy is not for the step.
5. **Calls through a pointer.** Pre-O2 the step is called through a pointer in `spawn_step` (`%v3(...)` in all four copies) and in `work`, and `thread_entry` calls the run closure through one. After O2: none on `inline` (the single call site is inlined: `blr` 0 in the final asm). On `threads`: 2 `blr` in `pause1`/`two`/`race` (the step in the worker loop and the closure in `thread_entry`). In the NI view `inline` also keeps 1 `blr`.
6. **Dead code the optimiser keeps.** In full `-O2` nothing of `zero`, `pause1`, `child` on `inline` is left over. It does keep what a request can reach: `last_os_error` (130 instr, an errno switch table) in every program that can sleep or read, and `perform_leaf` (138) with its `accept`, `read`, `write`, `poll`, `nanosleep`, `setsockopt` calls and the two `bswap`s in every `threads` program that parks a task, whatever the task awaits (the worker performs requests of any kind). In pause1 on `threads` these two functions are 268 of 649 instructions and 2688 `__text` bytes; in `race` on `threads`, 4280.

## 4. Checker cost (bench.sh)

`compiler/bench.sh` was **not run**: its second line is `cargo build --release --quiet` (not allowed here) and it writes `target/bench/now` in the repository. It also checks all of `std` and `examples` as one run, so it cannot isolate the async files. I ran its own measurement (`/usr/bin/time -l` around `lus check --timings`, 3 runs, lowest instruction count) on the same binary with the same roots, on one set of paths at a time. A `check` of a file includes every file it imports, so only differences between rows are the cost of a file. Dependencies of `driver.lus`: memory, effects, invariant, ghost, system (and what they import).

| run | instructions | time | statements | unfoldings | candidates | terms in store |
|---|---|---|---|---|---|---|
| `bench.sh` paths: `std` + `examples` | 103.5 G | 4.28 s | 8530 | 508k | 22.6k | 262k |
| `std` alone | 93.5 G | 3.81 s | 7012 | 418k | 10.3k | 198k |
| dependencies of driver (memory, effects, invariant, ghost, system) | 5.07 G | 0.25 s | 3670 | 84.5k | 2.3k | 58.9k |
| + `std/driver.lus` | 7.85 G | 0.37 s | 4062 | 131k | 2.95k | 69.0k |
| `std/inline.lus` (with driver) | 8.40 G | 0.38 s | 4169 | 146k | 3.1k | 73.6k |
| `std/threads.lus` alone | 3.28 G | 0.15 s | 3081 | 60k | 81 | 41.1k |
| `std/workers.lus` (with inline, threads, driver) | 12.61 G | 0.57 s | 4328 | 177k | 3.5k | 79.1k |
| the four together | 12.61 G | 0.58 s | 4328 | 177k | 3.5k | 79.1k |
| fixture `tasks_written_with_await` (inline) | 12.11 G | 0.59 s | 4872 | 212k | 5.5k | 108k |
| fixture `tasks_written_with_await_on_threads` | 16.39 G | 0.78 s | 5031 | 246k | 5.9k | 113k |
| my `pause1_inline` / `race_inline` | 8.96 G / 9.20 G | 0.41 / 0.43 s | 4295 / 4344 | 158k / 162k | 3.4k / 3.5k | 78.0k / 79.6k |

Marginal costs (difference of two rows):

| file | instructions | time | statements | unfoldings | terms |
|---|---|---|---|---|---|
| `std/driver.lus` over its dependencies | 2.78 G | 126 ms | 392 | 46.6k | 10.1k |
| `std/inline.lus` over driver | 0.55 G | 12 ms | 107 | 14.8k | 4.6k |
| `std/workers.lus` over inline + threads | 4.17 G | 185 ms | 144 | 30.7k | 4.8k |
| fixture `..._with_await` over inline | 3.72 G | 207 ms | 703 | 66.5k | 34.2k |
| fixture `..._on_threads` over workers | 3.78 G | 206 ms | 703 | 69k | 34.3k |
| a one-await task + spawn/join (`pause1_inline`) over inline | 0.56 G | 26 ms | 126 | 11.7k | 4.4k |
| the race task (`race_inline`) over inline | 0.80 G | 41 ms | 175 | 16.5k | 6.0k |

- The four async files together, with all their imports, are **12.6 G of the 103.5 G** (12%) of the bench.sh check and 0.58 of 4.28 s. Of that, 5.07 G is the dependencies (memory, effects, system, ...), which the rest of `std` needs anyway.
- `workers.lus` costs 4.2 G for 144 statements: about 5 times `inline.lus`'s instructions per statement (29 M against 5 M). The extra is in unfoldings (30.7k) and in "types and holes" (542 vs 358 ms of the total), not in the kernel (21 vs 17 ms).
- In every row the time is "types and holes" (elaboration and checking), the kernel is 4–10% (`driver`: 336 ms vs 28 ms; fixture: 509 vs 72 ms). Counts of work that stay equal across the async rows: atoms compared 1810, match walks 526–583 (the files hardly add any), goals asked 108.
- Each fixture adds about 700 statements, 66–69k unfoldings and 34k terms to the store, three async fns each (naps, race, parent), which is the cost of the machine the checker builds per async function (states, `Asks`, `Kids`, cell, step). A single async function adds about 0.56 G (pause1) to 0.80 G (race): 126–175 statements, 12–17k unfoldings, 4.4–6.0k terms.
- `--timings` prints one block per run; each file's block is in `tmp/t_*.txt`.

## 5. Follow-ups found on the way (not part of the task)

- **core/kernel disagreement.** `memory.alloc(T = Task(inline, inst, cell0))` inside a function with the signature of `go` passes `lus check` and is refused with `LUS7001: the kernel refuses a definition the checker accepted: a class written on a type does not fit the type`. `Task` is `tracked`; `NoTicket` in the same position gets the right LUS2019 from the checker. Repro: `tmp/p/probe_inline.lus` with the `Task` entry restored (an `alloc` of `Task(inline, inst, cell0)`, with `cell0` from `memory.alloc(T = t.Cell(Kept, .Args, t.start(Kept, .Args)))`).
- **internal error.** A program with a first error (LUS2020 on `root`, bare name in a loop's `self`) also prints `LUS9003 an id that this store does not hold` at `main`. Repro: `tmp/p/many_zero_inline.lus` at the first version, with `self(left = left - 1, rt = spawned, on = reaped, root, may, heap)`.
- **`lus_wake_event` makes a syscall at every task end**, with no waiter: see 2.3/Q2. 85% of the retired instructions of a spawn+join on `inline` on this machine.
- `Reply` and `Wake` have the same size (72, 80) for every index, including `.Pause`, so a `Wake` handed down by value is 80 bytes where the reply carries a `Unit`.
- `lus build` with `-o` and no C file for the bell fails to link with undefined `_lus_wait_event`/`_lus_wake_event`; the fixture's `.c` has to be given as an `INPUT`. (Expected by the docs; noted because a program that only uses `std.driver` hits it.)

## 6. Commands

All from `/Users/me/dev/luminus-wt/concurrency/compiler`, with `P=$CLAUDE_JOB_DIR/tmp/p`, `B=$CLAUDE_JOB_DIR/tmp/b2`, `C=$PWD/tests/build/tasks_written_with_await.c`.

```
# generate a program: gen.sh VARIANT DRIVER  (open_close zero pause1 pause2 sleep1 child0 child1 race; inline|threads)
cd $CLAUDE_JOB_DIR/tmp && ./gen.sh pause1 inline         # writes p/pause1_inline.lus

# check, build with the IR kept, run
./target/release/lus check --root std=../std $P/pause1_inline.lus
./target/release/lus build --root std=../std --emit-ir -o $B/pause1_inline $P/pause1_inline.lus $C
$B/pause1_inline

# (1) pre-O2 instructions per function; total and count of functions
awk -f $CLAUDE_JOB_DIR/tmp/count.awk $B/pause1_inline.ll | sort -rn | head
# (2) after -O2: IR, and asm
clang -O2 -Wno-override-module -S -emit-llvm -o $B/x.O2.ll $B/pause1_inline.ll
clang -O2 -Wno-override-module -S -o $B/x.s $B/pause1_inline.ll
awk -f $CLAUDE_JOB_DIR/tmp/asmcount.awk $B/x.s | sort -rn      # asm instr per function
# (3) no inlining: every define gets `noinline`
sed -E '/^define/ s/ \{$/ noinline {/' $B/pause1_inline.ll > $B/x.ni.ll
clang -O2 -Wno-override-module -S -o $B/x.NI.s $B/x.ni.ll
awk -f $CLAUDE_JOB_DIR/tmp/asmcount.awk $B/x.NI.s | sort -rn
size -m $B/pause1_inline | awk '/Section __text/'              # bytes of code

# whole-run summary line per program: $CLAUDE_JOB_DIR/tmp/measure.sh NAME   (reads $B/NAME.ll and the binary)

# dynamic: many_*.lus are the loops (1,000,000 rounds on inline, 20,000 on threads), without the puts
./target/release/lus build --root std=../std -o $B/many_zero_inline $P/many_zero_inline.lus $C
/usr/bin/time -l $B/many_zero_inline 2>&1 >/dev/null | awk '/instructions retired/'
clang -O2 -o $B/empty $CLAUDE_JOB_DIR/tmp/empty.c; /usr/bin/time -l $B/empty 2>&1 | awk '/instructions retired/'   # baseline
# same with the bell without the wake syscall
./target/release/lus build --root std=../std -o $B/many_zero_inline_nw $P/many_zero_inline.lus $CLAUDE_JOB_DIR/tmp/bell_nowake.c

# sizes: probe_inline.lus / probe_threads.lus allocate one value of each type; the sizes are the mallocs in order
./target/release/lus build --root std=../std --emit-ir -o $B/probe_inline $P/probe_inline.lus $C
grep -o "@malloc(i64 noundef [0-9]*)" $B/probe_inline.ll        # in the order of tmp/probe_inline.names

# the check, as bench.sh measures it (same binary, same flags, no cargo, nothing written in the repo)
/usr/bin/time -l sh -c "exec ./target/release/lus check --timings --root std=../std --root examples=../examples ../std ../examples >/dev/null 2>$CLAUDE_JOB_DIR/tmp/t_all.txt"
for f in driver inline workers; do /usr/bin/time -l sh -c "exec ./target/release/lus check --timings --root std=../std ../std/$f.lus >/dev/null 2>$CLAUDE_JOB_DIR/tmp/t_$f.txt"; done
# take the line "instructions retired" and the "count ..." lines of the t_*.txt; the lowest of 3 runs is used above
```

## Benchmark targets (final comparison)

The round's final numbers put Luminus beside two reference programs, not one:

- **C**, hand-written on the platform's poller (epoll on Linux, kqueue on macOS).
- **Rust**, on `tokio`, which shares the stackless state-machine, poll-based,
  library-executor model. This is the closer architecture, so the diff isolates
  what the proofs buy: no waker (parked by cell address), no per-task heap cell
  (the child cell lives in the parent frame), no atomic refcount where a proof
  ties ownership, smaller machines from state-in-place and linked-field erasure.

Match executor for executor:

| Luminus | C | Rust |
|---|---|---|
| `inline` | a straight call, no poller | `futures::executor::block_on` |
| `evented` | one-thread epoll/kqueue loop | `tokio` current-thread |
| `workers` | a thread pool | `tokio` multi-thread |

Read instructions retired (callgrind) and bytes of state per round, not wall time.
On the shared state-machine path the expectation is Luminus <= Rust: we start from
the same machine and subtract the runtime parts the proofs make unnecessary. A round
where Luminus sits above tokio points at a runtime cost a proof should have erased.
