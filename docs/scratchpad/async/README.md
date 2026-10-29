# Async in Luminus: the merged proposal

Merged from five research tracks at `791ef0b8`: the async surface (`surface.md`, with `probes.md`), the driver contract (`contract.md`), requests and cancellation (`requests.md`), tasks and groups (`tasks.md`) and the audit with its measurements (`audit.md`, with `measurements.md` and `executors.md`). Every conflict between them is settled below with its reason. Nothing in the repository changed.

## 0. The design in one page

- **Machine: 8 fields.** `Args`, `Output`, `State`, `Awaiting`, `Slots`, `SlotAccess`, `start`, `step`. A driver sees a task as `F: const Machine` and `args`. `Needs`, `Cell`, the erased `start`, `first` and `Capturable(Args)` go.
- **Cell: `Frame` inside a parent, `TaskCell` when spawned.** `TaskCell(F, args) = { header: 4 words, result: Output(args), frame: Frame(args) }`. No bell. One slot per callee, later a union of callees.
- **Driver: 5 fields.** `Loop`, `Send`, `open`, `close`, `block_on`. Tickets, `park`, `submit`, `finish`, `try_claim`, `reap`, `claim`, `turn`, `run`, handles, rights, `share`, `merge`, `Later`, `hold`, `event`, `close_event`, `spawn_step` go.
- **Request: one operation with a bound.** `Request(op, bound)`, `Bound(until: u64, shielded: Bool)`. `Op` is `Read`, `Write`, `Accept`, `Connect`, `Ready`, `Notify`, `Sleep`, `Yield`, `Spawn`, `Join`, `JoinNext`, `Cancel`, `CancelAll`. The tree (`One`, `Any`, `Resume`, `Cancel` of a kept leaf), `Raced`, `Later`, `hold`, `Kept` go.
- **A stop is a bit in the task's header, set by a `Cancel` request.** Level-triggered. A request is stopped unless `shielded`. A stopped reply gives every token back and consumed nothing.
- **No waker.** The request is the registration; the driver keys a parked task by its cell address and resumes it through the header's code address.
- **Spawn, join and cancel are requests**, so a step can spawn. Sync code has one entry: `block_on`.
- **Structured concurrency by linearity.** `Future`, `Task`, `Group` are linear. One hole closed: a static cell at the end of `main` holds nothing linear.
- **Group of n seats, no allocation.** `open_group`, `spawn_in`, `join_next`, `release`, `cancel_all`, `shutdown`, `close_group`. 24 bytes beyond the seats for n ≤ 64.
- **One `Host` per task.** `fork_host` and `join_host` externs; `.Spawned` and `.Joined(did)` mean the same on every driver.
- **`Future` is a `1 type`; `Pending` goes.** `e.await` takes any `Future`.
- **Generic async functions.** Type and key binders are parameters of the machine.
- **Deadlines are absolute `u64` nanoseconds.** `Instant` and `Duration` become that integer.
- **std for a server:** `set_nonblocking`, `socket_tcp`, modes on `listen_tcp`, `Accept` gives `.NonBlocking`, `shutdown_write`; `io.lus` with `read_exact` and `write_all`; drivers `inline`, `workers`, `evented`, `ring`.

What it costs and saves, measured by the audit at `791ef0b8`: a spawn and a join on `inline` are about 1680 instructions, 1440 of them a futex syscall with no waiter, which goes; the smallest cell is 24 bytes, 16 of them a bell, which goes; `Request` 72 → 48 bytes, `Step` 80 → 56; a parent awaiting a leaf twice 96 → about 1 byte (estimate); about 1000 of 1843 library lines go.

## 1. Conflicts settled by the merge

| # | Conflict | Decision | Reason |
|---|---|---|---|
| 1 | `Pending` kept (`surface.md`) or `Future` as a `1 type` (`tasks.md`) | **Drop `Pending`.** | Same check (LUS4001 on a dropped `1 type`, checked by `tasks.md`) with one name less, and no clash with Rust's `Poll::Pending`. |
| 2 | Stop as a bell per task (`requests.md`) or a bit in the header (`tasks.md`, `contract.md`) | **Bit in the header; `Bound(until, shielded)`.** | 16 bytes per task saved; only the driver can cancel what the system holds in flight. Level rule and shield kept. |
| 3 | Header on `inline`: 0 bytes (`tasks.md`) or 32 on every driver (`contract.md`) | **32 bytes on every driver.** | A body that spawns prepares the child's cell and names no driver (lang.md 4.11), so `TaskCell`'s layout cannot depend on `D`. `inline` leaves it unused. tokio pays the same 32 everywhere. |
| 4 | No `Loop` at all (audit cut 5) or keep `Loop` (`contract.md`) | **Keep `Loop`, `open`, `close`.** | A program generic in `D` must also run on an evented driver, which has an fd and a ready list. `open`/`close` are 2 instructions and `Loop` is 0 bytes on `inline`. |
| 5 | Spawn from a step: request (`contract.md`) or call through a handle (`tasks.md` draft) | **Request `.Spawn`, typed through an invariant at a `Name`.** | No `Shared`, handles, rights or atomics on one thread; `inline` runs the child inside the perform. One proof step is unprobed (the lambda that opens the invariant); the handle is the fallback if it fails. |
| 6 | Op name for a stop: `.Stop` (`tasks.md`) or `Cancel` (`requests.md` avoided it) | **`.Cancel` and `.CancelAll`**, functions `cancel` and `cancel_all`. | One word for one thing; it is io_uring's `ASYNC_CANCEL`, the word an LLM guesses. |
| 7 | `Fired` or `Rung` | **`Rung`.** | One metaphor with `Bell`, `ring_bell`. |
| 8 | `TaskCell`/`Root`, `Task`/`JoinHandle` | **`TaskCell`, `Task`.** | As `contract.md` settled: the cell a program allocates to spawn; `Task` is C#, Python, Swift, smol's word. |
| 9 | `NoMask` facts as `Machine` fields (audit cut 4) or premises of `block_on` (`contract.md`) | **Premises, bundled in `Own`.** | Keeps `Machine` at 8 fields; the program writes none either way. |
| 10 | A `Host` per task (`tasks.md` T9) | **Adopted.** | The trace of a task is the same on every driver and proofs over a server compose. `threads.lus` already does it. Whether a state keeps `done` erased is left open; nothing needs it yet. |

## 2. The language (lang.md and rationale.md)

### 2.5 Async functions
- `name = async function (binders) -> T`: binders of sort `Type` and `const` binders are parameters of the machine; the rest are `Args`. A generic async function is a function from keys to a machine. (`surface.md` D10)
- A call gives a `Future(F, args)`: its arguments, a `1 type`. Nothing runs. (`surface.md` D5, `tasks.md` N1)
- `e.await` takes any expression of a `Future` type, or a `Request`. (`surface.md` D5)
- Where an `await` stands: a binding, a statement, a block's end, a `match` scrutinee, the base of a projection chain, and a branch or loop body that is one of those. Elsewhere LUS2043, "bind it first". (`surface.md` D6; makes `f().await.x` of the rationale true)
- What a stop cannot keep: a token in a field of a record, and what the driver gives (`Host`, `Mask`, thread). The `Later` case goes. One error per cause, with the fix as code. (`surface.md` D7, D8)
- Recursion stays refused; the error points to a loop over an explicit stack. (`surface.md` D9)
- A step runs on the task's own `Host`: `done` at a step is everything the task did before it.

### 4.2 Effects
- `fork_host`, `join_host` externs; "Threads" described over them. (`tasks.md` T9)
- "What `main` may leave": a static cell holds `.Uninit` or class `*` content. (`tasks.md` T1)
- `Blocking`: `block_on` takes it; `driver.join`, `open`, `turn`, `run` leave the list.

### 4.11 Async functions and drivers
- `Machine`: 8 fields; `StepOf(F, args)` with the families as binders; `Own(F, args, at, state)` bundles the four tokens of a cell. (`surface.md` D1–D3a)
- `Frame` and `TaskCell` with the 4-word header: `link`, `run`, `flags` (ended, stop), `waiter`. (`contract.md` C1)
- Slots by callee; a union of callees later, behind `Slots`. (`surface.md` D4)
- Requests and replies: `Op`, `Bound`, `Request`, `Reply` (one family indexed by the request), `Stopped = Failed | Cancelled | TimedOut`. The one rule of cancel safety. (`requests.md` D1–D3)
- The driver record: `Loop`, `Send`, `open`, `close`, `block_on`. (`contract.md` C4)
- No waker; the driver keys by cell address. (`contract.md` C2, C3)
- Spawning, joining, cancelling: requests; `block_on` the only sync entry. (`contract.md` C5, `tasks.md` T2–T4)
- Groups: `GroupCell`, `Group`, the seven operations, the trace of a group. (`tasks.md` T5)
- Bells: `make_bell`, `end_bell`, `wait_bell`, `ring_bell`, `Rung`; a ring makes a syscall only when someone sleeps. (`contract.md` C6, C7)
- `inline`: 0-byte `Loop` (a `* type` of one constructor counts as `1`, checked); runs a spawned child inside `.Spawn`. `workers`: a thread per task, first step on the new thread, `Thread` handle over `link`. `evented` and `ring`: as in `contract.md` section 4 and `requests.md` D7–D9.
- Time: `u64` nanoseconds, `never`, `after`, `sleep_until`. (`requests.md` D4; section 6 of lang.md)

### Rationale entries that change
"A `Machine` is a record over the driver's `Later`"; "A task's cell is fixed at the state it started with"; "The first state is an erased function"; "`Capturable(Args)` is the step's"; "A driver says what it asks of a task's state" (now `Send`); "The driver gives a step `hold`" (deleted); "A program spawns an async function by its future" (now a request, and `block_on`); "A driver's loops are plain functions" (each driver's own); "The right to use an instance" (replaced by the linear `Task`); "`inline`'s loop state is a byte" (zero bytes); "A request is one leaf or a race of two" (one op with a bound); "Cancel is a request, not a drop" (keeps its reason, gets the rule); "`done` is never kept in a state" (its reason is gone; the choice stays open); "A task's bell" (the bell is a program's primitive). New entries: the fixed header, no waker, the bell protocol, slots by callee, structured concurrency by linearity and the static-cell rule, the stop bit and the shield, groups, error policy belongs to the program, a `Host` per task, `Pending` dropped, the driver `workers`.

## 3. The library

`driver.lus`: `Machine`, `StepOf`, `Own`, `Frame`, `TaskCell`, `Slot`, `Future`, `Task`, `Op`, `Bound`, `Request`, `Reply`, `Wake`, `Step`, `Stopped`, `Driver`, `block_on`, `spawn`, `join`, `cancel`, `GroupCell`, `Group` and its operations, the bell, `start_machine`, `step_machine`. Gone: everything in section 0's "go" lists, plus `Finished`, `Job`, `Done`, `Worker`, `Waiting`, `Idle`, `Nowhere`, `step_child`, the rights law.

`inline.lus`: `block_on` and the perform of each op. `workers.lus`: the value `workers`; `block_on`, `work` instanced at `F`, `.Spawn` as `threads.start`, `.Join` as `threads.join`. `system.lus`: `u64` time, `TimedOut`, `set_nonblocking`, `socket_tcp`, modes on `listen_tcp`, `Accept` gives `.NonBlocking`, `shutdown_write`. `io.lus` (new): `read_exact`, `write_all` returning progress. `effects.lus`: `fork_host`, `join_host`. `evented.lus` + `poller.lus` (new): epoll and kqueue, edge-triggered, chosen by `match target`. `ring.lus` + `uring.lus` (new): io_uring through `syscall` and `mmap`, no liburing. The C of the bell: the three-state word and the inbox push; the per-task futex file leaves the fixtures.

A `channel.lus` (bounded single-producer single-consumer, with an invariant and a model) is a track of its own.

## 4. The compiler

`machine.rs`: no `Needs`, no erased `#start`, `#Children` by callee, `Frame`/`TaskCell`, keys as parameters of the machine (D10), `await` on any `Future` (reads arguments from the value), the five `await` positions, `Future` as a `1 type`. `codes.rs`: one text per cause for LUS2043 and LUS2044, the LUS4001 text for a future on the floor, no cascade of `not checked:` lines. Later: a built-in form for the union of slots (L2).

Defects found by the probes, to fix first: P1 a child with parameters crashes with LUS9003; P2 a child whose result type differs gives LUS2001; P3 a child awaited inside a `loop` fails; P4 a body that is only `child().await` is LUS2043; P5 `e.await.field` and `match e.await` are LUS2043; P6 awaiting a stored future fails; P7 no generic async function (LUS2006 cycle); a request builder with tokens and an equation is LUS2001 (`access'1`); `memory.alloc(T = Task(...))` passes the checker and fails the kernel (LUS7001); a LUS2020 in a loop's `self` also prints LUS9003.

## 5. Order of work

1. lang.md 2.5, 4.2, 4.11 and rationale, in one commit per section.
2. `driver.lus` with `Machine`, `Frame`/`TaskCell`, `Op`/`Bound`/`Reply`, the 5-field `Driver`, `block_on`; `machine.rs` for D1, D5, D6, D10 and the defects; `inline` rewritten; the 24 fixtures on `block_on`. Probe the `.Spawn` lambda first; fall back to a handle if it does not type.
3. `workers` on the new contract; groups; `fork_host`/`join_host`; the static-cell rule and its failing test.
4. `system.lus` additions, `io.lus`; a blocking server test on `inline`.
5. `evented` + `poller`; the server test with k seats, a join with a deadline, a race of two tasks, a parallel map.
6. `ring` + `uring`; the same tests on Linux.
7. Measure: bytes per task and per fd, syscalls per request, N connections against a C epoll server; heap versus wheel for timers decided here.

## 6. Open, and for whom

- Whether a state keeps `done` erased now that the reason against it is gone (trace owners).
- A root or group cell cannot be a local of an async body that awaits (the state moves at each stop); lifting it needs a region of the frame read in place (`surface.md`'s D3 area).
- Whether LLVM removes the `Step` returned by value on real I/O programs (the audit saw it fold on trivial ones).
- Heap versus wheel for timers; epoll or io_uring first on Linux.

## 7. Taste, kept short

`Awaiting` over `Waits`; `Own` as one record over four binders; `spawn_in`, `release`, `open_group`/`close_group`; `Op` over `Operation`; `Reply` over `Completion`; `Yield` over `Pause`; a rotating start for the mask scan; `step` over `resume`/`poll`.
