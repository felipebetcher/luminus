# Tasks, groups and requests: one proposal for the async library

This proposal merges two research tracks:
- tasks and what combines them (`tasks.md`);
- what a task asks of a driver: requests, replies, I/O, cancellation (`requests.md`).

It also takes positions on the parts that touch tasks of three other sessions:
- `surface.md`, the async surface;
- `contract.md`, the driver contract;
- `audit.md`, the audit of the library (with its measures in ).

The audit's cuts 1 to 4 and 6 are integrated. Cut 5 is settled in C1. Cut 7 is `requests.md`'s R1.

It was written at `791ef0b8`, and no file of the repository changed. Small programs were checked with `compiler/target/release/lus check`. Two surveys back it:
- : Trio, anyio, asyncio, Kotlin, Swift, Java, .NET, Go, Erlang, libdill;
- : Rust scoped threads and tasks, tokio, `FuturesUnordered`, embassy, RTIC, maitake, Zig `std.Io`.

Each decision says what is proposed, why, who does what, what was rejected, and what changes in `lang.md` and `std/`. Section 12 says which conflicts the sessions settled between themselves, and which are left for the integrator.

## 0. The decisions in one page

**Requests (`requests.md`)**
1. **A request is one operation with a bound.** It is `Request(op, bound)`, where `bound = (until, shielded)`. `until` is an absolute `u64` deadline in nanoseconds, and `shielded` says whether a stop reaches the request (R4). The tree goes: `One`, `Any`, `Resume`, `Cancel`. So do `Raced`, `Later`, `hold` and `Kept`. (R1)
2. **A timeout and a stop are ways a request ends.** The reply is `.TimedOut` or `.Cancelled`, the tokens come back, and nothing was consumed. Every request gets exactly one reply, and the reply is built only after the system is done with the buffer. (R2, R3)
3. **A stop is level-triggered, and it is the driver's.** `cancel(task)` is a request: the driver sets a bit in the task's header, and cancels what the task has in flight. A request is stopped unless its bound says `shielded`. This changes `requests.md`'s D5, which put a stop bell of 16 bytes in every cell. (R4)
4. **There is no n-way wait at the operation.** n-way waiting is at the task level: an ended mask and a waiter word, answered by one `.JoinNext` (T5). (R5)
5. **One `Op` type serves readiness and completion.** Server and client additions go into `system.lus`, and two drivers are planned: `evented` and `ring`. (R6, R7)

**Tasks (`tasks.md`)**
6. **Structured concurrency is not a new rule.** It follows from linearity: `Future`, `Task` and `Group` are linear, and a cell that holds a resource cannot end. One hole is closed: at the end of `main`, a cell of static memory must hold nothing linear. (T1)
7. **A step can spawn and join, and both are the driver's.**
   - `spawn` and `join` are requests the driver answers. `.Spawn` is answered at once with the `Task`. `.Join` is answered when the task ends, with the cell's accesses, and it has a bound: a timeout of a task is a join with a deadline.
   - A task has no end bell. The audit measured that bell as 85% of a spawn and a join on `inline`, and as 16 of the 24 bytes of the smallest cell.
   - Sync code reaches tasks only through `block_on`.
   - The `Op` carries a spawn in `contract.md`'s typed form: an invariant at a `Name` holds the cell's typed tokens (C1). One step of its proof is not yet probed. (T2, T3)
8. **The library for tasks is small.**
   - One task: `Task`, `spawn`, `join` and `cancel`. `spawn_step` and `reap` leave (audit, cut 2).
   - A `Group` of n seats is laid out with no allocation. Its operations are `open_group`, `spawn_in`, `join_next`, `release`, `cancel_all`, `shutdown` and `close_group`. A `join_next` with `until = 0` is the try form.
   - There is no `Seats`, no intra-task `join!` or `select!`, and no `run`. (T4 to T8)
9. **Each task has its own `Host`.** `spawn` writes `.Spawned`, and `join` writes `.Joined(did)`, where `did` is the whole trace of the task. It is the same on every driver, and the same as `threads.spawn` and `threads.join`. The trace of a group is one `.Spawned` per `spawn_in` and one `.Joined(did_i)` per `join_next`. (T9)
10. **Names.**
    - The driver value `threads` becomes `workers`. The module `std.threads` stays.
    - `Pending` goes: `Future` is a `1 type`.
    - `reap` goes, as `spawn_step` does (the audit's cut 2), and so does `step_child`.
    - The bell keeps one word for all its parts: `make_bell`, `wait_bell`, `ring_bell`, `end_bell`. `Event` is taken by the trace.
    - Dead names go: `Idle`, `Nowhere`, and `Loop` and `Shared` of `workers.lus`.
    - The records that carried an ended cell's tokens go (`Finished`, `Job`, `Done`, `Worker`, `Waiting`), with `claim`.
    - From `requests.md`: `Leaf` → `Op`, `Answer` → `Reply`, `Pause` → `Yield`. (N1, N2)

**What this costs**
- A task costs its root cell: frame, result, and the driver's header.
- The header is 0 bytes on `inline`, which runs a spawned task to its end inside `.Spawn`. On a loop driver it is 4 words, 32 bytes: `link`, `run`, the flags (ended, stop), and `waiter`, who waits for the end. With the two bells, the root carried 48 bytes; tokio's header is the same 32.
- The bell and its system call at every task end go.
- A `Task` handle is 0 bytes on `inline`.
- A group of n ≤ 64 adds 24 bytes to its seats.
- No call allocates.

**What is lost**
- Two operations in flight in one task. Section R5 says why this is no loss.
- A root cell cannot be a local of an async body that awaits, because the state moves at each stop. Section 11 has the cost of lifting this.

## 1. What an LLM cannot write today, and why

Checked in the code at `791ef0b8`.

- **No server, and no spawn from a task.**
  - `driver.spawn` and `driver.join` take the thread's `Blocking` and the `Instance` (`std/driver.lus` 819, 888). A step holds neither (lang.md 4.11), so no async body can spawn or join.
  - An accept loop is therefore impossible on top of what `requests.md` found: no call gives a `.NonBlocking` listener, and `Accept` gives a `.Blocking` connection.
- **No wait on more than two things.** A request is one leaf or a race of two. The kept loser lives only until the next `await` (LUS2044, `contract.md`'s check).
- **No timeout of a task, and no cancel of a task.** `.Cancel` exists only for a kept leaf.
- **The trace of a task is split, and differs by driver.**
  - On `inline`, the whole task runs inside `spawn`, so its events land in the `_` of `spawn`.
  - On `threads`, the first step runs on the spawning thread, which puts its events in the `_` of `spawn`. The rest is in the `.Joined(did)` that `threads.join` writes inside `D.reap`.
  - Generic code sees `append(_, done)` either way, and no proof can read what a task did.
- **Linearity has one hole.** `main` may leave a cell of static memory whose content is linear. The probe stored a `1 type` value into a static `Option` cell and returned from `main`: `lus check` accepted it. A `Task` stored there is a detached task.
- **Names.**
  - The driver value `threads` (in `workers.lus`) clashes with the module `std.threads`. `workers.lus` imports the module as `threads_of` to work around it.
  - `Pending` means "not ready yet" in Rust (`Poll::Pending`), and here it means "work not started".
  - `reap` hides that it is a non-waiting `join`.
  - `inline.lus` exports `Idle` and `Nowhere`, which nothing uses.
  - The five fields of an ended task are spelled out six times in `driver.lus`, `inline.lus` and `workers.lus`.

## 2. Requests and replies (from `requests.md`)

This part is `requests.md`'s, kept whole in substance. The full text is in . What follows is what tasks depend on.

### R1. A request is one operation with a bound

```
pub Op = type {
    pub Read(...), pub Write(...),                       // as today's Leaf
    pub Accept(file: Descriptor, open: Open(file, .NonBlocking)),
    pub Connect(file: Descriptor, open: Open(file, .NonBlocking), to: Endpoint),
    pub Ready(file: Descriptor, waits: Waits, open: Open(file, waits), free: Free(waits), interest: Interest),
    pub Notify(ev: Ref(Bell), listen: Listen(ev)),
    pub Sleep,
    pub Yield,
};
pub Bound   = type { pub Bound(until: u64, shielded: Bool) };    // R4 changes `requests.md`'s `stop` bell to the driver's bit
pub Request = type { pub Request(op: Op, bound: Bound) };
pub Reply   = type (want: Request) { ... };              // one family indexed by the request
```

**Why.** The tree gave a task two operations in flight, but only until the next `await`. Its real uses are a timeout and a stop, and a bound says both in one request.

**Cost.** `Request` drops from 72 to 48 bytes and `Step` from 80 to 56 (measured with `memory.size` by `requests.md`). `Later` leaves `Machine`, `State`, `Asks`, `StepOf`, `Slot`, `Driver` and `Running`.

**Projects.**
- io_uring: one op, plus `LINK_TIMEOUT` and `ASYNC_CANCEL`.
- Go: `ctx` carries a deadline and a cancel.
- Zig: `Io.Timeout` is a field of the operation.

**Rejected.**
- Keeping the tree, which threads `Later` through seven types for something two tasks do.
- `Any` as `when_any`, which costs a cancel of the loser at every turn of a loop: one SQE and one CQE on io_uring.
- Flat tickets, which need a ticket in a state (LUS2044).

### R2, R3. Ending by a deadline or a stop, and why cancel is safe

`Stopped = Failed(error) | Cancelled | TimedOut`. A stopped reply has `fresh = .Nil`, and the buffer is as it was: the type of `Reply.Read` says so.

The one rule, on every driver:

> Every request gets exactly one reply. The reply is built only after the system no longer touches the buffer. Every reply gives the tokens back.

A task cannot be dropped while a request is out:
- the request is in the state;
- the state is in a cell;
- the cell comes back only through `join` (T3).

### R4. A stop is a level, and it is the driver's

**Proposed.** This changes `requests.md`'s D5. The level rule and the shield stay; the bell in the cell goes.

- `cancel(task)` sets a stop bit in the driver's header of the task. If the task is parked, it wakes it the way that driver wakes a task:
  - `inline`: nothing to wake, since a task runs to its end inside `.Spawn`;
  - `workers`: the worker's doorbell;
  - `evented`: the loop's eventfd or `EVFILT_USER`;
  - `ring`: `ASYNC_CANCEL`.
- The driver reads the bit before it performs a request. A task whose bit is set gets `.Cancelled` at once, with nothing done. This is the level rule, Trio's ("a cancelled scope must stay cancelled").
- `Bound = (until: u64, shielded: Bool)`. A shielded request is not stopped. Cleanup writes `shielded = .True`, and that shows in the text.

**Why it changes D5.**
- The audit measured the cost of a bell in a cell: 16 of the 24 bytes of the smallest cell, and a C futex file linked into every program.
- A stop bell per task would put that cost back for a signal that only the driver reads. A bit in the driver's header costs nothing on `inline` and one word on a loop driver.
- The driver needs no token to read its own header. The right to stop is the `Task` itself: `cancel` takes it and gives it back.

**What it loses.** A request cannot name some other bell as its stop. A program that wants "stop when the configuration changes" cancels the task when the configuration changes. The bell stays a program's primitive (`Notify`).

**Projects.** Trio and Kotlin keep the cancel flag in the task or scope object, not in a separate event. Rust's `AbortHandle` and maitake's `cancel` set a bit in the task's header.

### R5. n-way waiting is at the task level

Two I/O operations in flight in one task are lost on purpose:
- a duplex connection is two tasks, as in tokio and Go;
- the only uses of `.Any` in the repository race a sleep against a sleep.

Waiting on n tasks is one request over a mask (T5). This decision is the hinge between the two tracks. Requests stay small because tasks are cheap: a task is one cell the program already owns.

### R6, R7. Operations, std additions and drivers

- **`Op`.** It is completion-shaped, plus one readiness op (`Ready`).
- **Time.** Deadlines are absolute `u64` nanoseconds. `never` is `u64::MAX`.
- **`system.lus` gains:**
  - `set_nonblocking`;
  - a mode on `listen_tcp`, and a new `socket_tcp`;
  - `Accept` gives `.NonBlocking`;
  - `shutdown_write`.
- **`std/io.lus`** gains `read_exact` and `write_all`, which return their progress.
- **Drivers.** `evented` (epoll and kqueue, edge-triggered) and `ring` (io_uring). For the names, see `requests.md` D10.

## 3. Structured concurrency

### T1. It follows from linearity. One hole is closed

**Proposed.** No new rule. A task out at the end of a scope is the usage error of a token. The chain:

1. A `Future` is a `1 type` (N1). A future never awaited and never spawned is LUS4001.
2. A `Task` is a token (the driver's `Running`, which holds the cell's accesses). It is joined, or LUS4001.
3. A `Group` is a token. It closes only when no seat holds a task.
4. The cell a task runs in cannot end while the task holds its accesses:
   - `free` asks `.Uninit` (lang.md 4.2);
   - a local's cell asks `.Uninit` or a `*` content at its `}` (LUS4006).
5. A cell that holds a `Task` or a `Group` cannot be freed either, for the same reason.

The one gap is static memory at the end of `main` (section 1). **Rule change, lang.md 4.2, "What `main` may leave":** a cell of static memory left at the `}` of `main` holds `.Uninit` or a content of class `*`, the condition LUS4006 already asks of a local's cell.

- This costs nothing at run time.
- A program that keeps a resource in static memory takes it out before `main` returns.
- The `Exited` path is unchanged: the process ends, and the system reclaims threads and rings.

**What this gives, in the terms of the field.**
- **Smith's "black box rule".** A function that returns with a task still running says so in its result type: it returns the `Task` or the `Group`. A group passed to a helper comes back in the helper's result. So the argument between Smith ("passing makes spawning visible") and Sústrik ("passing breaks the guarantee") does not apply here: the group is passed and comes back, and both are in the types.
- **The scoped-task trilemma (withoutboats).** A child here borrows (an `Access` in its arguments), runs in parallel (on `workers`) and runs concurrently, all at once. The parent holds no access while the `Task` is out, and the `Task` cannot be forgotten. The survey (A.3) records boats and Niko saying exactly this of undroppable handles. Rust's 2026 `!Forget` goal keeps implicit destructors, so it does not reach it.
- **Early exits are checked, with no unwinding.** Every path of a body that holds a `Task` joins it, or LUS4001 names the path. Rust's open question about panics has no counterpart: `Exited` ends the process (lang.md 4.2).

**What linearity does not give** (survey, A.3 and D.3):
- **A stop.** `cancel` sets the driver's stop bit (R4).
- **Termination.** A task that never ends hangs its join. Safety only, as settled.
- **A free join.** The join is a request, and someone drives it.

**Projects.**
- Trio, Kotlin, Swift and Java enforce the scope at run time or lexically: `async with`, a closure, try-with-resources.
- Rust `thread::scope` blocks in a closure that owns the join.
- None of the surveyed systems enforces the join in its types (survey D.3).

**Rejected.**
- A lexical scope form, a block that waits for its children. It is a language form for what linearity already says, and it would forbid returning a running task, which a helper that starts work for its caller needs.
- A runtime count of live tasks on the instance (`contract.md` removes it too). The count costs an atomic on each spawn and each join and proves nothing the tokens do not.

**Changes.** lang.md 4.2, "What `main` may leave". rationale.md 4.2 gets one entry: the reason is the leak the probe showed.

### T1a. Error policy belongs to the program

There are no exceptions. A task's result is a value, often a `Result`.

- "First failure cancels the siblings" is three lines: on a failed result, `cancel_all`, then `join_next` until the group is empty.
- "Supervisor" is the absence of those three lines.

**Projects.** Errgroup with `WithContext` cancels on the first error, a plain Swift `TaskGroup` does not, and Kotlin names the second `supervisorScope`. Each is a policy over the same two operations.

**Rejected.** A policy object on the group, Java's `Joiner`. It needs a predicate on a generic result, and it hides control flow the reader should see.

## 4. Spawn and join

### T2. `spawn` is the driver's, and runs no step of the spawner

**Proposed.** `spawn` hands the task to the driver, and the driver answers with a `Task`. The future is consumed: its arguments move into the first state. The task's first step runs where the driver runs steps, never inside the spawner's step. `contract.md` makes this a request, and that is the preferred form:

```
(task, host: Host(.Cons(.Spawned, done))) = driver.spawn(fut, at = cell).await      // a .Spawn request
```

What each driver does with a `.Spawn`:
- **`inline`** runs the child to its end right there. It performs the child's requests with its own `Blocking`, as it does today inside `spawn`, so it needs no queue and no bytes. The `.Join` that follows is answered at once.
- **`workers`** starts the child on a thread (the audit's cut 6: the first step runs on the new thread).
- **`evented`** and **`ring`** push the child on their run queue.

In sync code, `spawn` is not called: `block_on` does it.

**Why.**
- A server's accept loop is a task that spawns, so spawning from a step is required. A step holds no `Blocking` and no loop. The driver, while it answers a request, holds both.
- Through a request, `inline` stays as it is: 0 bytes, no queue (`requests.md`, D9). No `Shared`, `Handle` or rights are needed (audit, cut 5; `contract.md`), and no atomics on one thread.
- `spawn` never runs user code in the spawner's step, so its trace is `.Spawned` and nothing else (T9).

**Cost.** One stop per spawn: a state write, a `Step` returned, a dispatch. Then the driver's own push: nothing on `inline`, one store on a loop, one CAS on a pool. No allocation: the root cell is the program's (embassy's `TaskStorage`, libdill's `bundle_go_mem`).

**The fallback, if C1 rules out the request:**
- a call `spawn(fut, at, on)` through a handle that is one plain word, `Ref(D.Shared)`, with no rights;
- `inline` then needs a FIFO run queue: 8 bytes of link per task and two stores per spawn. It also parks a task on a `Notify` of a bell that has not rung, and runs the queue until it rings. Without the queue, generic code that spawns from a task does not compile on `inline`.

**Projects.**
- Lazy: tokio, embassy, Kotlin's default dispatch and Swift enqueue, and never poll inside `spawn`.
- Eager: JavaScript and .NET run synchronously up to the first `await`. Kotlin offers it as `UNDISPATCHED`.
- `inline`'s answer is eager, but run by the driver, which has the right to block.

**Rejected.**
- Today's `spawn` and `spawn_step`, which take `Blocking` and an `Instance`, so no step can call them.
- `spawn_step` as a public name. A hand-written `Machine` goes to `spawn` (audit, cut 2).

### T3. `join` is the driver's, with a bound

**Proposed.**

```
join(task, bound).await -> Result(
    (host: Host(.Cons(.Joined(did), done)), value: 0 F.Output(args), result: Access(at.result.ref, .Init(value)), ...the cell's other accesses...),
    (task, why: Stopped))
```

- `join` is a `.Join` request. The driver answers it when the task ends, with the cell's tokens, which its loop holds then. There is no end bell in the cell and no `claim` (audit, cut 3; `contract.md`).
- A join that times out, or whose joiner is stopped, gives the `Task` back.
- Who waits for the end is the driver's business:
  - `inline`: the task ended inside `.Spawn`, so the answer comes at once;
  - `workers`: `pthread_join` on the worker that performs the `.Join`, with its own `Blocking`;
  - a loop driver: one word in the task's header names the parked joiner.
- The result stays in the cell, where the caller, who knows `F`, reads it (rationale 4.11).
- There is no `try_join` for one task. `reap` leaves (audit, cut 2), and its doc was false: on `threads` it waits for the thread. A wait that ends at once is a join with `until = 0`.

**A timeout of a task:**

```
.Error(reason = (task = late, why = .TimedOut)) = driver.join(task = t, bound = .Bound(until = deadline, shielded = .False)).await else { ... };
driver.cancel(task = late);
.Ok(...) = driver.join(task = late, bound = .Bound(until = never, shielded = .True)).await else { ... };   // the child unwinds with its tokens
```

**Sync code.**
- `block_on(fut, at, may)` runs the future as a task in the cell `at`, turns the driver until it ends, and gives the cell back with the result. It writes `.Spawned` and `.Joined(did)`. It takes the thread's `Blocking`.
- With `open` and `close`, it is the whole sync surface. The sync `join` of today and `run` go: with no detached task, nothing is left to run after `block_on` returns.

**Why.**
- A join in a step has to be a request, because a step never blocks.
- The driver has the tokens of a finished cell, so a reply that carries them needs no invariant keyed by a bell.
- A bound on the join makes "join with a timeout" and "join unless I am stopped" one function, with nothing added.
- The measured gain (audit, 4.3): the end bell's `__ulock_wake` is 1440 of the 1680 instructions of a spawn and a join on `inline`, and its field is 16 bytes of every cell and every `Slot`. Both go.

**Projects.**
- Tokio: `JoinHandle` is a future, and sync code uses `Runtime::block_on`. The same `block_on` is in `futures`, `smol` and `pollster`.
- Deadlines in the call: libdill, and Go's `ctx`.
- The end signal kept in the task's header: maitake's `join_waker`, tokio's `Trailer.waker` and async-task's `awaiter` (survey, D.2).

**Rejected.**
- `.Notify` on an end bell plus a `claim` (my first draft). It costs a bell and a wake per task, plus an invariant per task on a loop driver to hand the tokens over.
- A sync `join` beside the async one. Two names for one act.
- `join_timeout`. The bound says it.

**What it depends on.**
- C1, which decides whether `.Spawn` and `.Join` can be typed.
- `surface.md`'s D10, for `join_next` and `shutdown`, which are library async functions generic in `D` and `F`. Today `async function (F: const Machine, ...)` fails with LUS2006 (`surface.md`, probes n1, n2, g2).

### T4. `cancel` is a request that sets the driver's stop bit

`cancel(task).await` takes the `Task` and gives it back. It is a `.Stop` request: the driver sets the stop bit in the task's header, and cancels whatever the task has in flight at once (`ASYNC_CANCEL` on `ring`, `EV_DELETE` on `evented`, the doorbell on `workers`). It writes no event. `contract.md` proposes the request form, because only the driver holds the loop and the in-flight registration.

The child's current request, or its next one, ends `.Cancelled` unless it is shielded. The child unwinds by its own code: it gives back its buffers, and closes its descriptors with shielded requests. Then it ends, and the parent joins it.

**Cost.** One stop for the canceller, one store, and the driver's cancel of the operation in flight.

**Projects.** Every surveyed family cancels cooperatively. Here the point where a cancel lands is a request, which is where Trio puts its checkpoints and libdill its `ECANCELED`. tokio's `abort` and maitake's `cancel` set a bit in the task's header, as here.

**Rejected.**
- Cancel by drop (rationale 4.11).
- A store of the bit by the program: the header is the driver's, and a store alone would not stop an operation the system holds.

## 5. Groups

### T5. A group of n is a cell of n seats, two masks and a waiter word

**Proposed.**

```
GroupCell(F, n) = type {
    GroupCell(waiter: u64,                      // who sleeps on the group: the driver's futex or doorbell word
              ended: Array(u64, words(n)),      // bit i: seat i ended and is not joined yet
              live: Array(u64, words(n)),       // bit i: seat i holds a task
              seats: Array(Root(F), n)),        // the members' cells, Root over any arguments
}
Group(D, F, n, at, members: 0 List(Option(F.Args)))   // a token: what each seat holds, and every seat's accesses
```

Here `words(n) = ⌈n/64⌉`. The members are of one machine `F`. A `Root(F)` erases the arguments, as `Slot(F)` does today. The program owns the cell: static memory, the frame of `main`, or the heap.

| operation | what it does | cost |
|---|---|---|
| `open_group(at)` | takes `Access(at, .Uninit)`, writes the waiter word and zero masks | n/64 + 1 stores |
| `spawn_in(fut, group)` | finds the lowest free seat with `ctz(~live)`, sets its bit, and spawns the task there (a `.Spawn`). The driver's header of the task names the group and the seat. Gives `.Ok(seat)`, or `.Error(fut)` when the group is full | a load, a `ctz`, an or, a store, then one `.Spawn` |
| a member ends | the driver sets the seat's bit in `ended` (one `fetch_or`), and wakes the waiter if one sleeps | one atomic or; a system call only if the parent sleeps |
| `join_next(group, bound).await` | a `.JoinNext` request. The driver takes `ctz` of `ended` (one `swap` per batch), clears the bit in `live`, and answers with the seat, the seat's result access and `.Joined(did)`. If nothing has ended it parks the parent in `waiter`. `.None` when no seat is live. With `until = 0` it waits for nothing: the try form | one stop; one swap per batch and one `ctz` per member |
| `release(group, seat)` | takes back the seat's result access at `.Uninit`, once the caller has moved the value out or ended it. The seat is free for `spawn_in` | nothing: a token move |
| `cancel_all(group).await` | one `.StopAll` request: the driver sets the stop bit of each live seat and cancels what each has in flight | one stop, and one store per live member |
| `shutdown(group).await` | `cancel_all`, then `join_next` and `release` until the group is empty. Asks that `F.Output` is of class `*` | the sum of the above |
| `close_group(group)` | asks that no seat is live, and gives `Access(at, .Uninit)` back | nothing |

**The three numbers that matter.**
- A group of n ≤ 64 adds 24 bytes to its seats: three words. Each further 64 seats add 16 bytes.
- A member costs nothing beyond its root cell. The waiter word of the driver's header, which every task has, holds the group's address and the seat.
- The wait for the next of n costs O(1) per member: one swap per wake and one `ctz` per ended member. It is not a scan of n.

For fairness, the scan starts at a rotating bit, as `requests.md` proposes. Go and tokio pick at random; rotating is deterministic.

**Why.**
- n-way waiting has to be one request (R5). A group is one `.JoinNext`, whatever n is.
- The masks are the cheapest "which ended" there is: tokio's 64-branch limit as a layout, and Zig's two-word `Group` that still says which child ended.
- The ended mask names the child. A count, Zig's `Group` and tokio's `TaskTracker`, cannot (survey D.1.5).
- The `live` mask lets `spawn_in` pick a free seat with no proof from the program. The program never proves that seat `i` is free, which an LLM would get wrong in a loop.
- The seats are the group's, and the group token keeps the accesses of the free ones. So a seat freed by `join_next` and `release` is taken again by `spawn_in` with no cut of an array in the program.

**Projects.**
- embassy `TaskPool<F, N>`: a static array of one future type. Spawn is a scan, and `Busy` when full.
- Zig `Batch`: storage from the caller, and index lists through it.
- libdill `bundle_mem`: the bundle on the user's buffer.
- tokio `JoinSet`: `spawn`, `join_next`, `try_join_next`, `abort_all` and `shutdown`. Here the names are the same, `try_join_next` is `join_next` with `until = 0`, and the memory is the program's: no `Arc` per task, no mutex.
- Swift `TaskGroup.next()`, and .NET `WhenEach`.
- Only libdill and Swift's `async let` avoid the allocator by design (survey 9.6), and neither has a group of n.

**Rejected.**
- `Seats`, the intra-task `FuturesUnordered` of the last round. Children in one task's slots each wait on their own request, and a task hands up one request (R1). A group of tasks costs the same cells and needs no new request shape.
- A heterogeneous group. The token would index a list of machines, and `join_next` would give a result whose type the program must match on. Children of two functions are two groups, or one group of a dispatch function: `either = async function (which: Which, ...) { match which { .A { a(...).await } .B { b(...).await } } }`. Its cell is the larger child only if slots of different callees share memory: `surface.md`'s D4, "a union later". Until then it is the sum.
- A group without seats, where the program holds n `Task`s. With n dynamic, n tokens live only in an indexed ghost structure, which is the group again.
- A cap on concurrency as a group feature (Go `SetLimit`). The number of seats is the cap. Swift's "seed k, then one per `next()`" is the loop below.
- A count of live members as the only state, Zig's `Group`. It cannot say which member ended, so it cannot give back that member's cell.

**Changes.** `driver.lus`: `GroupCell`, `Group` and the operations above. lang.md 4.11 gets a paragraph "Groups". rationale.md 4.11 gets one entry with the reason and what was rejected.

### T6. What waits on what

| program | how it waits |
|---|---|
| one task | `join(task, bound).await`: a `.Join` request |
| the next of n of one machine | `join_next(group, bound).await`: a `.JoinNext` request |
| one task, or a deadline | the `until` of the bound |
| one task, unless this task is stopped | a bound that is not `shielded` |
| two tasks of two machines, first wins | a group of a dispatch function (T5) |
| an I/O operation, or a stop or deadline | the bound of the operation |
| a signal of the program, such as a flag another thread sets | a `Notify` on a bell: the bell stays as a program's primitive |
| two I/O operations at once | two tasks (R5) |

## 6. The trace of tasks and groups

### T9. Each task has its own `Host`

**Proposed.**
- `effects.lus` gets two externs. They are the `Host` half of what `threads.spawn` and `threads.join` already assume:

```
pub extern fork_host: tracked function (done: List(Event), host: Host(done))
    -> (host: Host(.Cons(.Spawned, done)), child: Host(.Nil));
pub extern join_host: tracked function (done: List(Event), did: List(Event), host: Host(done), child: Host(did))
    -> (host: Host(.Cons(.Joined(did), done)));
```

- `spawn` calls `fork_host`, and the driver keeps the child `Host` with the task. It is erased: 0 bytes. Each step runs on the task's own `Host`, so a step's `done` is everything the task did before it.
- The answers to `.Join` and `.JoinNext` call `join_host`, so the joiner's trace gets `.Joined(did)`, where `did` is the task's whole trace.
- `.await` on a child future is unchanged: the child runs on the parent's `Host`, as a call does.

**The trace of a group** is what the program did, in its order:

```
.Joined(did_3) :: .Joined(did_1) :: .Spawned :: .Spawned :: .Spawned :: done     // three spawned, two joined so far
```

Each `did_i` is the trace of the task in seat `i`. A property of the group is a property of each `did_i` that the joiner collects at each `join_next`.

**Why.**
- **One account on every driver.** `.Spawned` and `.Joined(did)` mean the same on `inline`, `workers`, `evented` and `ring` as on threads (lang.md 4.2).
- **The order it claims is true.** The child `Host` exists only between `fork_host` and `join_host`, so every event of `did` happened between the two events that bracket it. Like two threads, two tasks' `Host`s are not ordered between those points. On one thread that claims less than what happened, never something false.
- **Proofs about a server become compositional.** A handler can state a fact about its own trace. The acceptor gets it at `join_next`, beside `.Joined(did)`, and keeps "every joined handler echoed what it read" as a loop state. That is rely-guarantee per task, at no cost at run time.
- **Interleaving is no longer a reason to drop `done`.** Rationale 4.11 rejected keeping `done` in a state "so that a driver could interleave runs of several tasks on one `Host`". With a `Host` per task, the next run of a task starts where its last run ended, so that reason is gone. Whether a state keeps `done` erased, so that a body can carry a fact about its whole trace across an `await`, is for the trace owners and `surface.md`. This proposal only removes the obstacle.

**Projects.**
- Threads here already do this: `threads.spawn` gives the thread a `Host` of its own, and `threads.join` writes `.Joined(did)`.
- The old round's design said "a driver's own events go to the driver's trace and not into the task's", which is the same separation.

**Rejected.**
- The trace of today, where a task's events land in whichever call turned the loop. It differs by driver, and no proof can read it.
- Writing a task's events into the spawner's trace as they happen. That is true on `inline` and false on every other driver.

**Soundness note.** `fork_host` and `join_host` are externs: they say what `.Spawned` and `.Joined` mean. They are sound only if every child `Host` is joined, and they are: a `Host` is a token, `main` gives its own back, and T1 closes static memory. They are `pub`, so a runtime written in Luminus can use them as `threads.lus` does.

**Changes.**
- lang.md 4.2: "Effects", for the two externs; and "Threads", where `spawn` and `join` are described over them.
- lang.md 4.11: the trace of a step is the task's own.
- rationale.md 4.2 and 4.11.
- std: `effects.lus` and `driver.lus`. `contract.md`'s record carries the child `Host` in `Running`.

## 7. The five programs

These sketches use the proposed names. They were not checked: the group does not exist yet. Proof fields found by the checker are left out.

**A server.** There are k seats. Ended handlers are reaped before each accept, so finished tasks never pile up. Swift needed `DiscardingTaskGroup` for that; here the bound is the number of seats. The accept is not shielded, so a `cancel` of the server task stops it. That is the shutdown. After it, the server's own requests are stopped too, because the stop is a level: the joins of its cleanup are shielded.

```
serve = async function (listener: Descriptor, open: Open(listener, .NonBlocking), at: Ref(GroupCell(handle, 64)), ..., stop: ...) -> (...) {
    (group) = driver.open_group(at);
    loop (group: Group(...), ...) unbounded {
        reap: loop (group: Group(...)) {                                      // what ended: close it, free the seat
            .Ok(value = .Some(value = (seat, result))) = driver.join_next(group, bound = .Bound(until = 0, shielded = .True)).await else { _ { (group) } };
            (open = done_with) = move_out(at = result);  close_descriptor(open = done_with);
            driver.release(group, seat);
            self(group)
        };
        (result = accepted) = driver.accept(file = listener, bound = .Bound(until = never, shielded = .False)).await;   // cancel(server) stops it
        match accepted {
            .Ok(value = (conn)) {
                match driver.spawn_in(fut = handle(conn), group) {
                    .Ok(value = seat) { self(group) }
                    .Error(reason = (fut)) {                                    // full: wait for one to end, then start this one
                        (next) = driver.join_next(group, bound = never_bound).await; ... driver.release(...); ... spawn_in(fut, group) ...
                    }
                }
            }
            .Error(reason = .Cancelled) {                                       // shutdown: stop the handlers, join them all, shielded
                driver.cancel_all(group);
                ... join_next until .None, closing each connection ...
                driver.close_group(group);
                (...)
            }
        }
    }
};
```

**A parallel map** over an array cut in n ranges, as in `halves.lus`. Each task's arguments carry the access to its range, and its output gives the access back with the computed content. `join_next` returns them in any order, and the array access is mended once the last one is back.

**A bounded map** (at most k at once over m items). Fill the k seats, then loop: `join_next`, consume, `release`, `spawn_in` the next item. This is Swift's "seed k, add one per `next()`", with the seats as the cap.

**A timeout.** A join with a deadline, then `cancel`, then a join with no deadline (T3). For a single I/O operation, the deadline goes in its bound.

**A race.** Two tasks in a group of 2: `join_next`, `cancel_all`, then `join_next` to collect the loser and its tokens. For two different machines, a dispatch function (T5).

**A pipeline.** A pipeline whose stages stream needs a bounded channel. Every surveyed family has one: Trio memory channels, Go channels, Kotlin `Channel`. The smallest is single producer and single consumer:
- a ring of k values, a head and a tail;
- two bells, "not empty" and "not full", re-armed by their listener;
- linear `Sender` and `Receiver` tokens;
- `send(value, bound).await` and `recv(bound).await`, where `.None` means the sender closed;
- cost: k · `size(T)` + 16 bytes + two bells.

It needs an invariant over the ring and its model in `model/`, which is a track of its own. Without it, a pipeline runs by batches: one group per stage, and each stage's results are the next stage's arguments.

**Every resource back.** A handler's arguments hold the connection's `Open` and its buffer, and its output gives them back. `join_next` gives the result's access to the acceptor, and the acceptor closes the connection. No token is dropped on any path, and the checker says which path drops one.

## 8. Costs in machine terms

**Bytes per task.** The root is `Frame` + result + the driver's header (`surface.md`'s `Root`; the header is `contract.md`'s). There is no bell in it.

| | `inline` | `workers` (a thread per task today) | `evented` | `ring` |
|---|---|---|---|---|
| header in the root | 0: a task runs to its end inside `.Spawn` | 32; the `Thread` handle lies over `link`, plus the thread's stack | 32: `link`, `run`, `flags` (ended, stop), `waiter` (`contract.md`) | the same 32 |
| a parked request, beside it | none | in the worker's frame | about 64 (`requests.md` D9) | the SQE, in the ring |
| `Task` handle in the program | 0: all tokens | 0 to 8 | 0 | 0 |
| a group of n ≤ 64 | 24 | 24 | 24 | 24 |

Today, by the audit's measures (4.1):
- the smallest cell is 24 bytes, 16 of them the bell;
- a `Task` on `threads` is 96 bytes;
- a spawn and a join on `inline` is about 1680 instructions, 1440 of them a `__ulock_wake` with no waiter.

With this proposal:
- the bell's 16 bytes and the system call go;
- a spawn and a join on `inline` are two stops and the child's run;
- a `.Spawn` that the driver answers at once is about the cost of a step boundary: a state write, a return and a dispatch, tens of instructions.

For comparison (surveys):
- tokio: 96 bytes of fields, rounded to 128, one allocation per task. A `JoinSet` adds about 56 bytes and a second allocation.
- `FuturesUnordered`: 64 bytes and one allocation per future.
- embassy: a 16-byte header on 32-bit, static.
- Swift group child: about 152 bytes plus a mutex.
- Go: 2 KiB of stack plus a 448-byte `g`.

**Instructions.**
- `spawn_in` adds four instructions to a `.Spawn`.
- A member's end is one `fetch_or`, and a system call only if the parent sleeps.
- `join_next` is one swap per batch and one `ctz` per member.
- `cancel` is one stop and one store. `cancel_all` is one stop for the whole group.

**What a stop keeps.**
- A task waiting in `join` keeps nothing but its own state: a `Task` is 0 bytes on `inline`, `evented` and `ring`.
- A group keeps its cell, which is the program's.

## 9. Names

| today | proposed | reason |
|---|---|---|
| `threads` (the driver value, `workers.lus`) | `workers` | It names the value after its file, as `inline` is in `inline.lus`. "Worker thread" is tokio's word for a thread that runs tasks, and fits a pool later. The module `std.threads` stays: C11's `<threads.h>` is the precedent, and it is the threads of the system. |
| `Pending` | gone; `Future` is a `1 type` | Checked: a dropped `1 type` value is LUS4001, and `.Future(state = s) = fut;` ends it. One name less, and no clash with Rust's `Poll::Pending`. `surface.md` keeps `Pending` (section 12, C3). |
| `Future`, `Task`, `spawn`, `join` | keep | `Future`: Rust, Zig, C++. `Task`: Swift, .NET, smol, async-task. `spawn`: tokio, embassy, std, Erlang. `join`: pthreads, Java, std. `surface.md` suggests `JoinHandle` for `Task`; I keep `Task` (taste, 10). |
| `reap`, `spawn_step` | gone | The audit's cut 2: one way to start a task, one way to end it. `reap`'s doc was false: on `threads` it waits. A join with `until = 0` is the try form. |
| `claim` | gone | The driver's answer to `.Join` carries the tokens (T3). |
| `step_child` | gone | It is a call of `step` with nothing added. `step_machine` calls `F.step` directly. |
| `start_machine`, `step_machine` | `surface.md`'s | Compiler-facing. |
| `run` | gone | Nothing is left to run after `block_on` (T3). |
| new | `block_on` | tokio, `futures`, `smol`, `pollster`. |
| new | `Group`, `GroupCell`, `open_group`, `close_group` | "Group": asyncio `TaskGroup`, Swift task group, Zig `Group`, Go errgroup. `open_`/`close_` as the instance's `open`/`close`. |
| new | `spawn_in`, `join_next`, `cancel_all`, `shutdown`, `release` | tokio `JoinSet` has `join_next` and `shutdown` with these spellings. `spawn_in` says "spawn in this group" where no method syntax exists. |
| new | `cancel`, and `Bound(until, shielded)` | `cancel` is the verb of every surveyed family; tokio says `abort`. `shielded` is Trio's word (`shield=True`). |
| `.Spawned`, `.Joined(did)` | keep | Already in `Event`. |
| `inline`: `Idle`, `Nowhere` | gone | Nothing uses them: the record takes its formers from `open`'s types. |
| `workers`: `Loop`, `Shared` | gone | The same. |
| the five fields of an ended task, six times; `inline`'s `Finished`; `workers`' `Job`, `Done`, `Worker`, `Waiting` | gone | They carried the tokens of an ended cell through `finish`, `reap` and `claim`, which go (audit, cut 3). What a task owns between steps is one record, `surface.md`'s `Own` (D3a). |
| `Bell`, `make_event`, `wait_event`, `wake_event`, `end_event` | `Bell`, `make_bell`, `wait_bell`, `ring_bell`, `end_bell` | One word for one thing (audit, renames). `Event` is the trace's. `Listen` and `Ring` stay, as the two rights. |
| `Leaf`, `Answer`, `Pause` | `Op`, `Reply`, `Yield` | `requests.md`'s D10. |

## 10. Taste, kept short

1. `Task` over `JoinHandle` (`surface.md`).
2. `spawn_in` over `spawn_into` or `group_spawn`.
3. `release` for giving a seat back, over `vacate` or `free_seat`.
4. `open_group` and `close_group` over `group` and `end_group`.
5. A rotating start for fairness in the mask scan, over a random one.
6. From `requests.md`: `Op` over `Operation`, `Reply` over `Completion`, and `Yield` over `Pause`.

## 11. The settled rules, tested

The user allows arguing them. Each is tested here against this area.

- **`await` is postfix.** Nothing here touches it.
- **Safety only, never liveness.** It holds. A join waits as long as the child runs, a bound gives the program a way out it writes itself, and `TimedOut` promises no timeliness.
- **A step never holds `Blocking`.** It is what makes `spawn` and `join` requests (T2, T3), and it is what lets the bound reach every wait. Keep it.
- **The trace lives in `Host(done)`.** Kept, and extended: one `Host` per task (T9). The argument that changes is a rationale entry, not a settled rule: "`done` is never kept in a state". Its reason was interleaved runs on one `Host`, and T9 removes that reason. The decision is the trace owners's.

Rules of the current text that this proposal changes:
- **lang.md 4.2, "What `main` may leave".** Static cells must hold nothing linear (T1).
- **lang.md 4.11, "`inline`".** "Every task ends inside its spawn" stays true, now inside the `.Spawn` request.
- **lang.md 4.11, "Bells".** A task has no bell (T3). The bell stays as a program's primitive.
- **lang.md 4.11, "Spawning and joining".** `spawn` and `join` take no `Blocking`, `join` is awaited, and sync code uses `block_on`.
- **`requests.md`'s list:** the race in the request, `Cancelled` with bytes, `Accept` giving `.Blocking`, time as pairs, and every descriptor opened `.Blocking`.
- **`requests.md`'s D5, changed here.** The stop is the driver's bit, not a bell in every cell (R4).

**A limit found, not argued.** A root cell or a group cell cannot be a local of an async body that awaits. The state is moved out of the cell and written back at each stop (lang.md 4.11), and a local with an address lives across an `await` by value, so its address changes. A running task's cell must not move.

- So an async body's roots and groups come from its arguments, from static memory or from the heap.
- Swift's `async let` puts children in the parent's frame (640 bytes reserved).
- The same here would need a region of the cell that the step does not move: the frame read in place and not moved out. That is `surface.md`'s to weigh. It costs the move-out that the "state is a value the cell owns" rule chose for linear states.

## 12. Conflicts, and how they were settled

**Settled between the sessions.**

- **C1. A spawn from a step: a `.Spawn` request (`contract.md`), not a call through a handle.**
  - My probe: an `Op` with a field `S: 0 Type` and a `Ref(S)` has a layout (24 bytes), but rises a universe, and `memory.size(Op)` is LUS2006.
  - `contract.md`'s probe: a leaf that names `Machine` is refused by positivity (LUS5004), because `Machine.step` takes a `Wake` that holds a `Request`.
  - `contract.md`'s design checks (its probe t7). `.Spawn(at, run, n, stake)` carries only a cell address, a code address `run` of a fixed type, the `Name` of an invariant, and a `Stake`. The typed tokens of the cell sit in an `.Atomic` invariant at that name, and `run` is a lambda made where `F` is known. This is embassy's `poll_fn(TaskRef)`, typed.
  - One step is not probed: the lambda that captures the invariant's fact and opens it.
  - Why the request wins over a handle: `inline` stays a driver of 0 bytes that runs the child inside `.Spawn`. There is no `Shared`, `Handle` or rights (audit, cut 5), and no atomics on one thread. The cost is one stop per spawn.
- **C2. The join's tokens: the driver's reply to `.Join` and `.JoinNext`.** There is no bell and no `claim`. This is the audit's cut 3, measured: the bell's system call is 85% of a spawn and a join on `inline`.
- **C4. `inline` parks or never parks.** It never parks. My queue was needed only for the handle form, which C1 drops.
- **The root header.** `contract.md` and I agree on 4 words owned by the driver: `link`, `run`, `flags` (ended, stop) and `waiter`. That is 32 bytes per spawned task, where the two bells made 48. `threads` lays its `Thread` over `link`.
- **The stop (`requests.md`'s D5, changed).** It is the driver's bit, set by a `.Stop` request, and `Bound` is `(until, shielded)` (R4). `requests.md`'s level rule, its shield and its cancel safety are kept whole. Only the place of the stop changes, for the bytes and because the driver alone can cancel what is in flight.
- **`requests.md`'s D6.** The masks are kept, plus a `live` mask, so that `spawn_in` picks a seat with no proof from the program. The group's bell is replaced by the driver's waiter word, since the driver answers `.JoinNext`.

**Left for the integrator.**

- **C3. `Pending`.** `surface.md` keeps it; I drop it.
  - `surface.md`'s reason: JavaScript's sense, "not settled yet", and a program rarely writes it.
  - The audit's reading: in Rust `Pending` means "not ready", so it proposes renaming it `Unrun`.
  - Mine: a `1 type` gives the same check with no name at all. Tested: a dropped `1 type` is LUS4001, and taking it apart ends it.
  - Since `Future` is in this area, I decide to drop `Pending`, unless the integrator sees a use I do not.
- **C5. A `Host` per task (T9).** `contract.md` accepts it if the owners of the trace agree. This is for the trace owners, and so is the decision it opens: whether a state keeps `done`.
- **C6. Generic async functions (`surface.md`'s D10).** `join_next` and `shutdown`, written in the library, need it. Without it they are forms of the checker, which the rationale rejects.

## 13. Changes, section by section

**lang.md**
- 2.5, "Async functions": `Future` is a `1 type`; `Pending` goes.
- 4.2:
  - "Effects": `fork_host` and `join_host`.
  - "What `main` may leave": static cells.
  - "Threads": `spawn` and `join` described over the two.
  - "`Blocking`": the list loses `driver.join`, `open`, `turn` and `run`, and gains `block_on`.
- 4.11:
  - "Requests and replies": rewritten (`requests.md`).
  - "Spawning and joining": rewritten. `spawn`, `join` and `cancel` are requests (`.Spawn`, `.Join`, `.Stop`), `join` has a bound, and sync code uses `block_on`.
  - "Bells": a task has no bell. The bell is a program's primitive, with `make_bell`, `wait_bell`, `ring_bell` and `end_bell`.
  - New paragraph, "Groups".
  - "`threads`" becomes "`workers`". "`inline`" runs a spawned task inside `.Spawn`.
  - "The trace of a step": the task's own `Host`.
  - "Asynchronous is not concurrent": its last sentence on races goes.

**rationale.md, same sections**
- Static cells (4.2).
- A `Host` per task (4.2, 4.11).
- `spawn` and `join` are requests the driver answers.
- A task has no bell: the audit's measure.
- The stop is the driver's bit, and a request is `shielded` or not.
- A group is seats, two masks and a waiter word.
- No `Seats`.
- Error policy belongs to the program.
- `Pending` dropped.
- The driver `workers`.
- The entry "a step's trace is what that run of the step did" is edited: the run is on the task's own `Host`.

**std**
- `effects.lus`: the two externs.
- `driver.lus`:
  - `Future`, `Task`, `spawn`, `join`, `cancel`, `block_on`;
  - `Op.Spawn`, `.Join`, `.JoinNext`, `.Stop` and `.StopAll`;
  - `GroupCell`, `Group` and its seven operations;
  - the bell renamed;
  - without `Pending`, `spawn_step`, `reap`, `claim`, `finish`, `park`, `step_child`, `run`, the sync `join`, `Later`, `hold`, and the end bell of `TaskCell`.
- `inline.lus`: answers `.Spawn` by running the child to its end. `Idle`, `Nowhere`, `Finished` and `Kept` go.
- `workers.lus`: the value `workers`. `Loop`, `Shared`, `Waiting`, `Job`, `Done` and `Worker` go, and the first step runs on the new thread (audit, cut 6).
- `threads.lus`: unchanged in signature. Its comment cites `fork_host` and `join_host`.
- A future `channel.lus` (section 7) is a track of its own.

**Tests**
- Every test that spawns, joins or reaps from sync code moves to `block_on`, and the seven hand-written spawns move to `spawn` of a `Machine` written by hand (audit, cut 2). There are 24 such test files, and no file of `std`, `examples` or `bench` uses the library.
- New tests:
  - a server on `evented`, with k seats;
  - a race of two tasks in a group;
  - a join with a deadline;
  - a parallel map that mends an array;
  - a check that a static cell holding a `Task` at `main`'s end is refused.
