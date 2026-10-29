# The contract between a machine and a driver

The combined proposal of `contract.md` (what a driver is) and `surface.md` (the async
function and the `Machine` the checker makes). `surface.md`'s own proposal, with its
reasons in full, is `surface.md`. Its probes are in `probes.md`.

Research only: no file of the repository was changed. Every claim about
Luminus was read at `791ef0b8`. A claim marked *checked* was run through
`lus check` on a scratch program. A claim marked *measured* was read off
`memory.size`, or off the IR where `surface.md` says so. Claims about other projects
cite their sources in section 12.

## 0. Summary

The contract today is two records. `Machine` has 11 fields. `Driver` has 18
fields, and the library loops over them with about 30 parameters per
function. This proposal makes the contract three small things.

1. **The machine: 8 fields** (`surface.md` D1). They are `Args`, `Output`, `State`, `Awaiting`, `Slots`, `SlotAccess`, `start` and `step`.
   - A driver sees a task through `F: const Machine` and `args`, never through `S`, `T`, `first`, `Asks`, `C` and `Kids`.
2. **The cell of a task: a fixed layout the library owns.** `TaskCell(F, args)` is `{ header: 4 words for the driver, result: F.Output(args), frame: F.Frame(args) }`. It holds no bell.
   - A child awaited in place holds only a `Frame`.
3. **The driver: 5 fields.** They are `Loop`, `Send`, `open`, `close` and `block_on`.
   - Everything else a task asks of a driver, including spawning and joining another task, is a request the driver performs, as it performs a read.

Gone from the contract:
- the `Later` that the driver kept of a race, and `hold`;
- tickets, `park`, `finish`, `try_claim`, `reap`, `claim`, `turn` and `run`;
- handles, rights, `Shared`, `share` and `merge`;
- `event`, `close_event` and `spawn_step`;
- the bell in every task, and the futex syscall at every task end;
- `Needs`, `Cell`, the erased `start` and `first`;
- `Capturable(Args)`.

## 1. What is wrong today, measured

1. **An evented or a ring driver cannot be written against today's `Driver`.**
   - `park` is the one field that receives a waiting task. It takes no `Loop` and no `Mask`, so it can put the task in no queue the loop reads.
   - The two drivers that exist are the two that need no queue. `inline` never parks: its `park` is refuted. `threads` gives each parked task an OS thread.
2. **The step already has one machine signature.** The state is in the cell, and every token is erased. So at run time a step is `(cell address, Wake, thread) -> Step` at every machine. That is the `poll(header)` that tokio, embassy and async-task call through one pointer.
3. **A queue of tasks of different machines is typeable, through the machine.** *Checked*: a some-type that leaves out an erased `F: Machine` is 16 bytes, a cell address and a code address, and a call through it checks.
   ```
   Parked = type (F: Machine, args: F.Args) {
       Parked(at: Ref(F.Cell(Kept, args, F.start(Kept, args))),
              run: function (at: Ref(F.Cell(Kept, args, F.start(Kept, args)))) -> u64),
   };
   size_of_parked: Eq(size(Parked), 16) = .Refl;
   ```
   A some-type cannot leave out a type parameter (lang.md 2.3). So the machine, not six loose parameters, is what a driver must be given. `surface.md` reached the same conclusion from the signatures (D2).
4. ***Checked*: a field of a record may take `F: const Machine`**, and a call through a `const` record resolves it. `surface.md` asked for this check.
5. **The loser of a race cannot cross a stop.** *Checked*: `rest` from `.Any(...).await`, kept across `driver.sleep(...).await` and then `.Resume(rest).await`, is LUS2044.
   - So `Later` serves only the very next `await`, and `hold` exists only for the checker: its body is the identity in both drivers.
6. **Dead parts of the record.**
   - `try_claim` is implemented by both drivers and called by nothing.
   - `Ticket`'s `n` is 0 everywhere and read nowhere.
   - `event`, `close_event` and `run` are used by no program or test, and the `event`s of the two drivers are the same text.
   - `Needs` is filled and never read (`surface.md`).
   - `reap` is used only as a join on `inline`, where the task has already ended.
   - Handles earn nothing. `spawn` takes the `Instance` anyway. Both drivers' `Shared` is one static byte. `close` asking the whole right does not stop a close while tasks run, since a `Task` holds no part.
7. **Bytes** (*measured*).

   | What | Bytes | Note |
   |---|---|---|
   | `Bell` | 16 | |
   | a leaf task's cell | 32 | state 8, result 8, bell 16 |
   | a parent that awaits it once | 64 | |
   | a parent that awaits it twice | 96 | one slot per `await` site, each a whole cell with a result and a bell nothing uses (`surface.md`) |
   | `Leaf` | 32 | |
   | `Request` | 72 | |
   | `Step` | 80 | about 96 in the IR (`surface.md`); goes back by value at every stop |

8. **Every ring makes a syscall.** `lus_wake_event` does `fetch_add`, then `__ulock_wake` or `FUTEX_WAKE`, even with nobody waiting.
9. **No async function can spawn or join.** `spawn` and `join` take the `Instance` and `Blocking`, which no step has. A server's accept loop cannot be an async function.
10. **No async function can be generic** (`surface.md` D10, probes n1, n2, g2). There is a universe cycle through `Machine.Args`. So no join, race or retry can be written in the library.
11. **The machine cost is the bell's syscall** (`audit.md`, *measured* on arm64 Apple, `clang -O2`).
    - One spawn and join on `inline` is about 1680 retired instructions. 1440 of them are the `__ulock_wake` at the end of every task, with no waiter.
    - `open` and `close` are 2 instructions. `rt` and `on` fold to constants, so `Instance` and `Handle` cost source and checker time, not instructions.
    - A task that parks on `threads` is about 92,600 instructions, mostly `pthread_create` and `pthread_join`.
12. **A request cannot name a machine.** *Checked* on a copy of `std` with a `.Spawn` leaf that mentions `Machine` and `Machine` forward-declared: LUS5004, not strictly positive.
    - `Machine.step` takes `got: Wake(...)`, which holds a `Request`. So `Machine` would stand to the left of its own arrow.
    - This is negative recursion, and the refusal is right.
    - What does check (probe t7): a fact declared `0 Type` over a tracked some-type that packs a task with its machine erased, `invariant.Invariant(n, Packed, .Atomic, 1)`, and a request type that carries that fact with a cell address and a code address.

## 2. The machine (`surface.md`, adopted)

`surface.md`'s decisions D1 to D10 are adopted as written in . Here they are in one line each, with what integration changed.

| # | Decision | Integration |
|---|---|---|
| D1 | `Machine` has 8 fields. `Needs` goes; nobody reads it. `Cell` goes; it is a definition in `driver.lus`. The erased `start` and the index `first` go: a cell is indexed by `args`, since `Output` never depends on a state. `begin` becomes `start` and also gives `fresh: Eq(Awaiting(args, state), .None)`. | The `Later` binder goes from every field (section 3, C5). |
| D2 | `StepOf(F, args)` is the type of a step, with the families as binders over `args`, not lambdas that capture it. So `Capturable(Args)` goes. | A driver's functions take `F: const Machine` and `args`. Point 1.4 above confirms a record field may. |
| D3 | A child's slot holds a `Frame` (its state and its own slots). A result and a bell are only where a task is spawned. The step writes its result through `out: Ref(Output(args))`. | The spawned cell is `TaskCell`, with the driver's header added (C1). |
| D3a | One tracked record `Own(F, args, at, state)` holds the four tokens a task owns between steps: the state's access, `Filled`, the empty result and `SlotAccess`. | Adopted. The driver signatures shrink by four binders each. |
| D4 | One slot per callee, not per `await` site; later, a union of callees. All of it is hidden behind `Slots`, so no driver sees it. | Nothing for the driver. |
| D5 | A `Future` is a value: its arguments and `Pending`. `e.await` takes any expression of a `Future` type. | It is what `.Spawn` takes (section 4). |
| D6 | An `await` may stand where its value is bound at once: a binding, a statement, the end of a block, a `match` scrutinee, the base of `.field`. | Nothing for the driver. |
| D7, D8 | One error per cause for LUS2044 and LUS2043, each with the code to write. | The LUS2044 case for `Later` goes with `Later` (C5). |
| D9 | Recursion stays refused, and the error points to a loop over an explicit stack. | Nothing for the driver. |
| D10 | Binders of sort `Type` and keys are parameters of the machine, not fields of `Args`. A generic async function is a function from keys to a machine. | Needed for `join`, `race`, groups and retry, which `tasks.md` writes as async functions. |

`surface.md` also found seven defects of the compiler: a child with arguments, a child in a loop, a child of another result type, and four positions of `await`. They are in section 9 of , and go to the compiler session as they are.

## 3. The driver

### C1. The cell of a spawned task: a fixed layout, a 32-byte header, no bell

**Proposed** (agreed with `tasks.md`).
```
Header = type { Header(link: u64, run: u64, flags: u64, waiter: u64) };
TaskCell = type (F: Machine, args: 0 F.Args) {
    TaskCell(header: Header, result: F.Output(args), frame: F.Frame(args)),
};
```

The header belongs to the driver that runs the task. The program allocates the cell and never reads the header.

| Word | What it holds |
|---|---|
| `link` | the next cell in the driver's ready list |
| `run` | the code address that resumes the task (C5) |
| `flags` | ended, and stop, a bit the driver reads before each request |
| `waiter` | who waits for the end: a parked joiner, or a group and a seat (`tasks.md`) |

A driver may lay a type of its own over a word, as a union of lang.md 2.10 through `memory.retype`. `threads` keeps no queue and puts its `Thread` handle over `link`.

**Why the driver's bytes are in the cell.** No driver allocates per task, and every driver has a place that does not move.
- P2300: the operation state "lives where the caller puts it" and is immovable once started, so the OS can hold its address. "work can be scheduled onto this thread with zero allocations" (§1.6.2).
- embassy: `TaskStorage = { TaskHeader, future }`, statically allocated.
- tokio: `Cell = { Header, Core, Trailer }`, one allocation.
- libuv: the request struct is the caller's, and the loop only links it.

**Why a fixed layout and not a former `D.Header`.** An async body names no driver: "the same body runs on either, and names neither" (4.11). A body that spawns prepares the child's cell, so the cell's type cannot depend on the driver. A `TaskCell(D, F, args)` with `D` left out would have a layout that an erased value changes, which lang.md 5 refuses. tokio's header has the same four words: state, `queue_next`, vtable, `owner_id`.

**Why no bell.** The end of a task is the driver's: it runs the task, so it sets `ended` and answers the joiner it finds in `waiter`. Today every task end rings a bell with a futex syscall. `audit.md` *measured* that syscall at 1440 of the 1680 instructions of a spawn and join on `inline`, and the bell at 16 of the 24 bytes of the smallest cell. A stop is the driver's bit, set through a request, so the driver can also cancel the in-flight operation at once (`ASYNC_CANCEL` on io_uring, `EV_DELETE` on kqueue). Bells stay a program's primitive, for what one task signals to another (C6, C7).

**Rejected.**
- *`D.Header` as a field of the record.* It makes every body that spawns name its driver.
- *A node the driver allocates per wait.* That is a malloc per request; no surveyed runtime does it.
- *Two words.* The joiner and the stop need a place.
- *An end bell and a stop bell in the cell* (the drafts of `tasks.md` and `requests.md`). That is 32 bytes and a syscall per end, for what the driver already knows.
- *Only the claim `Running` that the program holds.* It moves with the program, so a driver cannot link it into a queue.

**Cost.** 32 bytes per spawned task, on every driver. A child awaited in place has a `Frame` only, so the 32 bytes are paid once per spawn, never per level of nesting. For comparison:
- tokio: 32 bytes, in a cell aligned to 128 on x86-64 and arm64.
- async-task: 32 bytes.
- embassy: about 40 bytes, about 72 with its integrated timer.

### C2. The driver keeps a waiting task itself, keyed by the cell's address

**Proposed.** No ticket, no `park`, no `submit` in the record. A step hands its request to whoever runs it. On every driver that is the driver's own stepping loop, which:
- performs the request at once (`inline`, and a `threads` worker); or
- registers it with the system with the cell's address as its key: `data.ptr` for epoll, `udata` for kqueue, `user_data` for io_uring.

When the answer comes, the driver loads the step's code address from the header and calls it with the reply.

**Why.**
- The ticket and park pair is two calls and two types for one fact, "not answered yet". The ticket is the shape of a pull API, where whoever holds the ticket polls it. Nothing polls here: a step hands up its request, so the driver always knows what each task waits on.
- `submit` existed only for the library's loop `spawn_step`. Every driver must write a stepping loop anyway for the tasks it resumes, and `threads` already did (`work` is a copy of `spawn_step`).
- A loop in a record is allowed as a held name (lang.md 2.8), as `threads`' `park` holds `work` today.

**Cost per resume.**
- On `inline` and in a `threads` worker the loop is instanced at `F`, a key, so it calls `F.step` directly: 0 indirect calls.
- On an evented or ring driver: 1 load and 1 indirect call.
- A queue of tasks of different machines cannot do better. tokio calls `vtable.poll`, embassy `poll_fn`, async-task `vtable.run`, P2300's `run_loop` `__execute_fn_t`, libuv a callback.

**Rejected.**
- *A record field that resumes a task through a wrapper typed over `D.Loop`.* The wrapper's type would mention `D.Loop` in the header the loop links, a negative occurrence. So the header holds the bare step, and the driver's loop handles what the step asks.

### C3. No waker; the bell is the one wake that crosses drivers

**Proposed.** There is no `Waker`, no wake callback and no vtable. The request is the registration, and only the driver wakes its tasks. The one wake whose sender does not know the waiter's driver is a ring of a bell from another task, another thread or another driver. That one is a C protocol of fixed layout, called directly (C7).

**Why.** Rust has a `Waker` because a leaf future does its own I/O through a reactor the executor does not know. The vtable lets any reactor wake any executor: RFC 2592 chose it "since it allows for more flexible memory management schemes". In Luminus the leaves are a closed type, `Leaf`, and the driver performs every one, so that decoupling is given already. A waker here would cost:
- 16 bytes per registration;
- an indirect call per wake that the compiler cannot inline across;
- an atomic increment and decrement per clone and drop of an `Arc` waker;
- in tokio, besides, one CAS on the task's state per wake.

embassy kept the vtable and removed the refcount by making tasks `'static`. P2300 has no waker: the completion calls the receiver inside the operation state, whose address is known. Luminus has the P2300 shape, with the operation state being the task cell.

**Rejected.**
- *A waker given to each step.* An indirect call, and the driver learns nothing it does not know from the request.
- *A monomorphic `D.Waker`.* It reduces to the cell address the driver already holds.

### C4. The record has five fields

**Proposed.**
```
pub Driver = * type { pub Driver(
    Loop: function (inst: Name, home: ThreadId) -> Type,
    Send: function (S: Type) -> 0 Type,
    open: function (inst: Name, thread: ThreadId, root: Mask(thread, .Top), may: Blocking, heap: Heap,
                    done: List(Event), host: Host(done))
        -> (root, may, heap, host: Host(append(_, done)), made: Option(Loop(inst, thread))),
    close: function (inst: Name, thread: ThreadId, rt: Loop(inst, thread), heap: Heap) -> (heap),
    block_on: function (
        inst: Name, thread: ThreadId, F: const Machine, args: 0 F.Args, at: Ref(TaskCell(F, args)),
        rt: Loop(inst, thread), root: Mask(thread, .Top), may: Blocking,
        own: Fresh(F, args, at),          // header and result empty, state written by start
        send: Send(F.State(args)),
        done: List(Event), host: Host(done),
    ) -> Result((rt: Loop(inst, thread), root: Mask(thread, .Top), may: Blocking, host: Host(append(_, done)),
                 own: Ended(F, args, at)), Exited),   // result at .Init, frame and header empty
) };
```

`block_on` runs the future's machine as the root task of the loop, and runs every task it spawns, until the root ends. It is the one entry from code that is not async:
- tokio: `Runtime::block_on`;
- P2300: `sync_wait`;
- libuv: `uv_run` until no handle is left;
- Zig: the `main` of an `Io`.

The program-facing API is `driver.open`, `driver.close`, `driver.block_on`, plus `driver.Loop(D, inst, home)`, a one-field wrapper that gives inference its `D`, as `Instance` does today.

**Why each field.**

| Field | Why |
|---|---|
| `Loop` | The driver's state on its home thread, linear. Pinned to `home` because a driver whose `Send` is `Unit` resumes states that are not objective, which must not cross threads. |
| `Send` | What the driver asks of a task's state (was `Moves`): `Objective(S)` on `threads`, `Unit` on `inline`. It is Rust's `Send` bound, put on `tokio::spawn` and left off `spawn_local` for the same reason, as rationale 4.11 already says. |
| `open`, `close` | As today. `close` needs no count of live tasks: every `Task` is linear (C5), so a root cannot end with a child not joined, and `block_on` returns only when the root has ended. A `Task` given out in the root's result can only be joined through another `block_on` on the same loop before `close`, since a token cannot be dropped. |
| `block_on` | The one entry from sync code. Everything else is a request (C5). |

**What is proof-only, and why it stays.** `Send` is a `0 Type` family that differs per driver, so it cannot leave the record. Nothing else in the record is proof-only. The facts that the checker decides from a machine's types (`NoMask` of its state, output, slots and slot access) stay premises of `block_on`, decided at the call where `F` is known. The writer never writes them; only the signature carries them, bundled in one tracked record as `surface.md`'s `Own`.

**Rejected.**
- *`spawn` and `join` from sync code as fields.* A root spawns what it needs, so a sync caller needs one entry, not two. The tests that spawn three tasks from `main` write one async `main_task` that does it.
- *`turn`, `run` and `reap`.* `block_on` drives the loop. A task that wants another's end without waiting races its `.Join` against a deadline (`requests.md`).
- *Handles and rights.* Cross-thread work goes through a bell, which rings across threads.
  - glommio is thread-per-core with no cross-thread spawn: "locks are never necessary".
  - Pony's I/O thread sends a message and never calls into an actor.
  - What is lost: a thread that is no task cannot spawn onto a loop it does not own. tokio's `Handle` does that, with an inject queue and an `Arc`. No program here does it. A program that needs it gives the work to a task through a queue and a bell.

### C5. Spawning and joining from a task are requests, typed by erasure

**Proposed.** Two leaves, beside a read and a sleep. Neither names a machine, since a request cannot (point 1.12).
- `.Spawn(at, run, n, stake)`:
  - `at` is the address of a `TaskCell` already filled by the library function `driver.prepare(fut, at)`, which writes the first state and the header and creates an invariant at a fresh name `n` holding the cell's typed tokens.
  - `run` is the code address of a lambda made where `F` is known. It captures the invariant's fact erased, and its type names no machine.
  - `stake` is `Stake(n, 1)`.
  - The driver links the cell's header into its ready list and answers at once.
- `.Join(n, at)` is answered when that task has ended, with the `Stake` back. The parent's `Task(F, args, at, n)` names `F` in its state, as `Slots` does: that is no cycle, since `F` is defined above the parent. The parent opens the invariant and takes out the result at `.Init` and the frame and header empty.

A driver resumes such a task by calling `run`. `run` opens the invariant, calls `F.step` directly, writes back and closes. This is embassy's `poll_fn(TaskRef)`, a header address and a code address, with the typed tokens behind a name instead of behind `unsafe`. At run time it is two words of the header and 1 indirect call per resume. The invariant is ghost.

A `Task` is linear, so a task cannot end while it holds a child not joined. That is structured concurrency by linearity, with no runtime scope. `tasks.md` writes `join`, `JoinNext` of a group, races and scopes as async functions over these leaves (`surface.md` D10 makes them generic).

**Not yet probed.** The lambda that captures the invariant's fact and opens it, and the kind of invariant `threads` needs: `.Atomic`, opened for one instruction, or a `.Local` per thread handed over at the `pthread_create`. That is proof work for whoever writes the drivers. Point 1.12 shows only that the types line up.

**Why a request and not a call through a handle.**
- The driver holds the `Loop` whenever it performs a request, so its queue needs no shared memory, no handle, no rights, no invariant opened with the step's `Mask`, and no atomics on one thread.
- The cost is one stop per spawn: the state written back and a `Step` returned. A server spawns a task per connection and reads many times in each.
- On `inline`, `.Spawn` runs the child to its end inside the perform, which holds `Blocking`, and answers with a `Task` already ended.
- On `threads`, the worker that performs `.Spawn` starts a thread and keeps its handle in the child's header. `.Join` is a `pthread_join` with the worker's own `Blocking`.
- On an evented driver both are pushes and pops of its ready list.
- A `.Join` must be the driver's answer, because on an evented or ring driver the tokens of a finished cell are in the driver's loop, and only the driver can give them back.

**Why `Later` goes.** Agreed with `requests.md`. Point 1.5: a kept loser serves only the next `await`, as "await both" or "stop it", which the driver can do itself. `requests.md` proposes a deadline and a stop bell on every request in place of `.Any`. Either way the `Driver`, `Machine`, `State`, `Awaiting`, `StepOf` and `Slot` lose their `Later`, and so does LUS2044's first case.

**Settled with `tasks.md`.** `tasks.md`'s draft had `spawn` called from a step through a handle, and a join as `.Notify` on the bell plus a `claim` outside the record.
- `tasks.md` accepted the leaves on the condition that they can be typed. The design above types them. `tasks.md` gives up rights, `share` and `merge` either way.
- In machine terms the handle saves one stop per spawn, a state write, a return and a dispatch. It costs a word of `Ref(D.Shared)` in the state of a task that spawns, and one CAS on a pool.
- A handle meets the same wall as a typed leaf: its type sits in a state, and `Machine.State` closes the loop. So it would need the same erasure.
- A `.Join` saves the invariant keyed by the bell that `tasks.md`'s `claim` needed on an evented driver: the loop pairs a finished task with the joiner's request.

### C6. Bells: library functions, one vocabulary

**Proposed.**
- `event` and `close_event` leave the record.
- `driver.lus` gives `make_bell`, `end_bell`, `wait_bell` (blocks, asks `Blocking`) and `ring_bell`.
- The fact of a ring is `Rung(ev)` (was `Fired`). `Bell`, `Listen` and `Ring` keep their names.
- A program allocates a bell as any cell.

**Why.**
- A bell is a word whose ring "takes no handle of a driver" (`driver.lus`). Both drivers' `event`s are the same text.
- Today one object has four metaphors, `Bell`, `make_event`, `wake_event` and `Fired`. A model that writes `ring_bell` (the extern's name) and gets `Fired` back has to learn the mapping.

**Rejected.** `Event` for the type, which clashes with `Event` of the trace.

### C7. A ring makes a syscall only when someone sleeps

**Proposed.** A `Bell` stays 16 bytes, `{ state: u32, pad, waiter: u64 }`.
- `state` is 0 (not rung), 1 (rung) or 2 (a waiter sleeps).
- `wait_bell` CASes 0 to 2 and sleeps on the futex while the state is 2.
- `ring_bell` swaps the state to 1 and does more only when the old state was 2:
  - `waiter` is 0: a futex wake;
  - `waiter` is not 0: it is the address of the waiting task's header in an evented loop, whose first word links it into the loop's inbox `{ head: atomic u64, fd: u64 }`. `ring_bell` pushes it with one CAS, and writes 8 bytes to the loop's eventfd (Linux) or pipe (macOS) only on the empty-to-non-empty edge.
- `tasks.md`'s group mask is a third use of `waiter`, which that session defines.

**Why.**
- Rust std's futex `Parker` is this three-state word. tokio's unpark is `swap(NOTIFIED)` and writes to the eventfd only "if the driver is actually blocked". embassy's wake is a `fetch_or`, a CAS push, and a `pend` only on the empty edge.
- Today every task end pays a futex syscall, about 0.1 to 1 µs, for a bell nobody waits on.
- A task that awaits a bell (`.Notify`) is parked in an evented loop, and the ring may come from another thread, so the loop must find the task in O(1), not by scanning its waiters.

**Rejected.**
- *A vtable in the bell, a Rust `Waker`.* An indirect call on every cross-driver ring.
- *A bell typed by its driver.* It loses the ring across drivers.

**Trust boundary.** `wait_bell` and `ring_bell` stay externs. The protocol is in C, as today.

## 4. The four drivers against the new contract

| Driver | `Loop` | Stepping | `.Spawn`, `.Join` | Per request | Per resume |
|---|---|---|---|---|---|
| `inline` | a `* type` of one constructor, 0 bytes, which counts as `1` (*checked*; so the `u8` and the static `nowhere` go) | `block_on` calls `F.step` directly and performs each request with the blocking call of `system.lus` | `.Spawn` runs the child to its end there; `.Join` takes the ended cell apart | 1 syscall | 0 indirect calls |
| `threads` (`workers.lus`) | 0 bytes | the root runs on the calling thread | `.Spawn` starts a thread whose loop is `work` instanced at `F`, keeping the `Thread` in the header; `.Join` is `pthread_join` | 1 syscall on the worker; a `pthread_create` per spawn | 0 indirect calls |
| evented (kqueue, epoll) | the kq or epoll fd, the inbox, a ready list, a timer heap over cells, and the ghost task map | a request is tried non-blocking, else registered with the cell's address as key; a turn is one `kevent` or `epoll_wait`, then for each event the now-ready read and a call of `header.step` | push and pop of the ready list | 1 `read`/`write` + a share of one wait syscall | 1 load + 1 indirect call |
| ring (io_uring) | the ring, the inbox, the ghost task map | an SQE with `user_data` = cell address; `io_uring_enter` submits and waits in one call | the same | 1/N syscall for a batch of N, 0 with SQPOLL | 1 load + 1 indirect call |

On the ring driver a buffer stays in the task's frame and the task stays parked, so the kernel writes memory nothing else touches until the CQE. tokio-uring needed a slab because a Rust future can be dropped while the kernel writes. Here a task is linear and cannot be dropped.

Not in the repository yet, and not changed by this contract: no extern of `system.lus` reaches epoll, kqueue or io_uring, and no call gives a `.NonBlocking` descriptor (lang.md 4.11).

## 5. Costs in machine terms

| | Today `inline` | Today `threads` | Proposed `inline` | Proposed evented | tokio | embassy | async-task |
|---|---|---|---|---|---|---|---|
| Overhead per spawned task | bell 16 | bell 16 | header 32 | header 32 | header 32 in a cell aligned to 128 | header ≈ 40 (≈ 72 with timers) | header 32 |
| Leaf child in its parent | 32 (*measured*) | 32 | 1 (*estimate*, `surface.md`) | 1 | the future in place | the same | the same |
| Parent awaiting a leaf twice | 96 (*measured*) | 96 | 1 (*estimate*: slots by callee) | 1 | | | |
| Indirect calls per resume | 0 | 1 (`Job.step`) | 0 | 1 | 1 | 1 | 1 |
| Atomics per local wake | 0 | 0 | 0 | 0 | 1 CAS + refcount | 1 `fetch_or` + 1 CAS | 1 CAS |
| Allocations per request | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Syscalls per task end with no waiter | 1 | 1 + `pthread_join` | 0 | 0 | 0 | 0 | 0 |
| Returned at each stop | `Step` 80 bytes | the same | `Step` 56 bytes after `requests.md` | the same | `Poll`, 1 word + output | the same | the same |

The `Step` returned by value is the one cost that grows against Rust. `surface.md` and `requests.md` leave it to the measuring session (`measurements.md`), which can see whether LLVM removes it on `inline`, where `block_on`, the step and the perform are all direct calls.

## 6. What the contract holds for the checker, not the runtime

| Today | Proposed |
|---|---|
| `hold`, whose body is the identity | gone (C5) |
| `Later`, erased in every state | gone (C5) |
| `Moves` | `Send`, the one proof-only field of the record |
| `Right`, `rights`, parts | gone (C4) |
| `Ticket`'s `n` | gone with `Ticket` |
| `first` and the erased `start` | gone (`surface.md` D1) |
| `Capturable(Args)` | gone (`surface.md` D2) |
| `Needs` | gone (`surface.md` D1) |
| `plain`, `gives`, `slots`, `holds` | decided at the call of `block_on`, bundled in one tracked record |
| `Fired` | `Rung` |
| `Listen`, `Ring` | kept: they are the linear protocol of the bell |
| the ghost task map | new, inside each driver's `Loop`, one piece per `Task` |

## 7. Conflicts between `surface.md` and `contract.md`, resolved

| # | Conflict | Resolved | Reason |
|---|---|---|---|
| 1 | `contract.md` had the state and the result share bytes in one cell. `surface.md` has the result outside the frame, written through `out`. | `surface.md`'s | A child's result goes straight where its parent wants it, with no copy out of a shared region. The union would save one `Output` per spawned task only, never per level. |
| 2 | The name of the spawned cell: `surface.md` says `Root`, `contract.md` `TaskCell`. | `TaskCell` | It is the cell a program allocates to spawn a task. "Task cell" says that, and "root" names a place in a tree the program does not see. |
| 3 | `surface.md` asked whether the handle should be `JoinHandle` rather than `Task`. | `Task` | It is the word of C#, Python's asyncio, Swift and smol for the handle of a running asynchronous operation. Rust's `JoinHandle` is the outlier. |
| 4 | `contract.md` had a driver former `Header`, and `surface.md` a bell on the root. | A fixed 32-byte header, no bell (C1, agreed with `tasks.md`) | `surface.md`'s driver-agnostic body makes the fixed layout necessary: a body that spawns prepares the child's cell. A bell is a syscall per end for what the driver knows. |
| 5 | `contract.md` moved the `NoMask` facts into the `Machine`. | Kept as premises decided at the call | That keeps the machine at `surface.md`'s 8 fields; the writer never writes them either way. |
| 6 | `surface.md`'s D7 has a LUS2044 text for `Later`. | Dropped | `Later` leaves. |

## 7a. `audit.md`'s audit against this proposal

`audit.md` audited the three files and measured them. Its seven cuts, taken one by one:

| Cut | `audit.md` | Here | Reason where it differs |
|---|---|---|---|
| 1 | delete what has no caller | taken | |
| 2 | `spawn` and `join` only; `spawn_step` and `reap` go | taken, further: `block_on` is the only sync entry, and spawning and joining are requests (C4, C5) | |
| 3 | the driver writes `join`; the bell leaves the task | taken (C1): the end is the driver's, with no bell and no syscall | |
| 4 | the proof binders of `spawn` come from the `Machine` | half | `Capturable` goes (`surface.md` D2). The `NoMask` facts stay premises of `block_on`, decided at the call, so that a machine written by hand does not write four more fields. Either way the writer of a program writes none. |
| 5 | no instance, handle or rights (5b: a partless handle) | handles and rights go; the `Loop` stays | A program generic in `D` must run on an evented or ring driver, whose loop holds an fd and a ready list. The record has to give every driver that place, or a generic program cannot be written once. `open` and `close` cost 2 instructions (`audit.md` *measured*), and 0 bytes on `inline`. |
| 6 | a task runs from its first state on one thread: no tickets, no `park` | taken (C2) | `audit.md` left the shape of a loop driver for later. C2 and section 4 show that it needs no tickets either: the key is the cell's address. So the record is written once for the four kinds. |
| 7 | no `Later`, no `hold`; `Any` removed until a driver can race | `Later` and `hold` go (C5); `.Any` is `requests.md`'s | |

`audit.md`'s rules R1 to R7: R1 is C1; R2 is cut 4 above; R3 is cut 5 above; R5 is C2, where every driver's loop is held by name, so the exception of 2.8 keeps its use.

R4 needs no change of rule. *Checked* at `791ef0b8`: a `* type` of one constructor is 0 bytes and fills a record former that counts as `1`. Only the rationale's sentence "`inline`'s loop state is a byte" is wrong.

`audit.md`'s names: `Event` or `Notify` for the bell. Not taken, because `Event` is the trace's word in `effects.lus`. `Bell`, `ring` and `Rung` keep one metaphor (C6).

## 8. The four settled items

The user lifted the limit. Each was looked at from both areas, and neither found an objective reason against it.
- **`await` postfix.** Keep. `surface.md` D6 makes the promised `f().await.x` and `match e.await` hold, which the compiler refuses today.
- **Safety, never liveness.** Keep. A `block_on` whose root waits on a bell nobody rings never returns. That is liveness, rightly the program's. `Pending` and the linear `Task` already catch what a checker can see: a future never run, a task never joined.
- **A step never holds `Blocking`.** Keep. An evented or ring driver cannot work otherwise. `inline` blocks inside its own perform, which holds the thread's `Blocking`. The cost, a request built and taken apart where a call would do, is a measurement for `measurements.md`, not an argument.
- **The trace in `Host(done)`.** Keep. On an evented loop `block_on` appends the steps of every task it runs, interleaved. The rule already makes a task's trace the driver's. `tasks.md` proposes a `Host` per task, with `.Spawned` and `.Joined(did)` as `threads.lus` writes; that is `tasks.md`'s and the trace owners' to settle, and the record carries `host` through `block_on` either way.

One rationale changes. "`inline`'s loop state is a byte" rests on `Unit` being class `0`. A `* type` of one constructor is 0 bytes and counts as `1` (*checked*).

## 9. Names

| Today | Proposed | Why |
|---|---|---|
| `Driver` | keep | Tokio's word; rationale 4.11 says why |
| `Loop` (record), `Instance` (program) | `D.Loop`, `driver.Loop(D, inst, home)` | the event loop of libuv, tokio and Python; one word for one thing seen from two sides |
| `Moves` | `Send` | the bound of `tokio::spawn` |
| (none) | `block_on` | tokio's, futures-rs's and smol's name for exactly this |
| `TaskCell` | `TaskCell` (spawned), `Frame` (`surface.md`, embedded) | a coroutine frame in C++, Zig and LLVM |
| `Task` | `Task` | C#, Python, Swift, smol |
| `Asks`, `Children`, `Kids`, `begin` | `Awaiting`, `Slots`, `SlotAccess`, `start` | `surface.md` section 8 |
| `make_event`, `end_event`, `wait_event`, `wake_event`, `Fired` | `make_bell`, `end_bell`, `wait_bell`, `ring_bell`, `Rung` | one metaphor; the externs are already `wait_bell` and `ring_bell` |
| the driver value `threads` | `workers` (`tasks.md`) | its file is `workers.lus`, and `threads` is the module of OS threads |
| `Ticket`, `park`, `finish`, `submit`, `try_claim`, `reap`, `claim`, `turn`, `run`, `event`, `close_event`, `Shared`, `Handle`, `Right`, `rights`, `share`, `merge`, `hold`, `Later`, `Running`, `spawn_step`, `Needs`, `Cell` | gone | C1 to C6, `surface.md` D1 |

## 10. Taste, kept short

- Whether a driver steps a spawned task at once or queues it: each driver's choice.
- `Rung` over `Heard`.
- `surface.md`'s `Own` record of four tokens rather than four binders.

## 11. Open, and with whom

- **`tasks.md`: spawn and join from a task.** Settled: typed leaves over an invariant at a `Name` (C5). The step that is not probed yet is the lambda that captures the invariant's fact and opens it.
- **`requests.md` and `tasks.md`: the stop.** `tasks.md` makes the stop a bit of the header that the driver reads, with a bound of `(until, shielded)`, in place of `requests.md`'s stop bell. They settle it in their combined proposal. Either way `Later` leaves, and the record does not change.
- **An async body that spawns must allocate the child's cell.** That needs a `Heap`, which no step has. The task can keep the token in its state, or `.Spawn` can take the allocation. This is `tasks.md`'s to decide.
- **A gap in 4.2, found by `tasks.md`.** `main` may end with a static cell that holds a linear value, and `lus check` accepts it. `tasks.md` proposes that at `main`'s end the content of a static cell is `.Uninit` or of class `*`, as LUS4006 asks of a local. It matters here because a `Task` parked in a static cell would escape the linearity that C4 relies on to close the loop safely.
- **`measurements.md` measures** whether the `Step` returned by value survives LLVM on `inline`.

## 12. Changes, section by section

**lang.md 2.5.** `surface.md`'s list: what a call gives, `e.await`, where it stands, what a stop cannot keep (less `Later`), recursion, and generic async functions.

**lang.md 4.11.**
- `Machine`: 8 fields.
- "Requests and replies": `Later`, `Resume`, `Cancel` and `Raced.rest` go (`requests.md`). `.Spawn` and `.Join` are added.
- "The cell of a task": `TaskCell` and `Frame`.
- "The type of a step": over `F` and `args`, with `Own`.
- "Slots": by callee.
- "`hold`": deleted.
- "Spawning and joining": requests, plus `block_on`.
- "What a driver asks of a state": `Send`.
- "The record of a driver": five fields.
- "The loop of a driver": each driver's own.
- "Rights and handles": deleted.
- "Bells": four functions, `Rung`, and the protocol.
- "`inline`" and "`threads`": as in section 4.

**rationale.md 4.11.**
- Edit in place:
  - "A `Machine` is a record over the driver's `Later`": now over the arguments.
  - "A task's cell is fixed at the state it started with": now indexed by `args`.
  - "The first state is an erased function": `start` gives the fresh fact.
  - "`Capturable(Args)` is the step's": gone.
  - "A driver says what it asks of a task's state": now `Send`.
  - "The driver gives a step `hold`": deleted.
  - "A program spawns an async function by its future": now a request, and `block_on`.
  - "A driver's loops are plain functions": each driver's own.
  - "The right to use an instance": replaced by the linear `Task`.
  - "`inline`'s loop state is a byte": zero bytes.
- New entries: the fixed header (C1); no waker (C3); the bell protocol (C7); slots by callee (`surface.md` D4).

**std/driver.lus.**
- Goes: the rights law, `Right`, `Handle`, `Instance`, `share`, `merge`, `run`, `spawn_step`, `reap`, `hold`, `Later`, `Kept`'s role, `Raced.rest`, `Resume`, `Cancel`, `Needs`, `Cell`, `start_machine`'s erased start, `event`, `close_event`.
- Changes: `Driver` (five fields), `TaskCell`, `Frame`, `Slot`, `Task`, `StepOf`, `Own`, `block_on`, the four bell functions.

**std/inline.lus.** `block_on` and the perform of each leaf, `.Spawn` and `.Join` included. Everything else goes.

**std/workers.lus.** `block_on`, `work` instanced at `F`, `.Spawn` as `threads_of.spawn`, `.Join` as `threads_of.join`. The driver value is renamed `workers`.

**The C of the bell.** The three-state word and the inbox push. The task's end needs no C: the bell leaves the task, and the 16 fixtures that carry the 43-line futex file lose it, except those that use `.Notify`.

**Tests.** Each test that spawns from `main` writes one async root and calls `block_on`. The tests of `share` and `merge` go.

## 13. Sources

- Rust: `library/core/src/task/wake.rs`; rust-lang/rfcs `text/2592-futures.md`; rust-lang/rust#57992, #59725; `library/alloc/src/task.rs`.
- tokio: `runtime/task/{core,state,raw,join,harness,waker}.rs`; `runtime/io/{scheduled_io,registration,driver}.rs`; `runtime/scheduler/multi_thread/park.rs`; `scheduler/current_thread/mod.rs`; tokio-uring `DESIGN.md`.
- embassy: `embassy-executor/src/raw/{mod,waker,run_queue,state_atomics}.rs`; `embassy-sync/src/{signal,waitqueue/atomic_waker}.rs`; `embassy-time-queue-utils/src/queue_integrated.rs`; the embassy book.
- smol: `async-task/src/{header,raw,state}.rs`; `async-executor/src/lib.rs`; `async-io/src/reactor.rs`.
- P2300R10 §1.3–1.9, §4.9–4.17, §5.1–5.3, §34.8; P2175R0; stdexec `__run_loop.hpp`, `stop_token.hpp`; Niebler, "Structured Concurrency" (2020).
- libuv docs: design, request, handle, async, loop, threadpool; `include/uv.h`; `src/threadpool.c`.
- glommio: Datadog's introduction; `sys/uring.rs`, `sys/source.rs`.
- io_uring(7), io_uring_sqpoll(7), io_uring_prep_cancel(3), io_uring_prep_multishot_accept(3); Jasny et al. 2025, arXiv 2512.04859.
- Pony: tutorial (scheduler, backpressure, ASIO); `libponyrt/asio/{asio,epoll,event}.c`.
- Zig: 0.16.0 release notes; Kelley, "Zig's new async I/O"; `lib/std/Io.zig`, `lib/std/Io/IoUring.zig`.
- `surface.md`'s sources for the machine:  section by section.
