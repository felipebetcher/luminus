# Tasks: the design checked against every use, and against what others found

Research and design check. Nothing here is decided until it is in
`lang.md`. It continues `concurrency.md`, whose recommendation it takes as
the starting point, and the trace of `Host` that `README.md` item 5 decides.
Three rounds: the first against what other systems suffer (sections 3 to
5), the second against programs that are valid and were refused (section
6), the third against soundness, against a runtime written in pure Luminus,
and against the compiler as it is (section 7).

Tags on claims: **[P]** read in the primary source, **[S]** from a summary
or snippet, **[inference]** reasoning, not a source's claim.

## 1. Summary

1. The design, as it stands after three rounds, refuses no program that is
   memory-safe and provable, at the cost its machine code implies. Two
   shapes stay verbose, not refused: recursion without bound that suspends
   at every level, and an async function that awaits itself; both are an
   explicit stack of frames in the heap or in static memory.
2. The first round found eight gaps against what other systems suffer; the
   second found twenty-four valid programs the first draft refused; the
   third found two soundness holes in the signatures of the second draft,
   a forged `first` at `join` and a `close` that class `1` does not guard,
   and twenty-eight places where a runtime in pure Luminus could not be
   written against them or where the signatures did not compose. Section 2
   is the design with every fix in, where 2b and 2c do not say
   otherwise; sections 6, 7, 7b, 7c, 7d, 7e and 7f say what was wrong.
3. Every documented problem of Rust's async, of Zig's `Io`, of Kotlin,
   Swift, Go, OCaml 5 and WasmFX that was found has a cause, and the cause
   is absent here or is a checked rule (section 5). Of liveness, what is the
   runtime's own is a fact on its trace, given per iteration by `turn` and
   stated per instance as its policy; what is the world's is the premise of
   an extern's lemma (section 9).
4. The compiler was read and probed: the found `done` works today; the
   merge after a `match` is a change of tens of lines; the finder's step
   for `append(_, done)` is a module of a few hundred lines whose proof the
   kernel already knows how to check; the cost of the index is quadratic today and has two named
   fixes; LUS4020 is fixed (section 7, H27 to H32).

## 2. The design, after three rounds

The surface a program sees was redrawn after this section was written:
no key in a task, a call that builds a `Future(F, first)`, `await` as
the one stop, `driver.spawn` for the background, and the record named
`Driver` (2b, 7c to 7f). The record below is the author's side; where
it and 2c differ, 2c is current: there the formers are `Loop`,
`Shared`, `Right`, `Running`, `Ticket`, `Block`, `Launch`, the handle
is an address and a right, `Running` and `Task` carry `first`, and
`Step` and `Wake` are plain types. What 2c changed: `Runtime` takes no `id`; `Handle(inst)`
names no thread and is shared by `share` and `merge`; `StepOf` takes no
`Handle` and gives the request up in `Wait(want)`, the reply coming down
in `Wake`; `submit` and `try_claim` are the driver's and take `rt`;
`spawn` takes `Launch(thread)` and the cell's bell; `reap` and `claim`
take the `Host` and append `.Joined`; the `await` field, `join` taking
`Blocking` and the step holding the handle are gone; `.Notify` takes the
whole `Listen`; `Task` holds the `Listen` of its bell. What section 2
keeps and 2c leaves out: `Home` and `here`, `Fair`, `Inv`, `cancel`,
`try_cancel`, `adopt`, `wait_op`, the ring of a `Ticket`, the ghost
counter of `close`.

Signatures as they would go in `std/`. `done`, `did`, `ran`, `mine`,
`first` and every `0` binder are erased and found, so calls do not write
them. A `...` stands for binders the line beside it already shows.

```
// effects.lus
pub extern Host: function (done: List(Event)) -> tracked Type;
pub extern Blocking: tracked Type;      // the right to wait on an agent that may never act; never stored, as a Mask

// system.lus
pub Descriptor = type { Descriptor(number: i32) };                       // as today, copied
pub Waits = type { Never, Blocking, NonBlocking };                       // a regular file never waits
pub Open = tracked type (file: Descriptor, waits: Waits) { Open };        // the mode is on the token, not on the copy
pub May = function (waits: Waits) -> tracked Type { match waits { .Blocking { Blocking } _ { Unit } } };
extern read: function (file: Descriptor, open: Open(file, waits), may: May(waits), done, host: Host(done), ...)
    -> (open, may, host: Host(.Cons(.Read(...), done)), ...);
pub set_nonblocking: function (file, open: Open(file, .Blocking), ...) -> (open: Open(file, .NonBlocking), ...);

// runtime.lus
pub Request = type { Read(file, open, n, at, access), Write(...), Accept(...), Connect(...), Sleep(ns: u64),
                     Signal(set: SignalSet), JoinThread(R: Type, thread: Thread(R)), Notify(ev: Ref(u64), listen: Listen(ev)), ... };
pub Reply = function (want: Request) -> Type { ... };                   // what came, the access included
pub Step = type { Done, Wait };                                           // carries nothing
pub Wake = type { Start, Yielded, Cancelled, Done(hint: u64) };          // no token: a hint which ticket may be ready
pub Policy = function (P: function (did: List(Event)) -> 0 Type) -> 0 Type { ... };   // P closed under append

pub Runtime = * type {
    pub Runtime(
        State: function (inst: Name, home: ThreadId) -> Type,                  // one per worker
        Task: function (inst: Name, S: Type, at: Ref(TaskCell(S, T, first)), T: function (first: S) -> Type,
                        first: S, Inv: function (mine: List(Event), state: S) -> 0 Type, home: ThreadId) -> 1 Type,
        Ticket: function (inst: Name, ring: Name, n: Nat, want: Request) -> 1 Type,
        Completed: function (inst: Name, ring: Name, n: Nat, want: Request) -> 1 Type,
        Handle: function (inst: Name, thread: ThreadId) -> 1 Type,              // one word: this worker; main gets one at open
        Block: function (thread: ThreadId) -> tracked Type,                    // Blocking on threads; Unit on evented
        Home: function (home: ThreadId, thread: ThreadId) -> 0 Type,           // Eq(home, thread) where tasks are pinned; Unit on a pool
        Fair: function (did: List(Event)) -> 0 Type,                           // what one turn proves; closed under append
        open: function (thread, root: Mask(thread, .Top), may: Blocking, done, host: Host(done))
            -> (root, may, host, inst: Name, rt: Ref(State(inst, thread)), running: Access(rt, _), handle: Handle(inst, thread), ...),
        close: function (inst, rt, running, handle, all: Alive(inst, 0), ...) -> ...,  // the counter back whole: no task, no ticket alive
        turn: function (inst, rt, running, thread, root: Mask(thread, .Top), may: Blocking, done, host: Host(done))
            -> Result((did, host: Host(append(did, done)), running, root, may, fair: Fair(did)), Exited),   // one iteration
        spawn: function (inst, S, T, first, Inv, home, handle: Handle(inst, thread), thread, root: Mask(thread, bound),
                         at: Ref(TaskCell(S, T, first)), state: Access(at.state, .Init(first)), slot: Access(at.result, .Uninit),
                         kept: Inv(.Nil, first), plain: NoThread(S), done, host: Host(done),
                         step: StepOf(Completed, Handle, Block, Home, inst, S, T, first, Inv, home))
            -> (handle, root, host: Host(.Cons(.Spawned, done)),
                made: Result(Task(inst, S, at, T, first, Inv, home), (state: Access(at.state, .Init(first)), slot: Access(at.result, .Uninit)))),
        submit: function (inst, handle, thread, root, want: Request, done, host: Host(done))
            -> (handle, root, host: Host(.Cons(.Requested(want), done)),
                made: Result(Reply(want), Ticket(inst, _, _, want))),                 // done at once, or in flight
        try_claim: function (inst, handle, thread, root, ticket: Ticket(inst, r, n, w), done, host: Host(done))
            -> (handle, root, host: Host(append(outcome, done)), made: Result(Reply(w), Ticket(inst, r, n, w))),   // the one source of a reply
        cancel_op: function (..., ticket: Ticket(inst, r, n, w), ...) -> (..., left: Result(Reply(w), Ticket(inst, r, n, w))),
        adopt: function (..., ticket, ...) -> (..., ticket),                    // completions now wake this task
        wait_op: function (inst, rt, running, thread, root, may: Blocking, ticket, done, host)
            -> Result((running, root, may, host: Host(...), got: Reply(w)), Exited),   // a holder that is no task; drives the loop
        event: function (inst, handle, ...) -> (handle, ev: Ref(u64), listen: Listen(ev), ring: Ring(ev)),   // a sticky counter
        wake: function (ev: Ref(u64), ring: Ring(ev), thread, root) -> (ring, root),                          // from any thread
        await: function (..., task: Task(...), ...) -> (..., task, ticket: Ticket(inst, _, _, .Notify(_, _))),
        reap: function (inst, handle, thread, root, task: Task(inst, S, at, T, first, Inv, home), done, host: Host(done))
            -> (handle, root, left: Result((mine, last: 0 S, kept: Inv(mine, last), host: Host(.Cons(.Joined(mine), done)),
                                            result: Access(at.result, .Init(_)), state: Access(at.state, .Uninit)),
                                           (task, host))),
        join: function (inst, rt, running, thread, root, may: Blocking, task, done, host: Host(done))
            -> Result((ran, mine, host: Host(.Cons(.Joined(mine), append(ran, done))), running, root, may,
                       result: Access(at.result, .Init(_)), state: Access(at.state, .Uninit), ...), Exited),   // drives the loop
        cancel: function (..., task, done, host: Host(done)) -> (..., task, host: Host(.Cons(.Cancelled, done))),   // a request
        try_cancel: function (..., task, done, host: Host(done))
            -> (..., left: Result((mine, host: Host(.Cons(.Cancelled(mine), done)), state: Access(at.state, .Init(_)), slot: Access(at.result, .Uninit)), (task, host))),
        perform: function (inst, rt, running, thread, root, may: Blocking, want, done, host: Host(done))
            -> Result((running, root, may, host: Host(append(outcome, done)), got: Reply(want)), Exited),
    ),
};

pub TaskCell = type (S: Type, T: function (first: S) -> Type, first: S) { TaskCell(state: S, result: T(first)) };

// what a task is: the step the runtime calls; indexed by the fields of the record that come before it, as
// Allocator's fields are by State, so the record is positive (2.4) and the type holds no key binder (2.15)
pub StepOf = function (Completed, Handle, Block, Home, inst: Name, S: Type, T: function (first: S) -> Type,
                       first: S, Inv: function (mine: List(Event), state: S) -> 0 Type, home: ThreadId) -> Type {
    function (at: Ref(TaskCell(S, T, first)), state: 0 S, cell: Access(at.state, .Init(state)), slot: Access(at.result, .Uninit),
              mine: List(Event), kept: Inv(mine, state), got: Wake,
              handle: Handle(inst, thread), done: List(Event), host: Host(done),
              thread: ThreadId, root: Mask(thread, .Top), may: Block(thread), here: Home(home, thread))
        -> Result((did, host: Host(append(did, done)), next: Step, after: 0 S,
                   cell: CellAfter(S, T, first, at, next, after), kept: Inv(append(did, mine), after),
                   handle, root, may), Exited)
};
pub CellAfter = function (S, T, first, at: Ref(TaskCell(S, T, first)), next: Step, after: S) -> tracked Type {
    match next {
        .Wait { (state: Access(at.state, .Init(after)), slot: Access(at.result, .Uninit)) }
        .Done { (state: Access(at.state, .Uninit), result: Access(at.result, .Init(_))) }
    }
};
```

The rules behind the signatures:

- **A task lives at an address, and the handle names everything.** The
  task's record is a `TaskCell`: the state, and a slot for the result.
  `spawn` takes the address and the accesses to both fields, cut by field
  (2.10). The handle is `Task(inst, S, at, T, first, Inv, home)`: the
  instance, the cell, the result's family, the state the task began with,
  the invariant it carries and its home thread, so nothing in `join`,
  `reap` or `try_cancel` is free: a forged `first` would give an access at
  an address of the forger's choice. A buffer the task lends to a ticket is
  a sibling field of its own record, `at.buf`, cut at spawn, its access a
  field of the state; the state's access comes back whole. A `task
  function` is lowered the same way: a local whose address crosses a `wait`
  is a sibling field of the frame. A cell that is a local is whole at its
  `}`, as 2.10 asks, which is what forces a `join` or `reap` before the
  frame ends.
- **The step has one ABI.** Its binders of type `S` and `T` are `0`, "marks
  are inferred nowhere" (1.2), so a runtime compiled once calls any step
  with the cell's address alone, and no `S` is copied: `.Wait` and `.Done`
  carry nothing; the result is written in the record's own slot, and
  `reap`, compiled per `S` and `T` as fields of the key, reads it there.
  The step holds the `Host`, the `Mask`, the `Handle`, `Block` and `Home`
  only while it runs, and gives them back at every exit. None is in `S`:
  `NoThread(S)`.
- **Never stored.** `Host`, `Blocking`, `Mask` and `Opened` are never
  stored: not in a cell, an invariant content, a `Trade`, a thread's or
  task's state, nor a thread's or task's result. LUS4025, written for the
  `Mask`, covers the four, and `NoThread` is asked wherever `NoMask` is,
  and of `R(state)` and `T(first)`. So a step on an evented loop can take a
  `Blocking` from nowhere, and a second `Host` from nowhere, and `Blocking`
  needs no thread in its index. It reaches a thread from `main`, from
  `spawn`'s `run`, or from a runtime whose `Block` hands it to its steps.
- **The step knows its thread where it matters.** `Home(home, thread)` is
  `Eq(home, thread)` on an instance that pins, `Unit` on a pool. A task
  records its home at `spawn`; `State` is per worker and names its thread;
  `turn` on a pinning instance is called with the worker's own `thread`,
  and nothing builds a `ThreadId` (4.8), so the fact comes from the queue:
  each entry of a worker's queue carries `Eq(entry.home, worker)`. A pinned
  task opens a `.Local(home)` invariant and uses `Pending(P, home)` and
  `Acquires(v, home)` across a wait; on a pool those are refused, rightly.
- **Every operation on shared state takes the `Mask`.** `submit`,
  `try_claim`, `cancel_op`, `adopt`, `await`, `reap`, `cancel`,
  `try_cancel`, `spawn`, `wake`, `wait_op`, `join`, `perform`: each takes
  `thread` and `root` and gives them back, since "every instruction, and
  `releases_in`, takes the `Mask` of its thread" (4.10) and a `Mask` is
  never stored. The step lends its `root`.
- **One reply per completion.** `submit` finishes the operation at once
  where it can, Tokio's try-first [P], and gives the `Reply`; else a
  `Ticket`. A task is woken on the completion of any ticket it holds, with
  a hint and no token; `try_claim` of a ticket is the one source of its
  reply, so no completion is ever a stray value a step cannot dispose of.
  The ticket and the completion agree on `want` by the instance's ghost map
  from `(ring, n)` to the request, a fragment in the ticket and the whole in
  the runtime's state (`Own`, 4.9), so a pure runtime proves `Eq(w, w2)` and
  never reuses a live id; a kernel runtime's lemma says: a fresh
  `(ring, user_data)` per submission, exactly one final completion per
  submission and two for a cancel, the completion read at acquire,
  `FEAT_NODROP`. `try_claim` on a foreign ring gives the ticket back. A
  multishot ticket gives a buffer back per completion and changes its
  index; `provide` moves one in.
- **Cancel is not drop.** `cancel` is a request: the task wakes with
  `.Cancelled`, runs its own cleanup, may finish a critical section first,
  and ends by `.Done`. `try_cancel` gives the cell back only while the task
  is parked, a CAS on the task's state word at acquire against the waker's,
  for an owner that knows `S`; the tickets in the state it returns keep
  their registration, and the runtime routes their completions to an orphan
  queue that `adopt` or `wait_op` drains. `cancel_op` gives the reply when
  the kernel got there first, or the ticket again while the operation
  runs, and removes the completion from delivery in the same step, so
  nothing is delivered twice. Nothing blocks in a destructor, because
  there is none.
- **Waiting is a request.** Every operation that waits on an agent that may
  never act takes `Blocking`: a read on a blocking descriptor, `accept`,
  `connect`, `sleep`, `poll` with a timeout, `open` of a FIFO,
  `threads.join`, `mutex.lock`, `perform`, `turn`, `join`, `wait_op`. The
  wait is on the token `Open(file, waits)`, set by `open` from its flags
  and changed by `set_nonblocking`, never on the descriptor, which is
  copied; a regular file is `.Never`, and the descriptors `main` inherits
  are `.Blocking`. Disk I/O, `socket`, `bind`, `getenv`, `now`,
  `threads.spawn` and a read on a `.NonBlocking` token take none. On
  `evented` a step has `Unit` where it would need `Blocking`; on `threads`
  it has `Blocking`, since the thread is its own. An instance may hand
  `Blocking` to its steps anyway: the discipline is the instance's.
- **One generic wait.** `event` gives a sticky counter, eventfd-like, so no
  wake is lost between a check and a `submit`; `.Notify` takes a `Listen`
  part and `wake` a `Ring` part of its token, as `mutex.lock` takes parts
  of a `Seen` and a `Stake`, so no `wake` reaches a freed cell. Channels,
  semaphores, a task waiting for a task, a task waiting for a thread, a
  sibling cancelling without a handle: library over it.
- **A step may not end.** No rule asks a step to end. A task that spins on
  an atomic, clones an `Arc` (a CAS loop), or runs an interpreter for ever
  is a step. What a runtime proves of its loop is `Fair`: `turn` is one
  iteration and gives `Fair(did)`; `Fair` is closed under `append`, so
  `run`, a library `loop unbounded` over `turn`, carries `Fair(ran)` as a
  `0` state checked at every `self`, and a server that never returns has
  it at every iteration boundary. `evented`'s says that between a
  `.Resumed(t)` and its `.Returned(t)` every other completion waits, and
  every completion is followed by its resume before the next poll, given
  that each step returns. A priority or budget scheduler states its own.
- **Three obligations of the loop**, as rules and as the kernel runtime's
  lemma: no task is resumed twice at once; no completion is delivered
  twice; a ring's completion queue has one consumer.
- **The trace, written long.** Every effect gives `Host(.Cons(event,
  done))`. An operation gives two events: `.Requested(want)` at `submit`,
  and its outcome at `try_claim`, `perform` or `wait_op`, which take the
  `Host`, so a write that was cancelled, failed or never entered is in
  `done` as requested and not as done. No sugar: a function that does
  effects declares `done: List(Event), host: Host(done)` and gives `host:
  Host(append(_, done))`, the hole `_` a found field, the spelling
  `Access(at, _)` has today (2.3); a function that states a property names
  it, `did: List(Event), host: Host(append(did, done)), ok: P(did)`; a
  tracked function with a body, `open_heap`, gives `host` bare, the index
  unchanged, since it is no code; every extern writes its event, and a
  runtime's own syscall, which is no event, writes `Host(done)` back. A
  loop that does effects writes two states, `ran: List(Event) = .Nil,
  host: Host(append(ran, done))`, and `ran` is found at every `self` as a
  state declared `0` with no start value is (2.14), as `fill` writes its
  access. What the checker adds is one step of the finder: `_` and `ran`
  are solved from `append(?, done) = index`, the index with `done`
  replaced by `.Nil`, and the kernel gets the proof, `Eq(append(did, done),
  index)` from `append_nil` and `append_assoc` of the prelude and a case
  split on each `match` the index holds, as the content equations of cells
  are written today; `append` unfolds on its first argument, so
  `append(.Cons(e, d), done)` and `.Cons(e, append(d, done))` are one term.
  The proof is linear in the body. After a `match` whose branches did
  different effects the index is the `match` of the scrutinee over what
  each branch left, the rule of 2.6 for an access with different contents,
  and where the scrutinee is no variable the index is an erased field of
  the branch's value, as 2.6 has it for a content, so a hole solved inside
  a branch leaves it in the value; the checker merges today any argument
  whose binder is of type `Content`,
  and the rule becomes: any argument the search does not choose the token
  by, so not a `Type`, a `Ref`, a `Part` or a `Name`. A thread starts at
  `.Nil`; a task runs on the trace of the thread that resumes it; the
  runtime keeps `mine`, the sum of the `did` each step returned, hands it
  to the step with the task's `Inv(mine, state)`, so a task carries a fact
  over its own trace and the parent gets `Inv(mine, last)` at `reap`;
  `join` gives `.Joined(mine)` over `append(ran, done)`, the events of the
  steps it ran included. The theorem the model states per extern is "event
  appended if and only if effect performed"; "every effect is in `done`"
  holds of a thread's own trace and what it joined.
- **The runtime is a key where a program holds something of it, and
  nowhere in a task's body.** `R: const Runtime`, found from the type of
  a handle, `Handle(R, inst)`, of an instance, `Instance(R, inst,
  thread)`, of a task, `Task(R, inst, at)`, or of a frame's cell,
  `Seat(D, F)`: library types with `R` as an argument, since nothing is
  found through a projection (2.3). Calls through it are direct, compiled
  per key. A runtime is never a run-time value: its fields have `Type`
  binders, so holding one is LUS2018, and `State` has no layout off a
  key. A choice at run time is a `match` over const instances, and the
  code under it is compiled once per instance; a vtable is rejected. A
  task's body names no runtime: a request goes to the driver of its
  frame, and the driver is fixed by the handle at `driver.spawn` (section 2b).
  `StepOf` is indexed by `Block` of the record before it, as `Allocator`'s
  fields are by `State`, so the record is positive (2.4, LUS5004) and the
  function type holds no key binder. The record has no `id`: two records
  are told apart by their fields, and an instance by the name its `open`
  made (section 7c).
- **A pool.** `State` is per worker; a `Handle` is one word, the worker;
  the queue between workers is lock-free over `.Atomic` invariants, and a
  task's state that holds a token that is not objective, an `Access` or a
  `Seen`, crosses under a stamp, `At(S, v)`, "and never as it is" (4.8,
  4.10), released by the worker that parks it and acquired by the one that
  resumes it, as `mutex.lus` does with its content. A ticket names its
  ring, since io_uring ties submit, reap and cancel to one thread [P]; a
  `cancel_op` from another worker is a message to that ring's worker. What
  a pure pool cannot prove: a Chase-Lev deque, whose take-steal race needs
  the store-load order of a sequential fence, which 4.10 models as acquire
  plus release only; a Michael-Scott queue or a mutex queue is provable.
  And one rule of 4.8 to relax: an invariant content is "at the lowest
  level, no field of it is a type", while a queue entry holds `S: 0 Type`
  beside its cell and step; admit a `0 Type` field with `NoThread(S)` and
  `Lt(depth(S), level)`, or the queue is an extern with the handoff as its
  lemma. The first is recommended.
- **The `threads` instance.** A task is a thread; `Block` is `Blocking`;
  `spawn` may fail as `threads.spawn` does, and takes the `Host` for
  `.Spawned`, which `threads.spawn` needs for no other reason: it gives a
  value used once, so it is an action by rule 6 of 1.3. `reap` of a thread
  that has ended waits for no one; `join` takes `Blocking`. Nothing a
  thread does today is refused to a task on it.
- **`close`.** Every `Task`, `Ticket`, `Completed` and `Handle` of an
  instance holds one unit of a ghost counter, `Alive(inst, n)`, as
  `mutex.lus` counts its `Tickets`; `close` takes the counter back whole,
  so no handle or ticket is alive anywhere, in a cell or another thread's
  state included. Class `1` alone says only that none was dropped.
- **An interrupt.** On bare metal an `interrupt` definition beside `main`
  takes its own `ThreadId`, `Host(.Nil)`, `Mask(thread, .Top)`, its share of
  the `Device`s, and no `Blocking`; the preempted context and the handler
  are two threads, so `.Local` stays sound. A piece of the target, not of
  tasks. A `Device` of a register that each core sees as its own is no
  hole: a `Device` says nothing of what the register holds (4.2).

## 2b. What a program writes

Section 2 is what the author of a driver sees, once per driver, in the
library. What a program writes is a function with one mark, a call that
builds a value, one word where a task stops, and library functions for
everything else. Nothing of the driver is in the body of a task: a task
never performs a request, it hands it up to whoever drives its frame,
and so it has no driver to name. What a program holds of a driver is a
handle, a value, passed as an allocator is passed. This section was
rewritten after the fifth round (7e) and corrected after the sixth
(7f); what stands is the result.

**The rules.**

- **`async function`** is a mark before `function`, as `tracked function`
  is (1.3). It says the body has points where it stops and is resumed.
  The compiler makes, beside the plain code, the state machine of the
  function, and the mark is what a reader sees in a signature. Its type
  is `async function (...) -> ...`, a function type of its own. A lambda
  is never async. An `await` in a `tracked function`, in a type, or in a
  lambda inside an async body is an error: an action in an erased
  position, or outside the innermost async function. `await self(...)`,
  and a cycle of async functions through a `Future` parameter, are
  refused with the cycle named (R2): recursion is a `loop`, or a child
  with a cell of its own.
- **`Async` is a sort, as `Type` is.** A binder `F: Async` ranges over
  every async function, whatever its binders, as `T: Type` ranges over
  every type whatever its structure; it is a key by nature, closed at
  every copy, since the machine is compiled per copy. An `F` is a name
  with its keys applied where it has any, `serve(D = driver.evented)`:
  a key is no value and is in no state (2.15). The language knows five
  things of an `F`, built in and definable by nobody: `State(F)`, the
  tuple type of the binders of `F` that are neither keys nor what the
  driver gives; `Needs(F)`, the tuple type of what `F` asks of its
  driver beyond `thread`, the `Mask` and the `Host`, `may: Blocking` and
  `home`, `here`, empty for most functions; `Output(F)`, a function
  from a state to the tuple type of the result of `F` at that state,
  minus what goes back to the driver; `Future(F, first)`, below; and
  `step_of(F)`, the machine, a plain function with the type `StepOf` of
  2c. These five are the whole of what Rust puts in the trait `Future`
  [P]: there is no sixth thing anyone needs to make awaitable, since
  the leaves are requests and the combinators are async functions.
- **A call builds a future.** `f(args)`, with `f` async, runs nothing: it
  evaluates `args`, finds the tokens as any call finds them, and builds
  the value `.Future(state = (args), pending = .Pending)` of type
  `Future(f, (args))`, a record of the library with one built-in
  former:

  ```
  Future = type (F: Async, first: 0 State(F)) { Future(state: State(F), pending: Pending(F)) };
  ```

  The index `first` is the state the future holds, implicit at every
  use and found from the value, as `Opened(waits)` carries its mode: it
  is what lets `Output(F)(first)` name the result's type, tokens and
  all, wherever the future is awaited. `Pending(F)` is a token with no
  bytes, built by the call and by nothing else, that only `await`,
  `driver.spawn` and `driver.seat` consume, so a future left on the
  floor is the usage error of 1.1 (LUS4001) with the message "nothing
  ran: `await` it, spawn it, or seat it". A future on an error path is
  taken apart as any record is, `.Future(state = s, pending = p) = fut;
  .Pending = p;`, and the tokens are in `s`, where they are consumed as
  any tokens are: taking the `Pending` apart ends the future, never the
  tokens. The state is `NoThread` (section 2): a future holds no `Mask`,
  no `Blocking` and nothing that is not objective, which the call
  decides, and a binder whose type mentions `done`, `thread` or `home`
  is not in the state at all but given at the stop, below. What you
  read is what runs: a call evaluates and packs.
- **`await` is where a task stops.** It is control, as `loop` and `self`
  are, not a function: `await e` makes the frame of `e` a field of the
  caller's frame and a stop of the caller's machine, which no function
  can do to its caller. It has two rules and stands only in the body of
  an async function. `await fut`, with `fut: Future(F, first)`, gives
  `F` what the driver gives, found at the `await` as a call finds them,
  `thread`, the `Mask`, `done`, `host`, and what `Needs(F)` asks, so a
  caller that holds no `Blocking` cannot await a function that needs
  one; runs `F`'s machine inside this one until it ends; and gives
  `Output(F)(first)` by value, with the driver's part back in the
  caller's scope. Two awaits in two branches of a `match`, or in two
  turns of a loop, share the room of the larger frame, as two branches
  share the stack. `await want`, with `want: Request`, is the primitive
  of a leaf: "hand this request to the driver of this frame and give
  `Reply(want)`", and the body's index grows by the event of the reply,
  `Host(.Cons(EventOf(want, reply), done))`, whatever the driver did on
  its own to serve it, since a driver's own events, a poll, a wake, go
  to the driver's trace and not into the task's. Outside an async
  function there is no `await`: `driver.block_on(fut)` is a plain
  function that runs the machine on the caller's thread, each request
  performed by the blocking call `inline.submit` names, and it takes
  `may: Blocking`. The blocking shows in the signature, where it is
  read.
- **What the driver gives, and takes back.** An async function has in
  scope from its first statement, with no name, the `Mask` of the thread
  that runs it, at `.Top`, and, named, `thread: ThreadId`; its `done:
  List(Event), host: Host(done)`, `.Nil` at a spawn and the caller's
  index at an `await`; every binder whose type mentions `done`, `thread`
  or `home`, supplied at the stop as the rest is; and what it declares
  of its driver, `Needs(F)`: `may: Blocking` when it blocks, which a
  driver gives as `D.Block(thread)`, so a spawn on a `D` whose `Block`
  reduces to `Unit` is refused there, an error and not a stalled loop;
  `home: ThreadId, here: Eq(home, thread)` when it opens a `.Local`
  invariant, which a pool's `spawn` refuses (J4). None of these is in
  `State(F)`: `Blocking` is never stored, and the `Host` of the spawner
  stays with the spawner. At each exit they go back to the driver,
  `host`, `may` and the `Mask` found there as 2.5 finds the tracked
  fields of a result, and the rest of the result is `Output(F)(first)`,
  which goes into the cell or to the awaiting caller. An `await`
  re-enters the body as a `self` re-enters a loop: what the driver
  gives is found again after it, since on a pool the thread after a
  stop is another, and a local whose type names `thread` and lives
  across an `await` is refused unless `here` rewrites it (J4). So in a
  `loop` or a `match` that holds an `await`, `thread`, the `Mask` and
  `may` are found states and branch fields, the one implicit rule of
  this design (J3), and its trigger is a word that is read.
- **`Seat(F)` is the cell a task lives in**, the program's, from
  `memory.alloc(T = Seat(F))` or static memory: a `TaskCell(State(F),
  Output(F))` to every path and access, `cell.state`, `cell.result`,
  `cell.ended`, with room after the three fields for the locals that
  live across an `await`. Every frame lowered from an async body is a
  state machine, and every seat holds its locals, on every driver;
  `threads` runs a step on a thread of its pool, and `inline` on the
  thread that asked. `F` in `Seat` and in `step_of` is a name, never a
  call, so 2.8's "not allowed in types" (LUS5003) does not apply to it.
- **Everything else is a function of `driver.lus`**, over `D: const
  Driver`, found from the type of what the program holds and writes:
  `on: Handle(D, inst)`, the handle, a value with the instance's address
  and a tracked right, written at every call as `io` is in Zig [P];
  `rt: Instance(D, inst, thread)`; `task: Task(D, inst, at, first)`;
  each has `D` as an argument of a declared former (2.3).
  - `driver.spawn(fut, at = cell, on)` starts `F` in the background on
    the instance of `on` and gives `made: Result(Task(D, inst, at,
    first), (fut, free))`: the task, or the future and the cell's
    access back whole. The call decides `NoThread(State(F))` and that
    `Needs(F)` is what `D` gives. A task is linear, and no `leak` exists
    for it: it is joined or reaped, and a function that spawned one
    cannot return before it did.
  - `driver.join(task, at = cell, on)` waits for a task to end and
    gives `Output(F)(first)` by value with the cell's three accesses;
    `driver.reap` claims without waiting, or gives the task back.
    `join` is async, written over `.Notify` on the cell's bell and
    `claim`, so it waits for a task of any instance one holds a handle
    to, from any driver (K6).
  - `driver.group(on, F = f)` gives `Group(D, inst, F, 0)`, a linear
    chain of tasks of one `F` and their cells, as `Holds` of `chain.lus`
    is a chain of nodes; `driver.spawn_into(fut, at = cell, group, on)`
    adds one; `join_next` waits for any child and gives its cell back,
    the address, the state it started with, and its result;
    `cancel_all` asks each child's request to be answered `.Cancelled`;
    `close_group` consumes a group of `0`. Children of two functions
    are two groups, or one of a sum type (the table below). Since the
    group is linear and nothing leaks it, a function that made one
    cannot return before it is empty: a child never outlives the scope
    that started it, the rule of Trio's nursery, Kotlin's
    `coroutineScope` and Swift's `TaskGroup` [P], here a consequence of
    linearity and not a rule.
  - `driver.seat(fut, at = cell, seats)` puts a future in a `Seats(F,
    k)`, a chain of cells this task drives itself, and `finish_next`
    drives them all until one ends and gives its cell back: this is
    Rust's intra-task concurrency, `join!`, `select!`,
    `FuturesUnordered`, with no scheduler between parent and children,
    no parallelism, and a cancel of the parent cancelling all [P: "Let
    futures be futures"]; the cells are the program's, where
    `FuturesUnordered` allocates one per future. `driver.both(a, b)`,
    `driver.first(a, b)` and `driver.timeout(fut, after)` are the same
    over two cells that are locals of the combinator's frame, and
    `first` and `timeout` drive the loser to its end under cancel and
    give its result beside the winner's, since a stopped frame holds
    tokens that must come back. A child of a combinator is `Plain`: it
    asks nothing of its driver, `Needs(F)` empty, since the combinator
    knows no driver to ask. They hand up several requests at once
    through `.Any`, whose reply is the first to come and a `Later` the
    driver keeps as tickets, resumed by `.Resume` or ended by
    `.Cancel`, section 2's `wait_op` and `cancel_op` from the task's
    side.
  - `driver.block_on(fut)` runs a future to its end on the caller's
    thread, in a plain function, with `may: Blocking`, and gives
    `Output(F)(first)` by value.
  - `driver.cancel(task, on)` asks a task's current request to be
    answered `.Cancelled`: every reply is a `Result` whose error has
    `.Cancelled` among its cases, so a cancelled task unwinds with its
    tokens in hand (section 2, "cancel not drop"). `driver.pause()` is
    a stop whose reply comes at the next turn, Tokio's `yield_now`.
  - `driver.share(on)` and `driver.merge(on, more)` copy a handle and
    take the copy back, over the counter the instance keeps, so `close`
    sees them all.
- **The leaves of `driver.lus`** are async functions a program calls
  and awaits: `driver.read`, `driver.write`, `driver.accept`,
  `driver.connect`, `driver.sleep`, `driver.notify`, `driver.signal`,
  `driver.join_thread`, with the signatures of their twins in
  `system.lus` and `threads.lus`, each giving its event on the index,
  and none taking `may: Blocking`: a request is never on a `.Blocking`
  descriptor, since a `Blocking` handed up could not come back down
  through the step, and a read on a blocking descriptor is the plain
  call, `system.read_bytes`, with the task's own `may`. Each leaf is
  one `await` of one `Request`. A program writes `await .Read(...)`
  itself only where it writes a leaf of its own, a request of a driver
  of its own over `.Notify` on an event.
- **What a task holds of a driver it declares, as a value.** A task
  that spawns or joins holds a handle, `D: const Driver, inst: Name, on:
  Handle(D, inst)`, three binders, as a function over an allocator
  writes `id: Region, A: const Allocator(id)` (4.7), with one
  difference: the allocator has an `id` beside `A` because its
  `Alloc(at, id)` is an extern token that cannot name the record, and a
  driver's `Handle(D, inst)` and `Task(D, inst, at, first)` name the
  record itself, so no `id` is needed and none is declared. `D` and
  `inst` are implicit, found from the type of `on`, and `on` is named,
  written or punned. A handle names no thread, so it lives in the frame
  across a stop and crosses a pool: what it submits goes over the
  injection queue at its address (G21), and `D.Handle` is `Objective`.
  Two handles are two such triples; passing one on is passing a value.
  The `Host` is written as in any function: `done, host: Host(done)`
  in, `host: Host(append(_, done))` out, and a loop with a stop writes
  `ran, host` as a loop with an effect does.
- **`Blocking`, precisely.** The language has three ways a call may not
  come back, and the token is the third. *May not end* (2.8): pure
  divergence, an `unbounded` loop, decided by mention. *Exits*
  (`Exited`): `exit`, `abort`. *Waits on another agent* (`Blocking`):
  the call returns only when another party acts, and that party may be
  a task parked on this very thread, a deadlock, or may never act, a
  stall: the peer of a socket or a pipe, the holder of a `mutex`, a
  thread to be joined, a `wait_event`, a `connect`, a name lookup.
  What is none of the three is *latency*, a wait bounded by hardware or
  the clock that always ends: a read of a regular file, `fsync`, a page
  fault, `sleep`, `malloc` under libc's own lock, a lock-free retry that
  some thread always wins. Latency is a policy of the driver, as nginx
  sends disk to a pool [P], and never a type error. So `Open(file,
  waits)` separates `.Never`, a regular file, from `.Blocking` and
  `.NonBlocking`, a socket, a pipe, a tty, and `open_file` learns which
  from `fstat` and not from its flags, since a path may name a FIFO;
  `read_bytes` asks `May(waits)`; `sleep` asks nothing; `wait_readable`
  asks `Blocking` when its timeout is `-1` and nothing when it is
  bounded; `write` to a full pipe, `open` of a FIFO and `mutex.lock`
  ask it, the last because its wait on the futex is a wait on the
  holder, whatever the CAS before it does. A `Blocking` is never
  stored, in a state or a cell, by the rule that keeps a `Mask` out of
  them (LUS4025). It is a token and not an effect by mention because
  what matters is its absence: a step without `may: Blocking` in its
  signature is a step a loop may run, and absence is what the checker
  searches and a signature shows. What F4's guarantee is, exactly: a
  loop's step cannot wait on another agent; it may still take time.
- **Two reserved words**, `async` and `await`, and one sort, `Async`.

```
// hello: the index at the start, and the hole at the end
hello = function (host: Host(.Nil)) -> (host: Host(_)) { puts(text = "hello"); };

// a task: echo on one socket until it closes; nothing of the driver is in it
echo = async function (socket: Descriptor, open: Open(socket, .NonBlocking),
                       buffer: Ref(Array(u8, 1024)), cells: 0 Array(u8, 1024), access: Access(buffer, cells), full: Filled(cells),
                       done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), open: Open(socket, .NonBlocking),
        after: 0 Array(u8, 1024), access: Access(buffer, after), still: Filled(after)) {
    loop (cells: 0 Array(u8, 1024), access: Access(buffer, cells), full: Filled(cells),
          ran: List(Event) = .Nil, host: Host(append(ran, done))) unbounded {
        (result, fresh = fresh) = await driver.read(file = socket, buffer, size = 1024);   // the stop; open, access, full, host, the Mask: found
        .Ok(value = .Came(count)) = result else { .Error { } };                             // closed, failed or cancelled: a loop exit
        .Yes = count > 0 else { .No { } };
        await driver.write(file = socket, buffer, count);                                   // `Le(nat(count), 1024)` from `within` and `long`, decided
        self()
    }
};

// a task that serves one client at a time: it holds a handle, spawns `echo` on it, waits, frees what it used
serve = async function (D: const Driver, inst: Name, on: Handle(D, inst),
                        listener: Descriptor, open: Open(listener, .NonBlocking), heap: Heap,
                        done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), on, open: Open(listener, .NonBlocking), heap) {
    loop (on: Handle(D, inst), ran: List(Event) = .Nil, host: Host(append(ran, done))) unbounded {
        (result) = await driver.accept(file = listener);
        .Ok(value = .Opened(file = socket, open = client)) = result else { .Error { self() } };   // an Opened(.NonBlocking): the mode is on the type
        .Some(value = (at = buffer)) = memory.alloc_array(T = u8, count = 1024).made else {
            .None { system.close_descriptor(file = socket); self() }
        };
        memory.fill(at = buffer, count = 1024, value = 0);                              // `full: Filled(cells)` for echo
        .Some(value = (at = cell)) = memory.alloc(T = Seat(echo)).made else {
            .None { memory.free_array(at = buffer); system.close_descriptor(file = socket); self() }
        };
        (on = held, made) = driver.spawn(fut = echo(socket, buffer), at = cell, on);     // the state is NoThread, `Needs(echo)` is empty: decided
        .Ok(value = child) = made else {
            .Error(reason = (fut = back)) {                                             // the future and the cell's access come back whole
                .Future(state = (open = client, access = mine), pending = p) = back; .Pending = p;
                memory.free(at = cell); memory.free_array(at = buffer); system.close_descriptor(file = socket); self(on = held)
            }
        };
        (on = again, value = ended) = await driver.join(task = child, at = cell, on = held);   // Output(echo)(first): open, after, access, still, by value
        (open = back) = ended;                                                          // the rest of `ended` is in scope with no name
        memory.free(at = cell);                                                         // the three accesses of the cell mend into one (2.10)
        memory.free_array(at = buffer);
        system.close_descriptor(file = socket);                                         // `back` is found
        self(on = again)
    }
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    open_heap();
    .Ok(value = .Opened(file = listener)) = system.listen_tcp(at = .Endpoint(address = system.loopback, port = 8080), backlog = 128).result else {
        .Error { .Error(reason = exit(status = 1)) }
    };
    .Some(value = (rt, on)) = driver.open(D = driver.evented).made else { .None { .Error(reason = exit(status = 1)) } };   // inst: in scope, no name
    (on = mine, more = half) = driver.share(on);                                        // `serve` keeps a handle; `main` keeps one to close with
    .Some(value = (at = cell)) = memory.alloc(T = Seat(serve(D = driver.evented))).made else { .None { .Error(reason = exit(status = 1)) } };
    (on = kept, made) = driver.spawn(fut = serve(listener, on = half), at = cell, on = mine);   // `open`, `heap`: found, into the frame
    .Ok(value = server) = made else { .Error { .Error(reason = exit(status = 1)) } };
    .Ok(value = (rt = idle)) = driver.run(rt, on = kept) else { .Error(reason) { .Error(reason) } };   // turns the loop until no task is alive: never, for this server
    (on = last, left) = driver.reap(task = server, at = cell, on = kept);
    .Ok(value = (value = ended)) = left else { .Error { .Error(reason = exit(status = 1)) } };
    (on = back) = ended;                                                                // `heap` and `open` come out with no name
    (on = whole) = driver.merge(on = last, more = back);
    memory.free(at = cell);
    system.close_descriptor(file = listener);
    driver.close(rt = idle, on = whole);
    close_heap();
    .Ok(value = (host))
};

// the same `echo`, run to its end on the caller's thread: a plain function, `block_on`, and `may` in its signature
echo_here = function (thread: ThreadId, root: Mask(thread, .Top), socket: Descriptor, open: Open(socket, .NonBlocking),
                      buffer: Ref(Array(u8, 1024)), cells: 0 Array(u8, 1024), access: Access(buffer, cells), full: Filled(cells),
                      may: Blocking, done: List(Event), host: Host(done))
    -> Result((root, host: Host(append(_, done)), open: Open(socket, .NonBlocking), may,
               after: 0 Array(u8, 1024), access: Access(buffer, after), still: Filled(after)), Exited) {
    .Ok(value = (value = ended)) = driver.block_on(fut = echo(socket, buffer)) else { .Error(reason) { .Error(reason) } };   // each read waits with `wait_readable`, then `read_bytes`
    (open = back) = ended;
    .Ok(value = (open = back))                                                          // after, access, still: found
};
```

Every binding names its erased and tracked fields or leaves them unnamed
in scope (2.6); every call names its counted binders or puns a variable
of that name (2.3); no call goes through a field of a value, since the
language has no methods (rationale 2.3); a token that changes in a loop
is a state (2.14), and `on`, a value that goes into every call and
comes back, is one. The body of `echo` is the body it would have with
`system.read_bytes`, with `await driver.read` in its place. What costs
more, and whom: the author of a driver, who fills the record; whoever
states a property of a trace, who writes a predicate over `done`; a
plain function with effects, which declares `done` and gives
`append(_, done)`, the price a cell's access pays today and no sugar
hides. A task pays the mark and `await` at each stop; a task that
spawns pays the handle, three binders, as a function over an allocator
pays `id` and `A`, and the handle in and out of each call, as Zig's
`io` is; a program that keeps a handle while a task holds one pays a
`share`.

**Choosing the driver.** Nobody chooses one inside a task. A request
goes up to the driver of the frame, and the driver is fixed where the
frame is started: `driver.open(D = driver.evented)` names the kind,
once, and gives an instance and a handle; `driver.spawn(fut = ..., at =
cell, on)` starts the task on the instance of `on`, and `D` is the
handle's. Inside `serve`, `driver.spawn(fut = echo(...), at = cell,
on)` spawns on the instance of the handle `serve` holds, which is the
one it was given, and a task given two handles spawns on either. A
library async function is written over nothing and spawned on any kind
whose `Block` and `Home` give what `Needs(F)` asks; a program with two
kinds has two instances and two handles. So there are three ways a
future runs, and each is read where it is written: after `await`,
inside this task; after `driver.spawn`, in the background on the
instance of the handle; after `driver.block_on`, on this thread, with
`Blocking` in the signature.

**Several drivers in one function.** Handles are values, so a function
holds as many as it declares and passes any of them on:

```
// a helper that takes a handle, uses it, and gives it back
one_event = async function (Q: const Driver, other: Name, on: Handle(Q, other), heap: Heap, done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), on, heap) {
    (on = held, made) = driver.event(on);
    .Some(value = (ev)) = made else { .None { (on = held) } };
    (on = back) = driver.close_event(ev, on = held);                                   // the two tokens and the Alloc are found
    (on = back)
};

// a task given both: `notice` on the first, woken by this task, and the second handed to the helper
both_drivers = async function (D: const Driver, inst: Name, on: Handle(D, inst),
                               Q: const Driver, other: Name, also: Handle(Q, other),
                               ev: Ref(Bell), listen: Listen(ev), ring: Ring(ev), heap: Heap,
                               done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), on, also, listen: Listen(ev), ring: Ring(ev), heap) {
    .Some(value = (at = cell)) = memory.alloc(T = Seat(notice)).made else { .None { (on, also) } };
    (on = held, made) = driver.spawn(fut = notice(ev), at = cell, on);                  // `listen` goes into the frame
    .Ok(value = watcher) = made else {
        .Error(reason = (fut = back)) { .Future(state = (listen = ear), pending = p) = back; .Pending = p; memory.free(at = cell); (on = held, also) }
    };
    wake_event(ev);                                                                     // `ring` is found
    (on = again, value = ended) = await driver.join(task = watcher, at = cell, on = held);   // a stop of this task, on whatever drives it
    (listen = back) = ended;
    memory.free(at = cell);
    (on = given) = await one_event(on = also);                                          // the second handle, passed on and given back
    (on = again, also = given)
};
```

With a handle a value, nothing is found from the air: the one to spawn
on is written, and `D` is read off its type by the rule every call
uses (2.3), as `A` is read off a `Vec`.

```
// one page: a number in, the bytes out; it asks nothing of its driver, so it is a child of any group and any combinator
fetch = async function (number: usize, done: List(Event), host: Host(done)) -> (host: Host(append(_, done)), bytes: usize) {
    (result) = await driver.sleep(duration = .Duration(seconds = 0, nanoseconds = 1000));
    (bytes = number)
};

// n pages at once, one task each, all of them ended before this function returns: Swift's withTaskGroup, Trio's nursery
fetch_all = async function (D: const Driver, inst: Name, on: Handle(D, inst),
                            n: Nat, cells: Ref(Array(Seat(fetch), n)), free: Access(cells, [.Uninit; n]),
                            count: usize, whole: Eq(nat(count), n), done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), on, free: Access(cells, [.Uninit; n]), total: usize) {
    (on = held, group = empty) = driver.group(on, F = fetch);
    started: (on: Handle(D, inst), k: Nat, group: Group(D, inst, fetch, k), free: Access(cells, _)) =
        loop (i: usize = 0, on: Handle(D, inst), k: Nat = 0, group: Group(D, inst, fetch, k), free: Access(cells, _)) {
            .Yes = i < count else { .No { (on, k = k, group, free) } };
            (on = next, made) = driver.spawn_into(fut = fetch(number = i), at = cells[i].ref, group, on);   // the cell's access is cut out of `free`
            .Ok(value = (group = more)) = made else {
                .Error(reason = (fut = back, group = same)) { .Future(pending = p) = back; .Pending = p; self(i = i + 1, on = next, group = same) }
            };
            self(i = i + 1, on = next, k = .Succ(k), group = more)
        };
    (on = once, group = all, k = k, free = cut) = started;
    ended: (on: Handle(D, inst), group: Group(D, inst, fetch, 0), free: Access(cells, [.Uninit; n]), total: usize) =
        loop (on: Handle(D, inst), k: Nat, group: Group(D, inst, fetch, k), free: Access(cells, _), total: usize = 0) {
            .Succ(j) = k else { .Nil { (on, group, free, total) } };                      // the group is empty: every cell is whole and `.Uninit` again
            (on = next, group = fewer, value = got) = await driver.join_next(group, on);   // any child that ended: its result by value, its cell back into `free`
            (bytes) = got;
            self(on = next, k = j, group = fewer, total = total + bytes)
        };
    (on = last, group = none, free = whole, total = sum) = ended;
    driver.close_group(group = none);
    (on = last, free = whole, total = sum)
};
```

The first loop is Swift's `addTask` in a loop and Trio's `start_soon`;
the second is `next()` until the group is empty, which is what
`waitForAll` does for you there. No handle to a child escapes, since
the group is a token the function must empty, and a child's spawn that
fails gives the future back and the group as it was. Each `join_next`
gives the child's result by value and mends the child's cell back into
`free`, so at the end `free` is whole and `.Uninit` again, as it came.
The intra-task form is the same text with `driver.seats(F = fetch)`,
`driver.seat(fut, at = cells[i].ref, seats)` and `await
driver.finish_next(seats)`, and no handle anywhere: this task drives
the children itself, in its own frame, Rust's `FuturesUnordered` with
the cells the program's instead of one allocation per future.

**What the scoped-task trilemma says, and why not here.** Rust cannot
have, in one sound API, children that run concurrently, children that
run in parallel, and children that borrow the parent's data without
synchronisation: at most two of the three, because any object in Rust
can be leaked without its destructor, so a scope that joins its
children in a destructor is a scope that may never join them, and a
child may then use a borrow the parent has already dropped [P:
without.boats, "The scoped task trilemma"]. Here the parent's data goes
to the child as an access token in the cell and comes back at `join`;
while the `Task` is out, the parent holds no access and cannot free the
data or the cell, and the `Task` cannot be dropped or leaked, since no
function of the library takes one for nothing and 4.2 leaks `Alloc`
only. So the child borrows, runs in parallel on a pool, and runs
concurrently, and the three hold at once; the price is that the parent
writes the `join`, which Rust's scope hid in a destructor and lost.

**What Rust's future gives, and where each thing is here.** Rust's
`async fn` returns a value that has not run, and that is where its
power is: a value is stored, combined, raced, timed out and dropped.
Each use, and its place here:

| Rust | Here |
|---|---|
| `f()` makes a future, nothing runs; dropping it is a warning | `f(args)` makes a `Future(f, first)`, nothing runs; dropping it is an error |
| `fut.await` | `await fut` |
| `tokio::spawn(fut)`, `JoinHandle` | `driver.spawn(fut, at = cell, on)`, `Task(D, inst, at, first)`, `driver.join` |
| `join!`, `select!`, `timeout` | `driver.both`, `driver.first`, `driver.timeout`: library over `step_of` and `.Any` |
| `FuturesUnordered` | `driver.seat` into a `Seats`, `driver.finish_next` |
| `JoinSet` | `Group` and `join_next`; but a `JoinSet` holds `'static` tasks and aborts them on drop, where a group is linear and so a nursery, which `JoinSet` is not [P] |
| `impl Future`, `dyn Future` | `Future(F, first)` with `F: Async`; no `dyn`, as nowhere in the language (LUS2018) |
| drop the future to cancel | `driver.cancel`: the request is answered `.Cancelled` and the task unwinds itself, with no cancellation-safety trap [P] |
| `block_on` | `driver.block_on`, with `Blocking` in the signature |
| `yield_now` | `driver.pause` |
| `Stream`, `gen`, `yield` | the consumer drives `step_of(F)` itself, with `.Pause` and a cell for the value; a request type per mark if that ever reads badly |
| `async` block or closure | a top-level async function with the captures as parameters |
| `Pin`, `Unpin` | nothing: a cell has an address, `Seat(F)`, and never moves |
| `Send`, `Sync` | `Objective`, `NoThread` |
| `Waker`, `Context` | the driver's side: tickets and the bell |
| `Vec<Pin<Box<dyn Future>>>` | a sum type of seats, or a `match` over const names |

What is not here is the last line, and that is the language's own rule,
not this design's: one set of futures of different functions needs a
sum type written out. Every other program Rust writes is written here,
and two are written better: cancel, which is a request and not a drop,
and the driver, which is read off a handle and not from a thread-local.

**Why `Handle(D, inst)` and not `Driver(id)`, and whether the allocator
is wrong.** The allocator carries `id: Region` beside `A: Allocator(id)`
because its token, `Alloc(at, id)`, is an extern: memory is outside the
language, and "this address was given by this allocator and goes back
to it" is a fact assumed, not proved. An extern token is indexed by what
exists before it, a plain `0 type` like `Region`; it cannot name
`Allocator`, since the record's fields name `Alloc`, and a thing cannot
be defined in terms of what is defined in terms of it (2.4). So the
identity is a convention, and two records declared `Allocator(heap)`
would free each other's cells. The allocator is right for what it is, a
record of the extern allocators, `malloc` today, and every instance in
`std/` is `malloc` (chain.lus, dlist.lus, vec.lus). It is narrower than
its own comment, which says "an allocator of a program declares its own
identity": a program cannot, since `Region` has the library's two
constructors and only an extern makes an `Alloc`. The decision taken
(7e): the allocator moves to the driver's shape in a round of its own,
a field `Owned: function (T, at, part) -> tracked Type` on the record,
`malloc` filling it with `Alloc(at, heap, part)`, an arena with a
`tracked type` of its own, and `Vec(T, items, A)` without `id`; with
`split_alloc`, `leak` and `Part` as the edge cases that make it a
round. A driver's tokens are inside the language, declared beside the
record and not inside it, so they name the record itself: `Handle(D,
inst)` is the allocator's shape with the convention removed. The
handle is not the identity: it is the value a program holds to reach an
instance, the instance's address and a right to use it, which Zig
passes as `io`, Asio calls an executor, and Tokio hides in a
thread-local [P]; here it is passed.

**Mixing drivers.** It cannot happen by accident, and the ways across
are the intended ones. A handle names its kind and its instance,
`Handle(D, inst)`, and so does a task, `Task(D, inst, at, first)`:
`driver.reap` with the handle of one instance refuses a task of another
by unification. Two `open`s of one kind are two instances with two
names (H2). A thread that holds no handle cannot submit to a loop; a
task on `evented` has no `Blocking`, so it cannot call a blocking
library, `threads.join`, or `block_on`. What does cross, on purpose:
data and descriptors, since an `Open(file, waits)` is bound to no
driver, so a task of one instance sends a socket to a task of another
through a cell and an event, and the other submits its own request; a
wake, since `wake_event` takes the event's `Ring` and no handle, which
is how a channel, a thread's end and a sibling's cancel reach a loop
from anywhere; a task's end, since `driver.join` waits on the bell in
the task's cell, which the driver that ends the task rings (K6), so a
task of `threads` joins a task of `evented` and the other way round;
and a thread's end, through `driver.join_thread`. What does not cross
is an operation in flight, which io_uring ties to its ring anyway [P],
and so a `Later` names its instance and is resumed there only. So
mixing is impossible where it would be unsound and a library shape
where it is wanted.

**Proving something about an async function.** The proof is of the text
as written, never of the state machine: the checker checks the body as
any body, with `await` typed as a call, and the frame is derived from
the checked body, as a loop's states are; the lowering comes after and
is not proved again. Three things are proved. Data, as in any function:
pre and post conditions are the types of the parameters and the result;
the reply of `driver.read` brings its facts, `within: Le(length(fresh),
n)` and the access with the new content, which is what the next
`driver.write` asks, found; what lives across an `await` is a local of
the frame, typed as any local. The trace, when wanted: the function's
trace is `done`, its `host` is `Host(done)`, and every effect and every
`await` appends its event to that index as in a plain function, `.Read`
for `driver.read`, `.Wrote` for `driver.write`, so a predicate over it
is a `0` state of the loop, found at `self` from the real `host` by the
finder's step, and re-established with one lemma per event, the cost
the F\* web server pays [P]:

```
// every Read on `socket` that came with `count` above zero is followed by a Write of `count` bytes on it
Echoed = function (socket: Descriptor, did: List(Event)) -> 0 Type { ... };
echoed_read_empty = function (socket: Descriptor, did: List(Event), ok: Echoed(socket, did))
    -> Echoed(socket, .Cons(.Read(socket.number, .Nil), did)) { ... };
echoed_step = function (socket: Descriptor, did: List(Event), bytes: List(u8), ok: Echoed(socket, did))
    -> Echoed(socket, .Cons(.Wrote(socket.number, bytes), .Cons(.Read(socket.number, bytes), did))) { ... };

echo = async function (socket: Descriptor, open: Open(socket, .NonBlocking),
                       buffer: Ref(Array(u8, 1024)), cells: 0 Array(u8, 1024), access: Access(buffer, cells), full: Filled(cells),
                       done: List(Event), host: Host(done), ok: Echoed(socket, done))                 // `ok` names `done`: given at the stop, not in the state
    -> (did: List(Event), host: Host(append(did, done)), ok: Echoed(socket, append(did, done)),
        open: Open(socket, .NonBlocking), after: 0 Array(u8, 1024), access: Access(buffer, after), still: Filled(after)) {
    loop (cells: 0 Array(u8, 1024), access: Access(buffer, cells), full: Filled(cells),
          ran: List(Event) = .Nil, host: Host(append(ran, done)), ok: Echoed(socket, append(ran, done))) unbounded {
        (result, fresh = fresh) = await driver.read(file = socket, buffer, size = 1024);   // the index grows by .Read(socket.number, fresh)
        .Ok(value = .Came(count)) = result else { .Error { } };
        .Yes = count > 0 else { .No { (ok = echoed_read_empty(socket, _, ok)) } };   // the trace grew by a Read of nothing
        await driver.write(file = socket, buffer, count);                              // and by .Wrote(socket.number, fresh)
        self(ok = echoed_step(socket, _, fresh, ok))                                   // `ran` is found from `host`
    }
};
```

The two lemmas are typed definitions whose binders are positional at the
call, since each occurs only under `Echoed`, a defined function (2.3),
and `_` asks the checker for the index. In a server that never returns
the loop's `ok` is the theorem, checked at every turn, true of every
prefix of the trace; a parent gets the task's `did` and the fact its
result states when it joins it. The same `echo` proves the same thing
under `block_on`, in the background on `threads`, or on `evented`: the
proof names no driver because the body names none, and the driver's
own events, a poll, a wake, go to the driver's trace and not into the
task's. Order between tasks, only where a channel or a lock gives it:
the list in the invariant's content, library. What is not proved is
that an `await` returns: liveness, the premise of the extern.

**The words, and what was rejected.** `async` and `await` are the words
of Rust, Swift, JavaScript, Python, C# and Dart, so the target writer
knows both, and `Future` is Rust's and Zig's word for the value;
`Driver` is Tokio's word for the part that waits on the operating
system and wakes tasks [P], and here the record does that and runs the
steps, which no other word covers: `runtime` says a language runtime,
which this language has none of; `scheduler` and `executor` say the
upper half, `reactor` the lower; `loop` is the honest word of libuv and
asyncio and is this language's keyword; `Io` names the capability, not
who drives it. The shape is Kotlin's and Swift's for the group, and
Rust's for the future, with the drop made an error. Rejected: the
driver as a key of every async function, since a task performs nothing
and so has nothing to be compiled for, and a function with two such
keys meant nothing (7c); the driver as an implicit key, since a key
takes a closed value and an instance is made at run time; `id: Name` on
the record and `extern inline_id`, since `D` is read off `Handle(D,
inst)`, and an `extern` is the trust boundary, a fact assumed with
nothing behind it, spent on nothing; a call that runs the function, the
fourth draft (7c, 7d), since a future that is a value makes `spawn`,
`seat` and every combinator a plain function, where the call that runs
needed a postfix form of its own for each; `.spawn(` and `.seat(`
after a call, for the same reason; a trait `Future`, since there is no
sixth awaitable thing and a sort with five built-in projections says it
all; the uncurried view of an async function's type, since the sort
`Async` says "any binders" without a rule about tuples; `Seat(D, F)`
with the driver in the cell's type, since every frame is a state
machine and the driver adds nothing to its layout, and a handle that is
a tracked right with no bytes, since a task must reach its instance
(H16); a per-thread handle given by the driver, since the body would
have to name the kind to type it; `may: Blocking` inside a request,
since a token handed up cannot come back down through the step;
`Result(F)` as the name of the output, since the prelude's `Result(T,
E)` is on every signature; the `.await` postfix, since `await` is
control and stands first as `loop` does; `yield`, which Rust has only
unstable and which elsewhere gives a value out and takes no reply in;
`task function`, `wait`, `suspend function`; no mark at all, with the
colour by mention of `await`, as C++20 and 2.8 decide by mention, since
the mark is what a reader sees in a signature; `sleep` asking
`Blocking`, since the clock always acts; and the `Handle` and `Host` of
a task in scope with no name (J1, J2).

## 2c. A driver written out, and two at once

Real syntax, no `...`, except that the changed signatures of the
library, and the library functions whose bodies are loops over
`step_of(F)` of the shape `inline.spawn` shows, are forward declarations
(2.2). First what the design adds to the library, then the record and
the functions a program calls, then a driver of a program, then a
program over two drivers. The record is the part of section 2 these
programs use; `adopt`, `Home`, `Fair`, `Inv`, the ring of a `Ticket`
and the ghost counter of `close` are left out here and are in section
2.

```
// effects.lus, added. A Bell is here and not in driver.lus, since an Event names one
pub Bell = type { pub Bell(count: u64, waiter: u64) };          // `count`: waited on and woken; `waiter`: where a loop that cannot wait on a word leaves its wake handle
pub Event = 0 type {
    pub Read(descriptor: i32, bytes: List(u8)),
    pub Wrote(descriptor: i32, bytes: List(u8)),
    pub Accepted(descriptor: i32),
    pub Slept(seconds: i64, nanoseconds: i64),
    pub Polled(descriptor: i32),
    pub Waited(ev: Ref(Bell)),
    pub Woke(ev: Ref(Bell)),
    pub Paused,
    pub Cancelled,
    pub Spawned,
    pub Joined(did: List(Self)),
};
pub extern Host: function (done: List(Event)) -> tracked Type;
pub extern Blocking: tracked Type;                            // in scope in main with no name, as its Mask is (4.2)

// system.lus, changed. Every call takes `done, host` and gives its event; the ones not shown change as `read_bytes` does.
// The mode is on the token and on Opened and Accepted; `open_file` learns it from fstat, since a path may name a FIFO;
// `new_socket` sets O_NONBLOCK and `accept_connection` is accept4 with SOCK_NONBLOCK, so what they give is `.NonBlocking`
pub Waits = 0 type { pub Never, pub Blocking, pub NonBlocking };
pub Open = tracked type (file: Descriptor, waits: Waits) { Open };
pub Opened = type (waits: Waits) { pub Opened(file: Descriptor, open: Open(file, waits)) };
pub Accepted = type (waits: Waits) { pub Accepted(file: Descriptor, open: Open(file, waits), peer: Endpoint) };
pub May = function (waits: Waits) -> tracked Type { match waits { .Blocking { Blocking } .Never { Unit } .NonBlocking { Unit } } };
pub Forever = function (milliseconds: i32) -> tracked Type { match milliseconds < 0 { .Yes { Blocking } .No { Unit } } };
pub Stopped = type { pub Failed(error: Error), pub Cancelled };    // what a call gives back instead of its value: an error, or a cancel
pub read_bytes: function (
    done: List(Event), host: Host(done), file: Descriptor, waits: Waits, open: Open(file, waits), may: May(waits),
    n: Nat, buffer: Ref(Array(u8, n)), before: 0 Array(u8, n), access: Access(buffer, before),
    size: usize, whole: Eq(nat(size), n), full: Filled(before),
) -> (
    fresh: List(u8), result: Result(Came(fresh), Stopped), host: Host(.Cons(.Read(file.number, fresh), done)), open, may,
    within: Le(length(fresh), n), after: 0 Array(u8, n), access: Access(buffer, after), still: Filled(after),
    prefix: Eq(take(length(fresh), after), contents(fresh)),
);
pub write_bytes: function (
    done: List(Event), host: Host(done), file: Descriptor, waits: Waits, open: Open(file, waits), may: May(waits),
    n: Nat, buffer: Ref(Array(u8, n)), cells: 0 Array(u8, n), access: Access(buffer, cells),
    count: usize, within: Le(nat(count), n), full: Filled(cells),
) -> (result: Result(Wrote(count), Stopped), host: Host(.Cons(.Wrote(file.number, take(nat(count), cells)), done)), open, may, access: Access(buffer, cells));
pub accept_connection: function (done: List(Event), host: Host(done), listener: Descriptor, open: Open(listener, .NonBlocking))
    -> (host: Host(append(_, done)), open, result: Result(Accepted(.NonBlocking), Stopped));
pub listen_tcp: function (done: List(Event), host: Host(done), at: Endpoint, backlog: i32)
    -> (host: Host(append(_, done)), result: Result(Opened(.NonBlocking), Stopped));
pub sleep: function (done: List(Event), host: Host(done), duration: Duration)
    -> (host: Host(.Cons(.Slept(duration.seconds, duration.nanoseconds), done)), result: Result(Unit, Woken));   // latency, not Blocking (2b)
pub wait_readable: function (done: List(Event), host: Host(done), file: Descriptor, waits: Waits, open: Open(file, waits),
                             milliseconds: i32, may: Forever(milliseconds))
    -> (host: Host(.Cons(.Polled(file.number), done)), open, may, result: Result(Readiness, Stopped));
pub wait_writable: function (done: List(Event), host: Host(done), file: Descriptor, waits: Waits, open: Open(file, waits),
                             milliseconds: i32, may: Forever(milliseconds))
    -> (host: Host(.Cons(.Polled(file.number), done)), open, may, result: Result(Readiness, Stopped));

// memory.lus, added: the loop of 2.14 as a function, over whatever the cells hold
pub fill: function (n: Nat, at: Ref(Array(u8, n)), before: 0 Content(Array(u8, n)), access: Access(at, before), count: usize, whole: Eq(nat(count), n), value: u8)
    -> (after: 0 Array(u8, n), access: Access(at, after), full: Filled(after));

// invariant.lus, added: a judgment, as Objective is
pub extern NoThread: function (S: Type) -> 0 Type;
```

```
// driver.lus, the part used below
(Ref, Access, Heap, Alloc, Content) = std.memory;
(Host, Blocking, Exited, Event, Bell) = std.effects;
(ThreadId, Mask, NoThread) = std.invariant;
(Name) = std.ghost;
(Descriptor, Waits, Open, May, Opened, Accepted, Came, Wrote, Stopped, Woken, Readiness, Duration) = std.system;

// the two tokens of a bell: the driver that made it keeps the cell behind them; a word inside a task's cell is a bell too
pub Listen = tracked type (ev: Ref(Bell)) { Listen };
pub Ring = tracked type (ev: Ref(Bell)) { Ring(state: 0 Bell, access: Access(ev, state)) };
pub Fired = 0 type (ev: Ref(Bell)) { pub Fired };                                         // the bell rang: a fact, dropped at will

// made and ended here, since their constructors are this module's (4.6, LUS4022)
pub make_event = function (ev: Ref(Bell), access: Access(ev, .Bell(count = 0, waiter = 0))) -> (listen: Listen(ev), ring: Ring(ev)) {
    (listen = .Listen, ring = .Ring)
};
pub end_event = function (ev: Ref(Bell), listen: Listen(ev), ring: Ring(ev)) -> (state: 0 Bell, access: Access(ev, state)) {
    .Listen = listen;
    .Ring(access = word) = ring;
    (access = word)
};

// the futex of each target, declared by symbol as system.lus declares `__error`; each with its lemma in the model
pub extern wait_event: function (ev: Ref(Bell), listen: Listen(ev), may: Blocking, done: List(Event), host: Host(done))
    -> (listen, may, host: Host(.Cons(.Waited(ev), done)), result: Result(Fired(ev), Stopped)) = "lus_wait_event";
pub extern wake_event: function (ev: Ref(Bell), ring: Ring(ev), done: List(Event), host: Host(done))
    -> (ring, host: Host(.Cons(.Woke(ev), done))) = "lus_wake_event";

// a request never holds a Blocking: a read on a blocking descriptor is the plain call (2b)
pub Free = function (waits: Waits) -> 0 Type { match waits { .Blocking { Empty } .Never { Unit } .NonBlocking { Unit } } };

// several requests at once: a chain of them, indexed by the erased list, as Holds of chain.lus is indexed by its items (4.6)
pub Wants = tracked type (wants: List(Request)) {
    None(none: Eq(wants, .Nil)),
    Some(head: Request, tail: 0 List(Request), rest: Wants(tail), same: Eq(wants, .Cons(head, tail))),
};

// what a driver keeps of an `.Any` while the task runs on: tickets of the task, behind one token. Never stored and never in a
// result, as a Mask is (LUS4025), so it is resumed on the instance that made it and nowhere else
pub Later = tracked type (wants: List(Request)) { Later(kept: Wants(wants)) };
pub later = function (wants: List(Request), kept: Wants(wants)) -> (rest: Later(wants)) { (rest = .Later) };
pub kept = function (wants: List(Request), rest: Later(wants)) -> (kept: Wants(wants)) { .Later(kept = held) = rest; (kept = held) };

pub Request = type {
    pub Read(file: Descriptor, waits: Waits, open: Open(file, waits), free: Free(waits), n: Nat, buffer: Ref(Array(u8, n)),
             before: 0 Array(u8, n), access: Access(buffer, before), size: usize, whole: Eq(nat(size), n), full: Filled(before)),
    pub Write(file: Descriptor, waits: Waits, open: Open(file, waits), free: Free(waits), n: Nat, buffer: Ref(Array(u8, n)),
              cells: 0 Array(u8, n), access: Access(buffer, cells), count: usize, within: Le(nat(count), n), full: Filled(cells)),
    pub Accept(file: Descriptor, open: Open(file, .NonBlocking)),
    pub Sleep(duration: Duration),
    pub Notify(ev: Ref(Bell), listen: Listen(ev)),
    pub Any(wants: 0 List(Self), tokens: Wants(wants)),                                    // the reply of the first to come; the rest kept
    pub Resume(wants: 0 List(Self), rest: Later(wants)),                                   // the rest, asked again
    pub Cancel(wants: 0 List(Self), rest: Later(wants)),                                   // the rest, each answered `.Cancelled` as it is reaped
    pub Pause,                                                                             // a turn given back
};

pub Reply = function (want: Request) -> Type {
    match want {
        .Read(file, buffer, size, waits = waits, n = n) {
            (fresh: List(u8), result: Result(Came(fresh), Stopped), open: Open(file, waits), within: Le(length(fresh), n),
             after: 0 Array(u8, n), access: Access(buffer, after), still: Filled(after), prefix: Eq(take(length(fresh), after), contents(fresh)))
        }
        .Write(file, buffer, count, waits = waits, n = n, cells = cells) {
            (result: Result(Wrote(count), Stopped), open: Open(file, waits), access: Access(buffer, cells))
        }
        .Accept(file) { (result: Result(Accepted(.NonBlocking), Stopped), open: Open(file, .NonBlocking)) }
        .Sleep(duration) { (result: Result(Unit, Stopped)) }
        .Notify(ev) { (listen: Listen(ev), result: Result(Fired(ev), Stopped)) }
        .Any(wants = wants) { (which: usize, want: 0 Self, reply: Reply(want), rest: Later(_)) }    // `want` is the `which`-th of `wants`: a fact the driver gives
        .Resume(wants = wants) { (which: usize, want: 0 Self, reply: Reply(want), rest: Later(_)) }
        .Cancel(wants = wants) { (which: usize, want: 0 Self, reply: Reply(want), rest: Later(_)) }
        .Pause { (result: Unit) }
    }
};

// the event a reply appends to the task's index: the leaf's own, whatever the driver did on its own to serve it
pub EventOf = function (want: Request, reply: 0 Reply(want)) -> Event {
    match want {
        .Read(file) { .Read(file.number, reply.fresh) }
        .Write(file, count, cells = cells) { .Wrote(file.number, take(nat(count), cells)) }
        .Accept(file) { .Accepted(file.number) }
        .Sleep(duration) { .Slept(duration.seconds, duration.nanoseconds) }
        .Notify(ev) { .Waited(ev) }
        .Any { EventOf(reply.want, reply.reply) }
        .Resume { EventOf(reply.want, reply.reply) }
        .Cancel { .Cancelled }
        .Pause { .Paused }
    }
};

pub Step = type { pub Done, pub Wait(want: Request) };                                     // what a step hands up: its end, or a request, tokens inside
pub Wake = type { pub Start, pub Replied(want: 0 Request, reply: Reply(want)) };            // what the driver hands down: the reply, the request erased beside it

// the cell of a task: its state, a slot for its result, whose type depends on the state it started with, and its bell
pub TaskCell = type (S: Type, T: function (state: S) -> Type) { pub TaskCell(state: S, result: T(state), ended: Bell) };

// what a step leaves in the cell: the state, or the result
pub CellAfter = function (S: Type, T: function (state: S) -> Type, first: 0 S, at: Ref(TaskCell(T)), next: Step, after: S)
    -> tracked Type {
    match next {
        .Wait { (state: Access(at.state.ref, .Init(after)), slot: Access(at.result.ref, .Uninit)) }
        .Done { (state: Access(at.state.ref, .Uninit), value: 0 T(first), result: Access(at.result.ref, .Init(value))) }
    }
};

// what the lowering makes of an async function, and what a driver calls: `step_of(F)` is the built-in form. `Seat(F)` is
// the built-in former of the cell: a `TaskCell(State(F), Output(F))` to every path and access, with room after the three
// fields for the locals that live across an `await`
pub StepOf = function (
    Block: function (thread: ThreadId) -> tracked Type,
    S: Type, T: function (state: S) -> Type, first: 0 S,
) -> Type {
    function (at: Ref(TaskCell(T)), state: 0 S, cell: Access(at.state.ref, .Init(state)), slot: Access(at.result.ref, .Uninit),
              got: Wake, thread: ThreadId, done: List(Event), host: Host(done), root: Mask(thread, .Top), may: Block(thread))
        -> Result((did: List(Event), host: Host(append(did, done)), next: Step, after: 0 S,
                   cell: CellAfter(first, at, next, after), root, may), Exited)
};

pub Driver = * type {
    pub Driver(
        Loop: function (inst: Name, home: ThreadId) -> Type,                               // the loop's state, one per worker
        Shared: function (inst: Name) -> Type,                                             // what a handle points at: the injection queue
        Right: function (inst: Name) -> tracked Type,                                      // the right to use it
        Running: function (inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, at: Ref(TaskCell(T))) -> Type,
        Ticket: function (inst: Name, n: Nat, want: Request) -> Type,
        Block: function (thread: ThreadId) -> tracked Type,                               // what a step gets: Blocking, or Unit
        Launch: function (thread: ThreadId) -> tracked Type,                              // what a spawn needs: Blocking on `inline`, Unit elsewhere
        open: function (thread: ThreadId, root: Mask(thread, .Top), may: Blocking, heap: Heap, done: List(Event), host: Host(done))
            -> (root, may, heap, host: Host(append(_, done)),
                made: Option((inst: Name, rt: Loop(inst, thread), at: Ref(Shared(inst)), right: Right(inst)))),
        close: function (inst: Name, thread: ThreadId, rt: Loop(inst, thread), at: Ref(Shared(inst)), right: Right(inst), heap: Heap) -> (heap),
        share: function (inst: Name, at: Ref(Shared(inst)), right: Right(inst)) -> (right, more: Right(inst)),
        merge: function (inst: Name, at: Ref(Shared(inst)), right: Right(inst), more: Right(inst)) -> (right),
        turn: function (inst: Name, thread: ThreadId, rt: Loop(inst, thread), root: Mask(thread, .Top), may: Blocking,
                        done: List(Event), host: Host(done))
            -> Result((rt: Loop(inst, thread), root, may, host: Host(append(_, done)), left: usize), Exited),
        spawn: function (inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, thread: ThreadId,
                         at: Ref(Shared(inst)), right: Right(inst), root: Mask(thread, .Top), may: Launch(thread),
                         cell: Ref(TaskCell(T)), state: Access(cell.state.ref, .Init(first)), slot: Access(cell.result.ref, .Uninit),
                         word: Access(cell.ended.ref, .Bell(count = 0, waiter = 0)),
                         plain: NoThread(S), done: List(Event), host: Host(done), step: StepOf(Block, T, first))
            -> (right, root, may, host: Host(append(_, done)),
                made: Result((task: Running(inst, at = cell), listen: Listen(cell.ended.ref)),
                             (state: Access(cell.state.ref, .Init(first)), slot: Access(cell.result.ref, .Uninit),
                              word: Access(cell.ended.ref, .Bell(count = 0, waiter = 0))))),
        submit: function (inst: Name, thread: ThreadId, rt: Loop(inst, thread), root: Mask(thread, .Top), may: Block(thread),
                          want: Request, done: List(Event), host: Host(done))
            -> (rt: Loop(inst, thread), root, may, host: Host(append(_, done)), made: Result(Reply(want), Ticket(inst, _, want))),
        try_claim: function (inst: Name, n: Nat, want: Request, thread: ThreadId, rt: Loop(inst, thread), root: Mask(thread, .Top),
                             ticket: Ticket(inst, n, want), done: List(Event), host: Host(done))
            -> (rt: Loop(inst, thread), root, host: Host(append(_, done)), made: Result(Reply(want), Ticket(inst, n, want))),
        reap: function (inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, cell: Ref(TaskCell(T)), thread: ThreadId,
                        at: Ref(Shared(inst)), right: Right(inst), root: Mask(thread, .Top), task: Running(inst, at = cell),
                        done: List(Event), host: Host(done))
            -> (right, root, host: Host(append(_, done)),
                left: Result((value: 0 T(first), result: Access(cell.result.ref, .Init(value)), state: Access(cell.state.ref, .Uninit),
                              ring: Ring(cell.ended.ref)),
                             Running(inst, at = cell))),
        claim: function (inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, cell: Ref(TaskCell(T)), thread: ThreadId,
                         at: Ref(Shared(inst)), right: Right(inst), root: Mask(thread, .Top), task: Running(inst, at = cell),
                         fired: Fired(cell.ended.ref), done: List(Event), host: Host(done))
            -> (right, root, host: Host(append(_, done)), value: 0 T(first), result: Access(cell.result.ref, .Init(value)),
                state: Access(cell.state.ref, .Uninit), ring: Ring(cell.ended.ref)),
        event: function (inst: Name, thread: ThreadId, at: Ref(Shared(inst)), right: Right(inst), root: Mask(thread, .Top), heap: Heap)
            -> (right, root, heap, made: Option((ev: Ref(Bell), listen: Listen(ev), ring: Ring(ev), alloc: Alloc(ev)))),
        close_event: function (inst: Name, at: Ref(Shared(inst)), right: Right(inst), ev: Ref(Bell), listen: Listen(ev), ring: Ring(ev),
                               alloc: Alloc(ev), heap: Heap)
            -> (right, heap),
    ),
};

// the sort `Async`, `State(F)`, `Needs(F)`, `Output(F)`, `step_of(F)`, `Pending(F)` and `Seat(F)` are built in (2b); the future is a record over them
pub Future = type (F: Async, first: 0 State(F)) { pub Future(state: State(F), pending: Pending(F)) };

// what a program names: each former of the record behind a declared former with `D` as an argument, so `D` is found
// through it (2.3 finds nothing through a projection). A handle is a value: the instance's address and the right to use it
pub Instance = type (D: Driver, inst: Name, thread: ThreadId) { pub Instance(inner: D.Loop(inst, thread)) };
pub Handle = type (D: Driver, inst: Name) { pub Handle(at: Ref(D.Shared(inst)), right: D.Right(inst)) };
pub Task = type (D: Driver, inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, at: Ref(TaskCell(T))) {
    pub Task(inner: D.Running(inst, first, at), listen: Listen(at.ended.ref)),
};

// what a program calls, over `D: const Driver`, found from the type of what it holds
pub open = function (D: const Driver, thread: ThreadId, root: Mask(thread, .Top), may: Blocking, heap: Heap,
                     done: List(Event), host: Host(done))
    -> (root, may, heap, host: Host(append(_, done)), made: Option((inst: Name, rt: Instance(D, inst, thread), on: Handle(D, inst)))) {
    .Some(value = (rt = state, at = shared, right = r, inst = inst)) = D.open().made else { .None { (made = .None) } };
    (made = .Some(value = (rt = .Instance(inner = state), on = .Handle(at = shared, right = r), inst = inst)))
};

pub close = function (D: const Driver, inst: Name, thread: ThreadId, rt: Instance(D, inst, thread), on: Handle(D, inst), heap: Heap)
    -> (heap) {
    .Instance(inner = state) = rt;
    .Handle(at = shared, right = r) = on;
    D.close(rt = state, at = shared, right = r);
};

pub share = function (D: const Driver, inst: Name, on: Handle(D, inst)) -> (on, more: Handle(D, inst)) {
    .Handle(at = shared, right = r) = on;
    (right = back, more = second) = D.share(at = shared, right = r);
    (on = .Handle(at = shared, right = back), more = .Handle(at = shared, right = second))
};

pub merge = function (D: const Driver, inst: Name, on: Handle(D, inst), more: Handle(D, inst)) -> (on) {
    .Handle(at = shared, right = r) = on;
    .Handle(at = same, right = second) = more;
    (right = back) = D.merge(at = shared, right = r, more = second);
    (on = .Handle(at = shared, right = back))
};

pub run = function (D: const Driver, inst: Name, thread: ThreadId, rt: Instance(D, inst, thread),
                    root: Mask(thread, .Top), may: Blocking, done: List(Event), host: Host(done))
    -> Result((rt: Instance(D, inst, thread), root, may, host: Host(append(_, done))), Exited) {
    .Instance(inner = state) = rt;
    loop (state: D.Loop(inst, thread), ran: List(Event) = .Nil, host: Host(append(ran, done))) unbounded {
        .Ok(value = (rt = next, left)) = D.turn(rt = state) else { .Error(reason) { .Error(reason) } };
        .Yes = left > 0 else { .No { .Ok(value = (rt = .Instance(inner = next))) } };
        self(state = next)
    }
};

// claims a task that has ended, or gives it back; the bell's access comes out of the Ring, so the cell is whole again
pub reap = function (D: const Driver, inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, at: Ref(TaskCell(T)),
                     thread: ThreadId, on: Handle(D, inst), root: Mask(thread, .Top), task: Task(D, inst, first, at),
                     done: List(Event), host: Host(done))
    -> (on, root, host: Host(append(_, done)),
        left: Result((value: 0 T(first), result: Access(at.result.ref, .Init(value)), state: Access(at.state.ref, .Uninit),
                      word: Access(at.ended.ref, _)),
                     Task(D, inst, first, at))) {
    .Handle(at = shared, right = r) = on;
    .Task(inner = running, listen = ear) = task;
    (right = back, left = got) = D.reap(cell = at, at = shared, right = r, task = running);
    match got {
        .Ok(value = (value = v, ring = ring)) {
            (access = word) = end_event(ev = at.ended.ref, listen = ear, ring = ring);
            (on = .Handle(at = shared, right = back), left = .Ok(value = (value = v, word = word)))
        }
        .Error(reason = still) { (on = .Handle(at = shared, right = back), left = .Error(reason = .Task(inner = still, listen = ear))) }
    }
};

pub event = function (D: const Driver, inst: Name, thread: ThreadId, on: Handle(D, inst), root: Mask(thread, .Top), heap: Heap)
    -> (on, root, heap, made: Option((ev: Ref(Bell), listen: Listen(ev), ring: Ring(ev), alloc: Alloc(ev)))) {
    .Handle(at = shared, right = r) = on;
    (right = back, made) = D.event(at = shared, right = r);
    (on = .Handle(at = shared, right = back), made)
};

pub close_event = function (D: const Driver, inst: Name, on: Handle(D, inst), ev: Ref(Bell), listen: Listen(ev), ring: Ring(ev),
                            alloc: Alloc(ev), heap: Heap)
    -> (on, heap) {
    .Handle(at = shared, right = r) = on;
    (right = back) = D.close_event(at = shared, right = r, ev);
    (on = .Handle(at = shared, right = back))
};

// the background: the future's state goes into the cell, the bell is set to 0, and the record's `spawn` takes the step; on
// failure the future and the cell's access come back whole. The body writes the three fields and calls `D.spawn(step = step_of(F))`
pub spawn: function (D: const Driver, inst: Name, F: Async, first: 0 State(F), fut: Future(F, first), at: Ref(Seat(F)), free: Access(at, .Uninit),
                     on: Handle(D, inst), thread: ThreadId, root: Mask(thread, .Top), may: D.Launch(thread), plain: NoThread(State(F)),
                     gives: Eq(Needs(F), D.Block(thread)), done: List(Event), host: Host(done))
    -> (on, root, may, host: Host(append(_, done)),
        made: Result(Task(D, inst, first, at), (fut: Future(F, first), free: Access(at, .Uninit))));

// a group: a chain of tasks of one `F` and their cells, as Holds of chain.lus; `join_next` gives one back, result by value
pub Group: function (D: Driver, inst: Name, F: Async, k: Nat) -> tracked Type;
pub group: function (D: const Driver, inst: Name, F: Async, on: Handle(D, inst)) -> (on, group: Group(D, inst, F, 0));
pub spawn_into: function (D: const Driver, inst: Name, F: Async, k: Nat, first: 0 State(F), fut: Future(F, first), at: Ref(Seat(F)), free: Access(at, .Uninit),
                          group: Group(D, inst, F, k), on: Handle(D, inst), thread: ThreadId, root: Mask(thread, .Top), may: D.Launch(thread),
                          plain: NoThread(State(F)), gives: Eq(Needs(F), D.Block(thread)), done: List(Event), host: Host(done))
    -> (on, root, may, host: Host(append(_, done)),
        made: Result((group: Group(D, inst, F, .Succ(k))), (fut: Future(F, first), free: Access(at, .Uninit), group: Group(D, inst, F, k))));
pub join_next: async function (D: const Driver, inst: Name, F: Async, k: Nat, group: Group(D, inst, F, .Succ(k)), on: Handle(D, inst),
                               done: List(Event), host: Host(done))
    -> (on, host: Host(append(_, done)), group: Group(D, inst, F, k), at: Ref(Seat(F)), first: 0 State(F), value: Output(F)(first), free: Access(at, .Uninit));
pub cancel_all: function (D: const Driver, inst: Name, F: Async, k: Nat, group: Group(D, inst, F, k), on: Handle(D, inst),
                          thread: ThreadId, root: Mask(thread, .Top), done: List(Event), host: Host(done))
    -> (on, root, host: Host(append(_, done)), group: Group(D, inst, F, k));
pub close_group: function (D: const Driver, inst: Name, F: Async, group: Group(D, inst, F, 0));
pub cancel: function (D: const Driver, inst: Name, F: Async, first: 0 State(F), at: Ref(Seat(F)), on: Handle(D, inst), task: Task(D, inst, first, at),
                      thread: ThreadId, root: Mask(thread, .Top), done: List(Event), host: Host(done))
    -> (on, root, host: Host(append(_, done)), task: Task(D, inst, first, at));

// this task as the driver of its children: seated futures in a chain of cells, driven by this frame's step through `.Any`;
// a child is `Plain`, it asks nothing of its driver, since the parent knows none to ask
pub Plain: function (F: Async) -> 0 Type;                                                  // `Needs(F)` is the empty tuple
pub Seats: function (F: Async, k: Nat) -> tracked Type;
pub seats: function (F: Async) -> (seats: Seats(F, 0));
pub seat: function (F: Async, k: Nat, first: 0 State(F), fut: Future(F, first), at: Ref(Seat(F)), free: Access(at, .Uninit), seats: Seats(F, k),
                    plain: NoThread(State(F)), simple: Plain(F))
    -> (seats: Seats(F, .Succ(k)));
pub finish_next: async function (F: Async, k: Nat, seats: Seats(F, .Succ(k)), done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), seats: Seats(F, k), at: Ref(Seat(F)), first: 0 State(F), value: Output(F)(first), free: Access(at, .Uninit));
pub close_seats: function (F: Async, seats: Seats(F, 0));
pub both: async function (F: Async, G: Async, a0: 0 State(F), b0: 0 State(G), a: Future(F, a0), b: Future(G, b0), fa: Plain(F), fb: Plain(G),
                          done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), left: Output(F)(a0), right: Output(G)(b0));
pub Won = type (L: Type, R: Type) { pub Left(won: L, lost: R), pub Right(won: R, lost: L) };  // the winner, and the loser driven to its end under cancel
pub first: async function (F: Async, G: Async, a0: 0 State(F), b0: 0 State(G), a: Future(F, a0), b: Future(G, b0), fa: Plain(F), fb: Plain(G),
                           done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), won: Won(Output(F)(a0), Output(G)(b0)));
pub timeout: async function (F: Async, first: 0 State(F), fut: Future(F, first), after: Duration, simple: Plain(F), done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), got: Output(F)(first), late: Bool);                   // the value either way: on `late`, the child ended under cancel
pub pause: async function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) { await .Pause };

// a future run to its end on this thread, in a plain function: the loop of `inline.spawn` over a cell on the stack
pub block_on: function (F: Async, first: 0 State(F), fut: Future(F, first), thread: ThreadId, root: Mask(thread, .Top), may: Blocking,
                        plain: NoThread(State(F)), done: List(Event), host: Host(done))
    -> Result((root, may, host: Host(append(_, done)), value: Output(F)(first)), Exited);

// the leaves: one request each, with the signature of the twin in system.lus and no `may`; the reply is the result, and `host`
// is found at the exit as 2.5 finds the tracked fields of a result, grown by the reply's event
pub read = async function (file: Descriptor, waits: Waits, open: Open(file, waits), free: Free(waits),
                           n: Nat, buffer: Ref(Array(u8, n)), before: 0 Array(u8, n), access: Access(buffer, before),
                           size: usize, whole: Eq(nat(size), n), full: Filled(before), done: List(Event), host: Host(done))
    -> (fresh: List(u8), result: Result(Came(fresh), Stopped), host: Host(.Cons(.Read(file.number, fresh), done)), open,
        within: Le(length(fresh), n), after: 0 Array(u8, n), access: Access(buffer, after), still: Filled(after),
        prefix: Eq(take(length(fresh), after), contents(fresh))) {
    await .Read(file, buffer, size)
};
pub write = async function (file: Descriptor, waits: Waits, open: Open(file, waits), free: Free(waits),
                            n: Nat, buffer: Ref(Array(u8, n)), cells: 0 Array(u8, n), access: Access(buffer, cells),
                            count: usize, within: Le(nat(count), n), full: Filled(cells), done: List(Event), host: Host(done))
    -> (result: Result(Wrote(count), Stopped), host: Host(.Cons(.Wrote(file.number, take(nat(count), cells)), done)), open, access: Access(buffer, cells)) {
    await .Write(file, buffer, count)
};
pub accept = async function (file: Descriptor, open: Open(file, .NonBlocking), done: List(Event), host: Host(done))
    -> (result: Result(Accepted(.NonBlocking), Stopped), host: Host(.Cons(.Accepted(file.number), done)), open) {
    await .Accept(file)
};
pub sleep = async function (duration: Duration, done: List(Event), host: Host(done))
    -> (result: Result(Unit, Stopped), host: Host(.Cons(.Slept(duration.seconds, duration.nanoseconds), done))) {
    await .Sleep(duration)
};
pub notify = async function (ev: Ref(Bell), listen: Listen(ev), done: List(Event), host: Host(done))
    -> (listen, result: Result(Fired(ev), Stopped), host: Host(.Cons(.Waited(ev), done))) {
    await .Notify(ev)
};
// `connect`, `signal` and `join_thread` have the same shape over `.Connect`, `.Signal` and `.JoinThread` of section 2

// a leaf of one request: wait on the bell of the task's cell, which the driver that ends the task rings, then claim, which
// cannot fail once the bell rang. It serves a task of any instance one holds a handle to, from any driver, since `.Notify` is
// a request every driver serves. Cancelled while waiting, it gives the task back
pub join = async function (D: const Driver, inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, at: Ref(TaskCell(T)),
                           on: Handle(D, inst), task: Task(D, inst, first, at), done: List(Event), host: Host(done))
    -> (on, host: Host(append(_, done)),
        left: Result((value: 0 T(first), result: Access(at.result.ref, .Init(value)), state: Access(at.state.ref, .Uninit), word: Access(at.ended.ref, _)),
                     Task(D, inst, first, at))) {
    .Handle(at = shared, right = r) = on;
    .Task(inner = running, listen = ear) = task;
    (listen = heard, result) = await .Notify(ev = at.ended.ref);                           // `ear` goes in; `heard` comes back
    .Ok(value = rang) = result else { .Error { (on = .Handle(at = shared, right = r), left = .Error(reason = .Task(inner = running, listen = heard))) } };
    (right = back, value = v, ring = ring) = D.claim(cell = at, at = shared, right = r, task = running, fired = rang);   // `root`, `host`: found
    (access = word) = end_event(ev = at.ended.ref, listen = heard, ring = ring);
    (on = .Handle(at = shared, right = back), left = .Ok(value = (value = v, word = word)))
};
```

**A driver of a program, in pure Luminus.** The smallest one that is
real: every request is performed at once on the thread that asks, so no
ticket ever exists, and a task runs to its end inside `spawn`. It is what
`start` of `threads.lus` does where no thread can be made. It declares no
`extern` of its own; it uses `wait_event` and `wake_event` of
`driver.lus` as any program uses `system.lus`. Its loop state is the
name of the instance, made at `open` by `ghost.start` over a law with
one state, as `mutex.lus` makes the name of its tickets, and forgotten
at `close`; its shared cell is empty, one byte for an address to point
at; a driver with a ring keeps its ring in the loop state (H2). Under
`inline`, `.Any` performs its head and keeps the tail, so `first` and
`timeout` are what a driver with no concurrency can make of them: the
first request is performed whole, and a timeout is a sleep after it.
A program that needs them to race spawns on `threads` or `evented`,
as Zig's blocking `Io` panics on `asyncConcurrent` [P].

```
// inline.lus
(Ref, Access, Heap, Alloc) = std.memory;
(Host, Blocking, Exited, Event, Bell) = std.effects;
(ThreadId, Mask, NoThread) = std.invariant;
(Name, Law, Token) = std.ghost;
(Driver, Request, Reply, Step, Wake, TaskCell, CellAfter, StepOf, Listen, Ring, Fired, Wants, Later, later, kept,
 make_event, end_event, wait_event, wake_event) = std.driver;
(Duration, Open, May, Opened, Accepted, Came, Wrote, Stopped, Woken, Readiness) = std.system;
ghost = std.ghost;
memory = std.memory;
system = std.system;

// the law of a ghost state with one value: it names an instance and holds nothing
names: Law(Unit) = .Law(
    function (a, b) { .Unit },
    .Unit,
    function (state) { Unit },
    function (from, to) { Empty },
    _,
    function (a, b, c) { .Refl },
    function (a, b) { .Refl },
    function (a) { match a { .Unit { .Refl } } },
    function (from, to, rest, step, inv) { match step { } },
);

pub Idle = function (inst: Name, home: ThreadId) -> Type { Token(names, inst, .Unit) };   // nothing is queued: the name is the loop's state
pub Nowhere = function (inst: Name) -> Type { u8 };                                       // a handle points at one byte: there is no queue
pub Right = tracked type (inst: Name) { Right };
pub Block = function (thread: ThreadId) -> tracked Type { Blocking };                    // a task runs on the thread that spawned it
pub Launch = function (thread: ThreadId) -> tracked Type { Blocking };                   // and the spawn blocks until it ends

// a task that has ended: what its cell holds, and the Ring of its bell
pub Finished = type (S: Type, T: function (state: S) -> Type, first: 0 S, at: Ref(TaskCell(T)), inst: Name) {
    pub Finished(value: 0 T(first), result: Access(at.result.ref, .Init(value)), state: Access(at.state.ref, .Uninit), ring: Ring(at.ended.ref)),
};
pub NoTicket = tracked type (inst: Name, n: Nat, want: Request) { };          // never exists: no constructor, as Exited

open = function (thread: ThreadId, root: Mask(thread, .Top), may: Blocking, heap: Heap, done: List(Event), host: Host(done))
    -> (root, may, heap, host: Host(append(_, done)), made: Option((inst: Name, rt: Token(names, inst, .Unit), at: Ref(u8), right: Right(inst)))) {
    .Some(value = (at = byte)) = memory.alloc(T = u8).made else { .None { (made = .None) } };
    memory.write(at = byte, value = 0);
    (name = inst, token = fresh) = ghost.start(law = names, state = .Unit, holds = .Unit);
    (made = .Some(value = (rt = fresh, at = byte, right = .Right, inst = inst)))        // the byte's access and Alloc: in scope, no name, into `made`'s scope at close
};

close = function (inst: Name, thread: ThreadId, rt: Token(names, inst, .Unit), at: Ref(u8), right: Right(inst), heap: Heap) -> (heap) {
    .Right = right;
    ghost.forget(own = rt);
    memory.free(at);                                                                      // its access and Alloc are found
};

share = function (inst: Name, at: Ref(u8), right: Right(inst)) -> (right, more: Right(inst)) { (more = .Right) };   // no count: nothing is queued behind a right
merge = function (inst: Name, at: Ref(u8), right: Right(inst), more: Right(inst)) -> (right) { .Right = more; };

// nothing to turn: every task ended inside its spawn
turn = function (inst: Name, thread: ThreadId, rt: Token(names, inst, .Unit), root: Mask(thread, .Top), may: Blocking,
                 done: List(Event), host: Host(done))
    -> Result((rt: Token(names, inst, .Unit), root, may, host: Host(append(_, done)), left: usize), Exited) {
    .Ok(value = (left = 0))
};

// every request at once, with the blocking call of system.lus, after a poll with no timeout where the descriptor is a stream;
// the tokens of the request go in unnamed and come back in the reply. `perform` is what `submit` and `spawn` share
perform = function (thread: ThreadId, root: Mask(thread, .Top), may: Blocking, want: Request, done: List(Event), host: Host(done))
    -> (root, may, host: Host(append(_, done)), reply: Reply(want)) {
    match want {
        .Read(file, buffer, size) {
            system.wait_readable(file, milliseconds = -1);                                 // on a regular file it returns at once; `Forever(-1)` asks `may`
            (result, fresh = fresh) = system.read_bytes(file, buffer, size);              // `May(waits)` is `Unit` here, since `free` refutes `.Blocking`
            (reply = (result, fresh = fresh))
        }
        .Write(file, buffer, count) {
            system.wait_writable(file, milliseconds = -1);
            (result) = system.write_bytes(file, buffer, count);
            (reply = (result))
        }
        .Accept(file) {
            system.wait_readable(file, milliseconds = -1);
            (result) = system.accept_connection(listener = file);
            (reply = (result))
        }
        .Sleep(duration) {
            (result) = system.sleep(duration);
            (reply = (result))
        }
        .Notify(ev) {
            (listen = heard, result) = wait_event(ev);
            (reply = (listen = heard, result))
        }
        .Any(tokens = chain) {                                                             // the head is performed, the tail kept
            match chain {
                .None { (reply = (which = 0, want = .Pause, reply = (result = .Unit), rest = later(kept = .None))) }
                .Some(head, rest = tail) {
                    (reply = answer) = self(want = head);
                    (reply = (which = 0, want = head, reply = answer, rest = later(kept = tail)))
                }
            }
        }
        .Resume(rest) { (kept = chain) = kept(rest); (reply = answer) = self(want = .Any(tokens = chain)); (reply = answer) }
        .Cancel(rest) {                                                                    // nothing is in flight: each kept request is answered cancelled as it comes
            (kept = chain) = kept(rest);
            match chain {
                .None { (reply = (which = 0, want = .Pause, reply = (result = .Unit), rest = later(kept = .None))) }
                .Some(head, rest = tail) { (reply = (which = 0, want = head, reply = cancelled(head), rest = later(kept = tail))) }
            }
        }
        .Pause { (reply = (result = .Unit)) }
    }
};

// the reply of a request that was not performed: `.Cancelled` in the place of its value, its tokens given back as they came
cancelled: function (want: Request) -> (reply: Reply(want));

submit = function (inst: Name, thread: ThreadId, rt: Token(names, inst, .Unit), root: Mask(thread, .Top), may: Blocking,
                   want: Request, done: List(Event), host: Host(done))
    -> (rt, root, may, host: Host(append(_, done)), made: Result(Reply(want), NoTicket(inst, _, want))) {
    (reply = answer) = perform(want);
    (made = .Ok(value = answer))
};

// no ticket was ever made: a match with no branches on a type with no constructor
try_claim = function (inst: Name, n: Nat, want: Request, thread: ThreadId, rt: Token(names, inst, .Unit), root: Mask(thread, .Top),
                      ticket: NoTicket(inst, n, want), done: List(Event), host: Host(done))
    -> (rt, root, host: Host(append(_, done)), made: Result(Reply(want), NoTicket(inst, n, want))) {
    match ticket { }
};

// run the task here, step after step, each request performed as it is handed up, until it is done; then ring its bell
spawn = function (inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, thread: ThreadId,
                  at: Ref(u8), right: Right(inst), root: Mask(thread, .Top), may: Blocking,
                  cell: Ref(TaskCell(T)), state: Access(cell.state.ref, .Init(first)), slot: Access(cell.result.ref, .Uninit),
                  word: Access(cell.ended.ref, .Bell(count = 0, waiter = 0)),
                  plain: NoThread(S), done: List(Event), host: Host(done), step: StepOf(Block, T, first))
    -> (right, root, may, host: Host(append(_, done)),
        made: Result((task: Finished(first, cell, inst), listen: Listen(cell.ended.ref)),
                     (state: Access(cell.state.ref, .Init(first)), slot: Access(cell.result.ref, .Uninit),
                      word: Access(cell.ended.ref, .Bell(count = 0, waiter = 0))))) {
    (listen = ear, ring = bell) = make_event(ev = cell.ended.ref);                         // `word` goes into the Ring
    loop (current: 0 S = first, state: Access(cell.state.ref, .Init(current)), slot: Access(cell.result.ref, .Uninit),
          ran: List(Event) = .Nil, host: Host(append(ran, done)), got: Wake = .Start, bell: Ring(cell.ended.ref)) unbounded {
        .Ok(value = (next, after = after)) = step(at = cell, got) else {                   // the rest is found
            .Error(reason) { (made = .Error(reason = (state, slot, word = lost))) }        // an Exited: the cell as it was; the bell's access out of the Ring
        };
        match next {
            .Done {
                wake_event(ev = cell.ended.ref, ring = bell);                               // the bell rings; nobody waits on it here
                (made = .Ok(value = (task = .Finished, listen = ear)))                     // value, result, state, ring: found
            }
            .Wait(want) {
                (reply = answer) = perform(want);                                          // `root`, `may`, `host`: found
                self(current = after, got = .Replied(want = want, reply = answer))         // `want` beside the reply is erased: the step reads which it was
            }
        }
    }
};

reap = function (inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, cell: Ref(TaskCell(T)), thread: ThreadId,
                 at: Ref(u8), right: Right(inst), root: Mask(thread, .Top), task: Finished(first, cell, inst), done: List(Event), host: Host(done))
    -> (right, root, host: Host(append(_, done)),
        left: Result((value: 0 T(first), result: Access(cell.result.ref, .Init(value)), state: Access(cell.state.ref, .Uninit),
                      ring: Ring(cell.ended.ref)),
                     Finished(first, cell, inst))) {
    .Finished(value = v) = task;                                                             // result, state, ring: in scope, found by the result
    (left = .Ok(value = (value = v)))
};

claim = function (inst: Name, S: Type, T: function (state: S) -> Type, first: 0 S, cell: Ref(TaskCell(T)), thread: ThreadId,
                  at: Ref(u8), right: Right(inst), root: Mask(thread, .Top), task: Finished(first, cell, inst), fired: Fired(cell.ended.ref),
                  done: List(Event), host: Host(done))
    -> (right, root, host: Host(append(_, done)), value: 0 T(first), result: Access(cell.result.ref, .Init(value)),
        state: Access(cell.state.ref, .Uninit), ring: Ring(cell.ended.ref)) {
    .Finished(value = v) = task;
    (value = v)
};

event = function (inst: Name, thread: ThreadId, at: Ref(u8), right: Right(inst), root: Mask(thread, .Top), heap: Heap)
    -> (right, root, heap, made: Option((ev: Ref(Bell), listen: Listen(ev), ring: Ring(ev), alloc: Alloc(ev)))) {
    .Some(value = (at = ev)) = memory.alloc(T = Bell).made else { .None { (made = .None) } };
    memory.write(at = ev, value = .Bell(count = 0, waiter = 0));
    (listen = ear, ring = bell) = make_event(ev);                                           // the access goes into the Ring; the Alloc is found
    (made = .Some(value = (ev, listen = ear, ring = bell)))
};

close_event = function (inst: Name, at: Ref(u8), right: Right(inst), ev: Ref(Bell), listen: Listen(ev), ring: Ring(ev), alloc: Alloc(ev), heap: Heap)
    -> (right, heap) {
    (access = word) = end_event(ev, listen, ring = ring);
    memory.free(at = ev);
};

pub inline: Driver = .Driver(open, close, share, merge, turn, spawn, submit, try_claim, reap, claim, event, close_event);
```

The formers `Loop`, `Shared`, `Right`, `Running`, `Ticket`, `Block` and
`Launch` are implicit fields of the record and are found from the
types of the twelve functions, as `malloc` leaves its `State` out
(4.7). What this shows of the shape: a driver is a record of plain
functions, as `malloc` is; it has no identity of its own, since a
program reads `D` off `Handle(D, inst)`, and each instance has the name
its `open` made; nothing in it needs the compiler; and the one thing it
must honour is the type of each field, which is where the rules of
section 2 live. A driver over `kqueue` or `io_uring` differs in
`submit`, which enters a ring and gives a ticket, in `turn`, which
reaps completions and resumes the parked tasks, and in that those two
call `extern`s, each with its lemma; and its `Shared` is a real queue,
where `inline`'s is a byte. `inline`'s `reap` cannot fail, since its
`spawn` returns only when the task ended.

**Two drivers at once.** `threads` for a task that waits on another
agent with a blocking call and so needs `Blocking`, `evented` for a
task that waits on an event. A task is on one of them, by the handle it
was spawned through; the two meet on the event, which one side wakes
and the other awaits. Neither body names a driver. Nothing of one
driver is in the other's hands: `main` holds two handles, each of its
kind, and the events are cells of the `evented` instance whose tokens
went where each task needs them.

```
// two.lus
(Host, Blocking, Event, Bell, Exited, exit, puts, open_heap, close_heap) = std.effects;
(Ref) = std.memory;
(Listen, Ring, wait_event, wake_event) = std.driver;
memory = std.memory;
driver = std.driver;

// on `threads`: wait for the go with the blocking call, then wake the tick; it asks `may: Blocking`, so `evented` refuses it at a spawn
tick = async function (go: Ref(Bell), hear: Listen(go), ev: Ref(Bell), ring: Ring(ev), may: Blocking, done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), hear: Listen(go), ring: Ring(ev), may) {
    (listen = heard, result) = wait_event(ev = go);                                      // a plain call: it waits on `main`, which `may` allows
    wake_event(ev);                                                                      // `ring` and `host` are found
    (hear = heard)
};

// on `evented`: wait for the tick, then say so
notice = async function (ev: Ref(Bell), listen: Listen(ev), done: List(Event), host: Host(done))
    -> (host: Host(append(_, done)), listen: Listen(ev)) {
    (listen = heard, result) = await driver.notify(ev);                                 // the stop: the frame returns to the loop until the wake
    puts(text = "ticked");
    (listen = heard)
};

main = function (host: Host(.Nil)) -> Result((host: Host(_)), Exited) {
    open_heap();
    .Some(value = (rt = workers, on = pool)) = driver.open(D = driver.threads).made else { .None { .Error(reason = exit(status = 1)) } };
    .Some(value = (rt = loop_rt, on = loop_on)) = driver.open(D = driver.evented).made else { .None { .Error(reason = exit(status = 1)) } };
    (on = loop_1, made = first) = driver.event(on = loop_on);
    .Some(value = (ev)) = first else { .None { .Error(reason = exit(status = 1)) } };     // `listen` and `ring` of `ev`: unnamed
    (on = loop_2, made = second) = driver.event(on = loop_1);
    .Some(value = (ev = go, ring = start)) = second else { .None { .Error(reason = exit(status = 1)) } };   // `main` keeps the Ring of `go`
    .Some(value = (at = tick_cell)) = memory.alloc(T = Seat(tick)).made else { .None { .Error(reason = exit(status = 1)) } };
    .Some(value = (at = notice_cell)) = memory.alloc(T = Seat(notice)).made else { .None { .Error(reason = exit(status = 1)) } };
    (on = pool_1, made = spawned) = driver.spawn(fut = tick(go, ev), at = tick_cell, on = pool);   // D = threads, off `pool`; `hear`, `ring`: found, into the frame
    .Ok(value = ticker) = spawned else { .Error { .Error(reason = exit(status = 1)) } };
    (on = loop_3, made = watched) = driver.spawn(fut = notice(ev), at = notice_cell, on = loop_2);   // D = evented; `listen`: found, into the frame
    .Ok(value = noticer) = watched else { .Error { .Error(reason = exit(status = 1)) } };
    wake_event(ev = go, ring = start);                                                   // go
    .Ok(value = (rt = idle)) = driver.run(rt = loop_rt) else { .Error(reason) { .Error(reason) } };   // returns when `notice` has ended
    (on = loop_4, left) = driver.reap(task = noticer, at = notice_cell, on = loop_3);
    .Ok(value = (value = said)) = left else { .Error { .Error(reason = exit(status = 1)) } };
    (listen = back) = said;                                                              // Output(notice)(first): the Listen comes out by value
    .Ok(value = (value = joined)) = driver.block_on(fut = driver.join(task = ticker, at = tick_cell, on = pool_1)) else { .Error(reason) { .Error(reason) } };   // `main`'s Blocking: found
    .Ok(value = (value = ticked)) = joined else { .Error { .Error(reason = exit(status = 1)) } };
    (hear = heard, ring = around) = ticked;
    memory.free(at = notice_cell);                                                       // the three accesses of each cell mend into one (2.10)
    memory.free(at = tick_cell);
    (on = loop_5) = driver.close_event(ev, on = loop_4, listen = back, ring = around);
    (on = loop_6) = driver.close_event(ev = go, on = loop_5, listen = heard, ring = start);
    driver.close(rt = idle, on = loop_6);
    driver.close(rt = workers, on = pool_1);
    close_heap();
    .Ok(value = (host))
};
```

`tick` is spawned on `threads`, so it runs on a thread of the pool and
its `wait_event` holds that thread until `main` rings `go`, which its
`may` allows; `notice` is spawned on `evented`, so its `await` returns
its frame to the loop. Neither names its driver: the handle does, and
`D` is read off it. The events are made by the `evented` instance and
their cells stay behind the tokens; the `Listen` of `ev` goes to the
task that waits and its `Ring` to the task that wakes, and `wake_event`
takes no handle, so a task of another driver may call it. What is
refused by type if written: `driver.spawn(fut = tick(go, ev), at =
tick_cell, on = loop_2)`, since `tick` asks `may: Blocking` and
`evented`'s `Block` is `Unit`, which `gives` refuses; `driver.reap(task
= noticer, on = pool_1)`, since `noticer` is a `Task(driver.evented,
...)` and `pool_1` a `Handle(driver.threads, ...)`; and `tick(go, ev);`
written as a statement, since its `Pending` would be left on the floor.
`threads.spawn` of today stays the primitive, and `driver.threads` is
written over it: its `run` passes the thread's `Blocking` to the step
(J17). The same two bodies, run by `block_on` from `main` with no
spawn, run one after the other on `main`'s thread, with `main`'s
`Blocking` found, once `main` has rung `go` first.

## 3. Flaws found in the first round, and the fix

F1. **`run` and `step` were typed `Host(.Nil)`.** `start`'s fallback runs
    `run` on the caller's thread, whose `Host` is `Host(done)`. Fix: both are
    polymorphic in `done`; `spawn` calls `run` at `.Nil`.
F2. **A step that spawns had no access to the runtime.** Fix: `Handle`.
F3. **One request per wait.** Fix: tickets, above.
F4. **A step could block an evented loop.** Fix: `Blocking(thread)`. Zig
    has the same hole, "`async` where `concurrent` was needed", and checks
    nothing [P].
F5. **Runtime bookkeeping would litter the trace.** Fix: not events.
F6. **Futurelock.** Oxide's RFD 609: a task stops polling a future that
    awaits a fair lock, awaits something else that needs the lock, the lock
    is granted to the unpolled future, and the task hangs [P]. Here a task
    cannot stop watching a ticket: the runtime holds the registration and
    wakes the task on any completion.
F7. **A ticket names its ring.** Above.
F8. **A state could hold a `Host`.** Fix: `NoThread(S)`.

## 4. The cases

Verdict per case. "OK" means written with what exists and accepted for the
reason it is safe.

**I/O.** read, write, accept, connect, sleep, signal, child exit: requests;
the reply carries the access and what came. Vectored I/O: a request with a
list of accesses. Zero-copy and registered buffers: the request holds the
`Alloc` too, and the ticket returns the access only at the last completion
(io_uring's zero-copy send posts two completions [P]). Multishot accept and
recv: a ticket that completes several times, its index changed per buffer,
ended when the kernel drops `F_MORE` [P]. Regular files under epoll: they
cannot be added at all, `EPERM` [P]; the runtime routes them to a worker
thread or a ring, and the task does not know. Readiness vs completion: a
task sees completions only; on epoll and kqueue the runtime reads on
readiness, loops on spurious wakeups and `EAGAIN` [P: Mio, Tokio], and
completes; io_uring, IOCP, WASI 0.3 streams [P] and DMA complete by
themselves. One task shape for all five. EINTR, short writes, two values of
`EWOULDBLOCK` [P: write(2), signal(7)]: in `perform` of each runtime, once.
errno: read in the same step, after the call, ordered by the `Host`; a step
cannot suspend between the two. SIGPIPE: the runtime's `open` ignores it or
sends with `MSG_NOSIGNAL`; `EPIPE` is a reply. Signals: `open` blocks the
mask before any thread exists, as `signalfd` requires [P]. A nonblocking
read inside a step: the token `Open(file, .NonBlocking)` says it needs no `Blocking`. All
OK.

**Tasks.** spawn and join: linear handle, joined once; a parent that is a
task waits with `driver.join` and claims with `reap`. Groups: a `Group`,
a linear chain, `join_next`. Cancel: a request the task answers, or the cell
back while parked. Cancel delivery: at the next wake; a step that never
returns is never cancelled, which the instance's policy states; Swift [P],
Kotlin [P], Trio [P], Zig [P] and Gears [P] are cooperative too, and none
checks that the task reaches a check. Select, race, timeout: `driver.first`, `driver.timeout`, over `.Any` (2b).
Nested spawn: `Handle`. Task-local state: in `S`. Migration: `NoThread(S)`
and the queue's pair. Pinning: `Home`. CPU-bound work on an evented loop:
the step spawns a thread, which needs no `Blocking`, and waits on a
`.JoinThread` ticket, which the runtime completes when the thread's last
act wakes it. `exit` with tasks in flight: the `Exited` path leaves what it
holds, and the process ends. Runtime shutdown: `close` cannot be called
while a task or a ticket is alive, by their class; a disk operation that
cannot be cancelled [P: io_uring_cancelation(7)] is waited. Tokio's
`shutdown_timeout` "leaks unfinished work and its threads" [P]. Two runtimes
at once: different handle types; cross-waits through `.Notify`. A nested
loop inside a task: needs `Blocking`, refused on `evented`, allowed on
`threads`. A ticket handed to another task: `adopt`. A critical section
that must not be cancelled: the task ignores `.Cancelled` until done. All
OK.

**Memory.** A buffer across a wait: in `S` by move. A buffer in flight: the
access in the ticket. A parent's stack buffer lent to a child: a part of the
access in `S`, back at join, and the parent cannot return before, since the
local's access must be whole at its `}` (2.10), which is what protects
`halves.lus` today. An address into the task's own state: a record cut by
field, above. Static cells for tasks, no heap: static memory has accesses
given to `main`; a task cell can be one. An array of task cells: the arena
cuts the array's access per cell. Sharing on one thread without atomics: a
`.Local(home)` invariant, opened with the `Mask` received at resume and
`Home`. Sharing across workers: `.Atomic`, mutex, `Arc`. A mutex guard
across a wait: `lock` needs `Blocking`, so on `evented` the task uses a lock
over `.Notify`, Tokio's "async Mutex, not std Mutex" [P] as a rule. DMA: the
ticket owns the access while the engine owns the buffer; a stack buffer is
fine, since the frame cannot end before the ticket is claimed; the fences,
release before start and acquire at wait [P: Embedonomicon], are the lemma
of the DMA runtime's externs. All OK. R1 to R3 of section 7 as stated.

**Trace.** Per-task trace: `mine`, kept by the runtime, visible to the
step. Total order on a one-thread runtime: the thread's `done`, which is
more than threads give. A cancelled task's trace: `mine` at `try_cancel`,
and `.Cancelled` in the canceller's trace. A cancelled read that still
wrote bytes [P: io_uring_cancelation(7)]: the completion says so and the
event records it. Order between tasks through a lock or a channel: the
lock's content carries its own list, the ICFP 2021 pattern of `trace(t)`
inside the locked resource [P]. Checker cost, measured with a probe token
`Tr(done)` on the release `lus`: 100 effects in one body check in 0.08 s,
800 in 2.06 s against 0.19 s with no index, and 1600 hit the depth limit of
the term store (LUS9002, `MAX_DEPTH` 10,000). Quadratic in both checkers:
the core conversion has no sharing shortcut where the kernel's has one, and
`zonk` re-quotes each solved `done_k`, whose solutions chain. Two fixes, a
pointer-equality shortcut on shared arguments in the core conversion and a
`zonk` that reuses an already written meta, and the hole of a result keeps `n`
per body. LUS4020 is fixed (bb77b143): a recursion over the `Host`, with
or without a `Heap`, checks today. The `serve` example of 2.14 is rewritten
with the `Host` as a state.

**Targets.** epoll, kqueue, io_uring, IOCP and WASI all hand events to the
loop; none calls into the program [P: the call signatures]. LUS6011 stands.
wasm: `canon lift` with a callback is stackless, and the step is that
callback; Asyncify costs about half the size and a fifth of the speed [P];
stack switching is not standard. Embedded: static cells with sized frames,
Embassy's shape [P]; generic tasks are allowed here, since instances compile
apart, where Embassy's cannot [P]; the interrupt entry is above.

## 5. What others suffer, and why not here

**Cancel safety** (Rust). Cancel is drop at an `.await`; `select!` drops the
losers; `Drop` cannot await; `AsyncDrop` is nightly with open soundness bugs
and is tied to immobile types in 2026-2027 [P: RFD 400, boats, tracking
issue, roadmap]. Mandry: an async destructor's future can itself be
abandoned [P]. Here cancel is a request the task answers, or the cell back
while parked; cleanup is code; there is no destructor to abandon.

**Pin** (Rust). Self-referential state machines plus moves by byte copy;
`Pin` is a library contract with a drop guarantee, manual projection, and an
unsoundness record: `ReadHalf::unsplit` (RUSTSEC-2023-0005), rio
(RUSTSEC-2020-0021, CVSS 9.8), `pin!()` through deref coercion (2026),
`moveit` [P]. Here the state is a cell the handle names; an address into it
is a part of its access; moving the cell needs the whole access, which the
parts deny. No contract, no projection.

**Forget, scoped tasks** (Rust). `mem::forget` is safe, so a scope's join
can be skipped and borrowed data freed under a running task; Mandry: not
parallel, borrowing and structured at once; the `Forget`/`Leak` trait is
exploratory for 2026-2027 [P]. Here a handle and a ticket are class `1`,
and a local's access is whole at its `}`: nothing forgets them. All three
properties hold at once.

**io_uring with borrowed buffers** (Rust, Zig). The kernel keeps the buffer
after the future is dropped; boats: "the kernel must own the buffer";
tonbo: correct use needs exactly-once futures, "i.e. linear types" [P];
TigerBeetle waits for every cancelled completion before freeing [S]. Here
the access is inside the ticket until the completion, and the ticket cannot
be forgotten. `cancel_op` gives the completion when the kernel won the race,
which is `-EALREADY` and "wait for its own CQE" [P].

**Send across await, work stealing** (Rust). `tokio::spawn` needs `Send +
'static`, which "curses all your code"; thread-per-core runtimes drop it and
split the ecosystem [P]. Here tokens are per value, not per type: a token
moves with the task, and only what belongs to a thread is excluded, by
`NoThread(S)`; what a pinned task may use on its thread, `Home` says.

**Colouring and duplication** (Rust, Zig, Kotlin). `copy` and `async_copy`;
async fn in traits cannot be `dyn`; keyword generics "in progress" since
2022 [P]. Kotlin: a suspend function is callable only from one [P]. Zig says
colouring is defeated; critics say an `Io` parameter is a colour [S]. Here
one `step` serves `threads` and `evented`; the colour is the signature, as
`Host` already is, and `Block`, `Home` and `Handle` are what differs per
instance.

**Executor coupling, wakers** (Rust). Libraries pick a runtime; `tokio::spawn`
needs a thread-local ambient runtime and panics outside one; `Waker` is
`Send + Sync + Clone`, atomics even on one thread, `LocalWaker` unstable;
`async_trait` boxes every call [P]. Zig: devirtualization only with one
instance, and an instance pulls in all of about 105 entries [S]. Here the
kind is a const key where a handle or a cell is held: direct calls, no waker, no box,
unused fields dead; and no run-time choice at all, said plainly.

**Blocking in async** (Rust, Zig, Kotlin). Ryhl: 10 to 100 microseconds
between awaits, `spawn_blocking` for the rest, and nothing checks [P]. Zig:
`async` where `concurrent` is needed deadlocks on a serial backend [P].
Kotlin: `runBlocking` inside a coroutine starves the pool [P]. Here a token:
the loop keeps `Blocking`, and a step cannot take what it does not have,
unless its instance hands it over on purpose.

**Future size** (Rust). Arguments copied into each nested frame; 8 KB
becomes 16 KB, ten levels 265 KB, Fuchsia saw 400 KB futures; still open
[P: #62958]. Here a value moves or the program passes a `Ref`; the frame
type is named and `size_of` answers; `.Wait` carries the request and nothing else.

**Leaks of continuations** (OCaml 5, WasmFX, Affect, Hazel). OCaml checks
"resume at most once" at run time, never "at least once", and a fiber not
resumed leaks [P]. WasmFX expects correct code to consume continuations
linearly and checks nothing [P]. Hazel's logic is affine: a handler may drop
`k` [P]. Affect is affine; a linear version with `discontinue` is future
work [P]. Here class `1` is linear and `cancel` is the discharge; a task or
a ticket is never dropped.

**Promises and unique results** (Hazel, Affect). A promise is persistent, so
a task's result must be persistent too; a unique resource cannot come back
through one [P]. Here `reap` is exclusive and `T(first)` carries tokens, as
`halves.lus` does today.

**Cooperative cancel that may never land** (Swift, Kotlin, Trio, Gears, Zig).
"Cancellation has no effect at all unless something checks" [P: SE-0304];
Trio: code that never reaches a checkpoint "hogs the run loop" [P]. Here the
same, and the instance's policy says what follows from a step returning;
nothing pretends more.

**Go.** Stacks copied on growth, `morestack` cost in pointer adjustment [P];
no cancellation but convention; leaked goroutines invisible until Go 1.26's
experimental profile; races found only at run time [P]. Here no stacks, a
frame is a type; a handle is joined; a race is a missing token.

**Sans-I/O.** "You write the event loop and subtle bugs follow"; rc-zip's
forced copy from a mutable-only lend [P]. Here the loop is the runtime,
written once per instance, and a buffer goes by access.

**Capabilities that escape** (Scala, Effekt, Austral). Capture checking keeps
`Async` from escaping by boxing rules, still experimental [P]; Effekt makes
capabilities second class [P]; Austral: "all guarantees are lost at the FFI
boundary" [P]. Here `Host`, `Mask`, `Blocking` and an `Opened` cannot be in
a state by `NoThread`, and an extern is a lemma in the model.

**Trace under threads.** ICFP 2021 keeps one global trace behind an
invariant [P]; Abstract I/O Specification splits and joins tokens, with
`fork` giving no result [P]; IronFleet keeps a journal per host and orders
receives before sends to reduce [P]; FCSL has per-thread histories with
global timestamps [P]. No system read merges a child's trace at the join as
one event. What that loses: the order of two threads' events, unless a lock
gives it [inference]. That is the order the language already says does not
exist.

## 6. The second round: valid programs the first draft refused

Each was a memory-safe, provable program, refused or made costlier by a
line of the first draft. The fix is in section 2; here is what was wrong.
CONFIRMED means the rule was traced in `lang.md` or `std/`.

**Rules and types**

G1. *A step never may not end* refused `mutex.lus:289` (`lock`),
    `arc.lus:878` (`clone`, a CAS retry) and `flag.lus:138` (`wait`), on
    every runtime, and contradicted the note's own "a step on `threads` may
    block". By 2.8 "may not end" is a property of definitions found by
    mention, so it cannot be checked through a function value either: a
    `with_timeout(step)` combinator could not be written. CONFIRMED. Fix:
    no such rule; `Policy` per instance, conditional on a step returning.
G2. *`StepOf` had a `const` key binder inside a function type*, and 2.15
    says: "A function type with a key or a `Type` or family binder may be
    written, but no value of it is in the program: a value of it is held at
    `0`, or is a key or a field of a key ... A binder or a result in the
    program of a type that holds such a function type, itself or in a field
    at any depth, is LUS2018." The runtime stores the step and calls it on
    resume, so it is a value in the program, not a key. No step could exist,
    and no generic task. CONFIRMED. Fix: `StepOf(id, R, S, T)` indexed by
    the key, no binder inside; a generic task passes a lambda, which 2.5
    compiles "once per value of its keys, and the lambda with it".
G3. *"A runtime value passed at run time is allowed, indirect"* was false:
    the record's fields have `Type` binders, so by the same sentence of 2.15
    a `Runtime(id)` in the program is LUS2018, and `R.State` has no layout
    off a key. `Allocator` is the same and is only ever a key. CONFIRMED. Fix: said so;
    a `match` over const instances; `concurrency.md` section 5 corrected.
G4. *`Ticket`, `Completed` and `claim` as externs with no constructor* made a
    runtime in pure Luminus impossible, since "a value used once never
    comes from nothing" (4.2), and every runtime trusted the same externs.
    CONFIRMED. Fix: fields of the record; a pure runtime is checked code.
G5. *`Request` was closed*, so no channel, semaphore or oneshot between
    tasks, no task waiting for a task, no sibling cancel without a handle.
    CONFIRMED. Fix: `.Notify(cell)` and `wake`.
G6. *`.Wait(state: S)` carried the state by value* while the cell held it:
    a copy of `size_of(S)` per wait, which Rust's in-place poll does not
    pay. CONFIRMED. Fix: `.Wait` carries nothing.
G7. *The resume argument was a `Completed`*, class `1` and required: no
    first run, no yield, no cancel, and with erased indices no way to tell
    which ticket completed, nor to call `claim`, whose indices had to agree
    by a proof nothing gave. CONFIRMED. Fix: `Wake`, and `claim` decides
    by id at run time.
G8. *`submit` could not complete at once*: a ready socket or a free lock
    cost a suspension and a queue round trip, where Tokio returns `Ready`
    [P]. CONFIRMED. Fix: `submit` gives a `Completed` or a `Ticket`;
    `try_claim`.
G9. *Completions followed the submitting task*: a ticket handed to another
    task, or held by a cancelled task's canceller, or by `main`, could never
    be claimed. CONFIRMED. Fix: `adopt`, `wait_op`.
G10. *`join` and `cancel` were synchronous and took no `Blocking`*: a parent
    that is a task could not wait for a child; a cancel on a pool had to wait
    for a running step; a generic supervisor got an `S` of class `1` it
    could not dispose of; a shield could not be written. CONFIRMED. Fix:
    `await` and `reap`; `cancel` as a request; `try_cancel` while parked;
    `join` with `Blocking` for a holder that is no task.
G11. *`spawn` had no failure path*, so `threads` could not implement it:
    `pthread_create` fails with `EAGAIN`. CONFIRMED. Fix: `Result`, as
    `threads.spawn`.
G12. *Nothing tied `did` at `join` to the task's steps*, and `cancel` took no
    `Host`, so `.Cancelled(did)` went nowhere. CONFIRMED. Fix: the runtime
    keeps `mine` as the sum of the steps' `did`, hands it to the step, gives
    it at `join`, `reap` and `try_cancel`; `cancel` records `.Cancelled`.
G13. *`Fair(did)` as a fact every `run` owes* refused priority schedulers,
    Tokio's budget and LIFO slot, and a ring loop that reaps a batch before
    draining its queue. CONFIRMED. Fix: `Policy` per instance.
G14. *A step never learned its thread*: `Runs(.Local(owner), thread)` is
    `Eq(owner, thread)` (`invariant.lus`), so a pinned task could not open
    a `.Local` invariant, nor use `Pending(P, thread)` or `Acquires(v, thread)`
    across a wait; and `run` took no `Mask` to lend. CONFIRMED. Fix: `Home`;
    `run` takes `root`.
G15. *`join` and `cancel` gave no access back and `Task` did not name the
    cell*: a task on a local was LUS4019 at its `}`, and a heap task could
    never be freed. CONFIRMED. Fix: `Task(S, at, T)`; the access comes back
    `.Uninit`. The frame is protected by 2.10's whole access at `}`, not by
    class `1` as the first draft said.
G16. *Effects in `match` branches*: the merge of 2.6 is written for "an
    access with different contents" only, so `Host` needed a tuple in every
    branch. CONFIRMED. Fix: the rule extended to the index of every tracked
    token; `append` kept right-nested; a bare `host` in a result.
G17. *Every function with effects had to write `did`*. Fix: the bare `host`.
G18. *A nonblocking read inside a step* was refused: `read` took `Blocking`
    whatever the descriptor. Fix: `Descriptor(mode)` and `May`.
G19. *A deliberate short block in a step* (one `fsync` at shutdown) was
    refused. Fix: `Block` is the instance's; an instance may hand it over.
G20. *Which calls take `Blocking` was unsaid*; `open` of a regular file,
    `socket`, `getenv`, `now` would have been refused in a step, which nginx
    does in its loop. Fix: the criterion, "waits on an agent that may never
    act", and the list.
G21. *A step that spawns on a pool* needed the runtime's lock, which needed
    `Blocking`. Fix: `Handle` over a lock-free queue.
G22. *A buffer in the task's own state* was described as "a part of that
    access", which a ticket cannot hold while the step returns the whole.
    Fix: one record cut by field.
G23. *A multishot ticket kept the same `want`* after giving a buffer out, so
    it still claimed that buffer: unsound. PLAUSIBLE. Fix: the index changes
    per completion; `provide` moves a buffer back in.
G24. *`T` was a fixed type*, so a task's result could not speak of the state
    it was spawned with. Fix: `T: function (first: S) -> Type`, as `R(state)`
    for threads.

**Restrictions that stay, stated**

R1. Recursion without bound across a wait: a frame per level in the heap,
    written by hand, or a fiber runtime. Rust boxes the recursive future
    [P]; Kotlin allocates a continuation per level [P].
R2. An async function that awaits itself, even to a constant depth: its
    frame type would hold itself (LUS6004 passes every key unchanged). The
    call goes through a `Ref` to a frame the program places. Verbosity, not
    machine code.

## 7. The third round: soundness, a runtime in pure Luminus, the compiler

Three readings of the second draft, each by someone who had not written
it: one trying to break safety, one writing ten programs against the
signatures, one reading `lus_core`, `lus_elab`, `lus_kernel` and the
backend and probing the release compiler with a token `Tr(done)`. Each
finding was traced to a rule before it was kept. The fix is in section 2.

**Soundness**

H1. *`first` was free in `join` and `reap`*: `Task(S, at, T)` did not record
    it, so a caller could write `first = forged` and get `T(forged)`, an
    access at any address. CONFIRMED by 2.3, "an implicit binder is left
    out, or written `name = e`". Fix: the handle names `first`.
H2. *`close` trusted class `1`*: a `1` value lives on in a cell, a mutex or
    another thread's state, and a ring freed under it is a use after free;
    and two `open`s of one instance gave two states a `join` could cross.
    CONFIRMED by 1.1. Fix: the instance name on every handle, and a ghost
    counter `close` takes back whole, as `mutex.cancel` takes its `Tickets`.
H3. *A lone `Completed` could never be opened*: `submit`'s try-first path,
    `wait_op`, and every `Wake.Done` handed the step a class-`1` token that
    only `claim(ticket, got)` consumed, with indexes that had to agree by a
    proof nothing gave; a ring is a `Name`, erased, so "by id" could not
    tell two rings apart. CONFIRMED. Fix: a wake carries a hint; the one
    source of a reply is `try_claim` of a ticket; the agreement is a ghost
    map of the instance.
H4. *No operation took a `Mask`*, so no atomic and no invariant could run
    inside one, and a pure runtime had no lock-free queue, no CAS for
    `try_cancel`, no futex for `wake`. CONFIRMED by 4.10. Fix: each takes
    `thread` and `root`.
H5. *The step's binders of type `S` were values*, "marks are inferred
    nowhere" (1.2): the runtime had no `first` after the first step, and
    `after: S` copied the state per resume, undoing G6; a runtime compiled
    once could not call steps of different `S`. CONFIRMED. Fix: `0` marks,
    one ABI, the result in the record's slot.
H6. *`Home(thread)` named a `home` nothing bound*: a key's fields are closed
    terms and nobody builds a `ThreadId` (4.8), so only `invariant.first`
    could be a home. CONFIRMED. Fix: `Home(home, thread)`, the home on the
    task and the state, the fact from the worker's queue.
H7. *`run`, `join`, `wait_op` and `perform` had no `Exited` path*, while a
    step gives one that must be passed up (4.2). CONFIRMED. Fix: `Result`.
H8. *`await` consumed the task*, leaving `reap` nothing. CONFIRMED. Fix: it
    gives the task back with the ticket.
H9. *`wake(cell)` on a bare `Ref`* was a write to a freed event. PLAUSIBLE
    by 2.10, "a `Ref` gives no right". Fix: parts of the event's token in
    `.Notify` and in `wake`, as `mutex.lock` takes parts.
H10. *The trace was not a theorem*: the event was appended at `submit`
     whatever happened; a bare `host` on an extern hid an effect by
     omission; a `Host` or a `Blocking` could sit in a mutex content or a
     cell and reach a step that had none. CONFIRMED by 3.8 (a `Host` may go
     under `At`) and 4.8 (LUS4025 bars only the `Mask`). Fix: two events per
     operation; a bare `host` on an extern is an error; never stored.
H11. *`Fair(did)` as a field of `run`'s result* was never produced by a
     server. CONFIRMED by 2.14. Fix: `turn`, one iteration, and `Fair`
     closed under `append`.
H12. *`try_cancel`, `adopt` and a cross-worker `cancel_op`* were decidable
     but left obligations unsaid. PLAUSIBLE. Fix: the three obligations of
     the loop, as rules and as the lemma.
H13. *A pure pool and the queue entry's `S: 0 Type` field*, which 4.8
     refuses in an invariant content. CONFIRMED. Fix: relax the rule for a
     `0 Type` field under `NoThread` and a depth bound, or an extern queue.

**Composition**

H14. *`StepOf(id, R, ...)` inside `Runtime`'s own field* named the record
     being defined in a parameter position, which 2.4 refuses (LUS5004);
     and `R: const` on a type former's binder is likely LUS2018. CONFIRMED.
     Fix: index by the fields before it, as `Allocator` does with `State`.
H15. *`CellAfter` at `.Wait` asked the whole cell*, so a task function could
     not lend a local across a `wait`; and `-> Type` on it counts as `1`
     (rule 2 of 1.3). CONFIRMED. Fix: lent locals are sibling fields of the
     frame; `-> tracked Type`.
H16. *No `Handle` existed outside a step and a `Handle` had no bytes*: `main`
     could not spawn the first task, a pool worker could not find its
     queue, and there is no thread-local storage. CONFIRMED. Fix: a one-word
     `1` value, given at `open`.
H17. *The `threads` instance could not implement `spawn` or `reap`*: the
     record's `spawn` took no `Host` and `reap` neither. CONFIRMED. Fix:
     both take it.
H18. *`join` drove the loop and dropped the events of the steps it ran*.
     CONFIRMED. Fix: `.Joined(mine)` over `append(ran, done)`.
H19. *A task could not carry a fact over its own trace*: nothing related its
     state to `mine`. CONFIRMED. Fix: `Inv(mine, state)` on the task.
H20. *The bare `host` clashed with 2.5*, "a bare parameter name is a field
     of that name with the parameter's type", for function types, tracked
     functions and externs. CONFIRMED. Fix: one reading everywhere, with
     the two exceptions stated.
H21. *A `did` found inside a `match` branch did not leave it* (2.6,
     LUS4023). CONFIRMED. Fix: lifted into the branch's value, as the case
     of a scrutinee that is not a variable.
H22. *A loop with an effect* failed at its exit: `done` as a state is
     abstract, so no `did` with `append(did, done0)` could be found; the
     `serve` of 2.14 and every loop with `puts` broke. CONFIRMED by 2.14 and
     by the probe. Fix: the state `ran` with `Host(append(ran, done))`, read
     implicitly for a captured `Host`, `ran` found at `self`.
H23. *`Descriptor(mode)`* broke the constructor `.Descriptor(number)` at
     three sites of `system.lus`, let a stale copy of a descriptor keep an
     old mode after `fcntl`, and made a regular file ask `Blocking`.
     CONFIRMED. Fix: the mode on the token, `Open(file, waits)`, a regular
     file `.Never`.
H24. *Scope errors*: a bare `did` in results with no parameter of that
     name, `thread` unbound in `spawn`, `R.event` cited and not a field.
     CONFIRMED. Fixed in the signatures.
H25. *`.Notify` with no expected value* could lose a wake between a check
     and a `submit` under futex semantics. PLAUSIBLE. Fix: a sticky counter.
H26. *A timer ticket that lost the race* must be collected, one wake more
     than epoll in C. PLAUSIBLE, and the same cost io_uring has in C;
     `cancel_op` completes at once on a readiness runtime.

**The compiler, read and probed**

H27. `done` is found from the type of `host` at a call with no change: the
     binders a call leaves out are unknowns of the request, and the token
     answers them (`lus_elab/src/tokens.rs`). `0 List(Event)` is LUS2018,
     the type being class `0` already; the design writes `done:
     List(Event)`. Two calls of a probe extern in a row check today.
H28. The merge of 2.6 is in `contents_that_differ` (`lus_elab/src/meets.rs`)
     and merges any argument whose binder is of type `Content`, whatever
     the former; the probe's `match` with two different effects is LUS4023
     today. The new rule, any argument the search does not choose the token
     by, is tens of lines there, and must not merge a `Ref`, a `Part` or a
     `Name`, which would fuse two tokens at different addresses.
H29. The bare `host` is a module of a few hundred lines at the exit of a
     definition and at `self`: `given_binder` copies the parameter's type
     when the signature is read, before the body exists, so `did` is a
     hidden erased field; the proof is a recursion on the index, applied by
     `cast_along`, and the kernel checks it as any `cast`. Probes: `did`
     written by hand checks where `append` unfolds, needs `append_assoc`
     where a callee's `did` is stuck, and left out is LUS2002. One open
     precedent: a proof the checker writes at `self` for a fill loop is
     LUS7001 today.
H30. The cost is quadratic in both checkers: 100 effects 0.08 s, 800
     effects 2.06 s against 0.19 s without an index, 1600 at the depth
     limit of the term store (LUS9002). Store nodes are hash-consed; the
     core conversion has no sharing shortcut where the kernel's has one;
     `zonk` re-quotes each solved `done_k`, whose solutions chain. Two
     fixes: a pointer-equality shortcut on shared arguments, and a `zonk`
     that reuses a written meta. The bare `host` keeps `n` per body.
H31. LUS4020 is fixed (bb77b143): a recursion over the `Host`, with or
     without a `Heap`, checks today. The note's earlier "fix first" was
     stale.
H32. What assumes a bare `Host`: the backend's `takes_and_gives_host` and
     the kernel's `start_of_main`, about forty lines; and the 84 sites of
     `host: Host` in `std/` and `examples/`, since "a declared former keeps
     its arguments" (1190): written `host: Host(_)`, or admitted by a rule.

**Restrictions that stay, stated**

R1. Recursion without bound across a wait: a frame per level in the heap,
    written by hand, or a fiber runtime. Rust boxes the recursive future
    [P]; Kotlin allocates a continuation per level [P].
R2. An async function that awaits itself, even to a constant depth: its
    frame type would hold itself (LUS6004 passes every key unchanged). The
    call goes through a `Ref` to a frame the program places.
R3. A Chase-Lev deque is not provable under 4.10's fence; a Michael-Scott
    or a mutex queue is.

## 7b. The fourth round: the async rules and the written-out runtime

Two readings of sections 2b and 2c as first written: one attacking the
entry-point rule, one checking every line against the grammar. The fix
is in 2b and 2c above.

J1. *The instance as an implicit key*: a key takes a closed value (2.15)
    and `inst` is made by `open` at run time, so no code is compiled "per
    instance"; and nothing made a step from an async function. CONFIRMED.
    Fix: the key is `R: const Runtime(id)`, written, exactly one; `inst`
    erased; `spawn` takes `run` as a key and `step_of(f)` is the built-in
    form.
J2. *The `Host` in scope with no name and `mine` rebound after each
    `await`*: `mine` found from the type of a fact is circular, and the
    events between two `await`s were missing from it; the proof was empty.
    CONFIRMED. Fix: `mine: List(Event), host: Host(mine)` written as in
    any function, the thread's prefix under it by the lowering.
J3. *Every `loop` or `match` with an `await` was LUS4023*: the `Mask` and
    the `Handle` change type on a pool. CONFIRMED. Fix: found states and
    branch fields, the one implicit rule, with `thread` named.
J4. *A local live across an `await` whose type names the step's thread*
    could be opened on another worker. CONFIRMED gap. Fix: refused unless
    `here` rewrites it; non-objective locals cross under `At`.
J5. *`Handle` as a `1 Type`* is never found (4.6 finds tracked values).
    CONFIRMED. Fix: `tracked Type`; the worker id lives in `State`.
J6. *No `Blocking` reached anyone*: `main` holds none today, `run` of a
    thread gets none, `.Read` carried none. CONFIRMED. Fix: `Blocking` in
    "What `main` holds", in `run`, in `spawn` as `may: Block(thread)`, in
    `.Read` as `may: May(waits)`; `open_file` gives `.Never`.
J7. *`here: Home(home, thread)` with `home` and `thread` unbound*.
    CONFIRMED. Fix: `thread` and `home` named, `here: Eq(home, thread)`.
J8. *`perform` took `rt` a step has not; no field `Suspend`*. CONFIRMED.
    Fix: `perform` over the handle; `suspend: Suspend` in the record.
J9. *`inline.spawn`'s loop changed the `Host` without a state*. CONFIRMED.
J10. *The examples did not type*: puns on erased fields, positional
     arguments to counted callees, method calls, tokens reused after an
     `await`, tokens left at `main`'s `}`, no `Heap`, `()`, private
     externs called, functions that do not exist. CONFIRMED, G1 to G8 of
     the second reading. Fix: rewritten line by line, with the real
     signatures of `read_bytes`, `sleep`, `open_file`, `listen_tcp`,
     `alloc_array` and `free_array`.
J11. *The end of an async function "as `main` leaves its `Mask`"*: the
     runtime needs the tokens back. CONFIRMED. Fix: found at each exit.
J12. A library spawning a blocking child over a generic `R` takes
     `Eq(R.Block(thread), Blocking)` as a parameter. PLAUSIBLE.
J13. No async lambdas; `await` in a lambda, in a tracked function, in a
     type; `await self`; cycles. CONFIRMED for lambdas (2.15).
J14. `Seat(D, F)`: the frame depends on the kind. CONFIRMED.
J15. `inst` fresh per `open` where the runtime has state. PLAUSIBLE.
J16. `thread` before `handle` in `StepOf`. CONFIRMED.
J17. `threads.spawn` stays the primitive. CONFIRMED.
G1. A path through a `Ref` inside a type: `at.state.ref` (2.10, LUS2011).
G2. Implicit binders left out, never positional (2.3, LUS2020).
G3. Sorts: `-> Type` where a tracked or erased type fills the field; `Step`
    and `Wake` as `* type`.
G4. A pun binds a named field only; an erased or tracked field is `name =
    pattern` or left out (2.6).
G5. A counted callee's binders are named or punned by a variable of that
    name (2.3).
G6. No methods (rationale 2.3); an instance's field is called through the
    constant, `runtime.threads.spawn(...)`, or through the key, `R.spawn(...)`.
G7. A token consumed by an `await` comes back unnamed; a tracked result
    ends the body with no value (2.5).
G8. A token that changes in a loop is a state (2.14).

## 7c. The fifth draft of the surface: a call is a call, `.spawn` is the background

What the fourth draft asked of a task, and why each was wrong. The
fixes are in 2b and 2c; the review of them is the next round.

K1. *The runtime as a key of every async function*, `R: const
    Runtime(id)`, with "exactly one". A task performs no request: it
    hands each to the driver of its frame, and the driver is whoever
    `spawn` or a plain call gave it. So the key named a thing the body
    never used, a function that held two handles had two candidates for
    a key that chose nothing, and a function that took a runtime to pass
    it on had to be "over" it. CONFIRMED. Fix: no key in the body; `R`
    is a key where a program holds a handle, an instance, a task or a
    cell, found from their types as `A` is found from a `Vec`.
K2. *`id: Name` on `Runtime` and `pub extern inline_id: Name`.* A record
    of functions needs no identity: `R` is found from `Handle(R, inst)`
    and `Seat(D, F)`, which name the record itself, and an instance has
    the name its `open` made. And a `Name` is never declared: "a new name
    comes out of the function that makes the thing it names" (ghost.lus),
    so the extern broke the one rule of names to mint a constant, the
    very thing `extern` is the trust boundary against. CONFIRMED. Fix:
    `Runtime = * type`, and `inline.open` makes its name with
    `ghost.make`, kept as its `State`, forgotten at `close`.
K3. *A call of an async function that was not a call.* `f(x)` was an
    error unless under `await` or as the `run` of a `spawn`: Rust's
    future, which runs nothing until polled, and Python's coroutine
    object. What you read is what runs, and a call runs; a reader who
    does not know `f` is async must not find it running in the
    background behind a call. CONFIRMED. Fix: `f(args)` runs `f` to its
    end wherever it stands: inside a task, as a stop of that task;
    outside, as the plain code, each request by its blocking call, with
    `Blocking` in the caller's signature. Kotlin's `suspend fun` is
    called so, and `runBlocking` is the bridge [P]; here the bridge is a
    token in the signature, which is where blocking is read.
K4. *`await` on calls and on requests alike.* The user's reading: how
    does an `await` know its runtime. It does not, and it must not: the
    request goes up. CONFIRMED as a confusion the surface caused. Fix:
    `await` is the primitive of a leaf, `await .Read(...)`, written in
    `runtime.lus` once per request kind and in a runtime of the program
    for its own; a program calls the leaves, `runtime.read(...)`, as it
    calls `system.read_bytes(...)`.
K5. *The background as a field of the record, `runtime.evented.spawn(run
    = f, at = cell, state = (args))`.* It named the kind twice, on the
    cell and on the call, and put the function last. CONFIRMED. Fix:
    `f(args).spawn(at = cell)`, a reserved form after `.`: `R` from the
    cell, the handle from the scope, the state from the call. It is the
    one postfix call of the language, and is read as Go's `go f(args)`
    with the frame and the instance explicit.
K6. *`await .Done(task)` of the same instance only*, enforced by a
    per-thread `Handle` the driver gave, which the body could not type
    without its key (K1). CONFIRMED. Fix: a task's cell has a word,
    `ended`, which the driver that ends the task wakes with `wake_event`;
    `runtime.join` is a leaf, `.Notify` on that word then `reap`, and it
    works for a task of any instance one holds a handle to, from any
    driver. A `Handle(R, inst)` names no thread: what it submits goes
    over the injection queue of its instance, lock-free as G21 says, and
    `R.Handle` is `Objective`; so it lives in a frame and is passed on as
    a value. It cannot pin a new task to the spawner's worker, since
    `ThreadId` is erased; pinning is `Home` and `here`, which 2c leaves
    out and section 2 keeps.
K7. *`.Sleep` and `.Notify` carried `may: Blocking`.* A request is
    performed by the runtime, which holds its own `Block`; a task on
    `evented` could never form a `.Notify`, and `notice` was wrong as
    written. CONFIRMED. Fix: neither carries one; `.Read` and `.Write`
    keep `may: May(waits)`, since a read on a blocking descriptor blocks
    whoever performs it, and a task on `evented` holds no `Blocking` to
    ask for one.
K8. *`Ring` held the event's `Alloc`*, so a word inside a cell could not
    be an event. CONFIRMED by K6. Fix: the `Alloc` is apart; `event`
    gives it and `close_event` takes it.
K9. *`reap`, `join`, `run`, `open`, `close`, `event` called by kind*,
    `runtime.evented.reap(...)`. Fix: one of each in `runtime.lus` over
    `R: const Runtime`, found from the wrapper types; the record's own
    are what they call.

What the research gave. Kotlin: the mark on the function, the stop
unwritten at the call, `launch` for the background, `runBlocking` to
bridge, the dispatcher from the launcher and never from the body [P:
kotlinlang.org, coroutines guide]. Zig 0.16: `Io` passed as a value as
`Allocator` is, `io.async(f, args)` hands `f` to the runtime, which may
run it at once or later, `io.concurrent` demands a second thread of
control, a plain call runs, the implementation is the value [P:
ziglang.org, "Zig's New Async I/O", 2025]; here the body takes no `io`,
since the request goes to the driver, and what is passed is a handle to
spawn with. Kotlin's `withContext` moves a body to another dispatcher
from inside; here a body moves nowhere, and a task that needs the other
runtime spawns on it through a handle. Go: `f()` runs,
`go f()` is the background, one runtime [P]. Rust: a call makes a future
that runs nothing, `.await` drives it, `block_on` bridges, `spawn` finds
its runtime in a thread-local [P]; rejected on all three, the first for
K3, the third since nothing here is found from the air. Swift: an async
call from sync code is an error and `Task { }` is the way; C#: a call
runs to the first `await` and returns a `Task`, the surprise K3 names
[P]. What is Luminus's own: the blocking bridge is a token in the
signature, the background needs a cell the program allocated, and the
runtime is found from a type and nowhere else.

## 7d. The fifth round: the redrawn surface reviewed

Two reviews of 2b and 2c as rewritten in 7c, one against the rules of
`lang.md` and `std/`, one against section 2 and the earlier rounds.
Fifty-eight findings; what was wrong, and what was done.

Of the design (L):

L1. *No path carried a request from a task to its driver.* The old step
    submitted through its `Handle`; with no handle, `Step = {Done, Wait}`
    carried nothing and `inline.spawn` never called `submit`. CONFIRMED.
    Fix: `Wait(want: Request)` up, `.Replied(want, reply)` down in
    `Wake`; `submit` and `try_claim` are the driver's, over `rt`.
L2. *`Frame(R, f)` was defined nowhere, did not unify with
    `TaskCell(T, first)`, clashed with the built-in `Frame(at)` of 2.10,
    and named a definition that may not end in a type (2.8, LUS5003).*
    CONFIRMED. Fix: `Seat(D, F)`, a built-in former whose cells are
    `TaskCell(State(f), Result(f))` to every path, with room for the
    locals when `R.suspend` is `.Stackless`; `TaskCell(S, T)` with the
    result's type depending on the state field, so `first` is content
    and not a parameter; `f` in `Seat` and `step_of` is a name, exempt
    from 2.8; `.spawn` writes the state and the bell into the cell.
L3. *`Listen` and `Ring` had private constructors*, so `inline.lus` could
    not build or end them, and exporting them would let anyone wait on a
    freed address (H9). CONFIRMED. Fix: `make_event` and `end_event` in
    `runtime.lus`.
L4. *The access to the `ended` word was lost* at `reap` and `join`, so a
    cell could never be freed. CONFIRMED. Fix: `end_event` gives it back
    as `word`.
L5. *`join` re-asked `reap` in a loop with no stop*, a busy wait the types
    forced. CONFIRMED. Fix: the driver publishes the result before it
    rings the bell; `.Notify` replies with `Fired(ev)`; `claim` takes the
    `Fired` and cannot fail; no loop.
L6. *A futex wake does not wake `epoll_wait` or `kevent`*, so a loop over
    them could not serve `.Notify` on a bare word. PLAUSIBLE, taken.
    Fix: a `Bell` of two words, the count and a waiter slot where such a
    loop leaves its wake handle, which `wake_event` rings instead.
L7. *`may: Blocking` as an argument of a task was stored in the frame*,
    which `NoThread` refuses on every runtime, and `main` lost its own.
    CONFIRMED. Fix: what a task declares of its runtime, `may`, `home`,
    `here`, its `Host`, the driver gives and takes back; the cell holds
    the rest (2b, "What the driver gives, and takes back").
L8. *`spawn` took `may: Block(thread)`*, so a task on `evented` could not
    spawn onto `threads`, which section 4's CPU offload needs.
    CONFIRMED. Fix: `Launch(thread)`, `Blocking` on `inline` and `Unit`
    elsewhere.
L9. *K6 claimed submits were routed by `thread`*, which is erased; and
    `Home` was gone from 2c's `StepOf`. CONFIRMED. Fix: K6 reworded;
    `Home` stays in section 2 and out of 2c, as 2c's first paragraph
    says.
L10. *A `Handle` was linear and could not be split*, so `main` could not
     close after a task took its handle. CONFIRMED. Fix: `share` and
     `merge` in the record and in `runtime.lus`.
L11. *The examples did not type*: `server` never reaped, `reap` of
     `ticker` racing, `hand_on` before its `Ring` came back, `wait_tick`
     undefined, `tick` over a generic `R` without J12's fact,
     `system.accept`, `variable_law`. CONFIRMED. Fix: each rewritten;
     `both` spawns `notice`, which asks nothing of its runtime.
L12. *`.spawn(` collided with `threads.spawn(` and `R.spawn(`.*
     CONFIRMED. Fix: reserved directly after the `)` of a call only.
L13. *The blocking table behind a plain call was underspecified*: a
     `.Polled` event between reads, so "the same `echo` proves the same"
     failed; `inline.submit` did no `wait_readable`; `.Connect`,
     `.Signal`, `.JoinThread` had no leaf. CONFIRMED. Fix: the driver's
     events go under the task's trace on every driver; `inline.submit`
     polls where the descriptor does not block; the leaves listed.
L14. *A call through a value of type `async function`* has a frame of
     unknown size. PLAUSIBLE. Fix: such a value is called only where it
     is a key.
L15. *One request per stop reopened F3*: no select, race or timeout in
     one task. CONFIRMED. Fix: `.Race(first, second)` and the leaf
     `runtime.race`; `runtime.cancel` named.
L16. *Inside a lambda in an async function a call is the blocking run,
     beside the same text that is a stop.* PLAUSIBLE, sound: a lambda
     holds no `Blocking` on `evented`. Stated in 2b.
L17. *`join` appended no `.Joined(did)`.* PLAUSIBLE. Fix: `reap` and
     `claim` take the `Host`.
L18. *2c's `Ticket` has no ring.* CONFIRMED, left out on purpose: named
     in 2c's first paragraph.
L19. *Section 2 contradicted the surface* at the handle's thread, the
     step's handle, the `await` field, `join` taking `Blocking`, `task
     function` and `wait`, `.Notify` on a part. CONFIRMED. Fix: the note
     at the head of section 2 says what 2c changed and what section 2
     keeps.
L20. *Sections 1, 4, 5, 7b and 10 were stale.* CONFIRMED. Fix: each
     sentence changed.

Of the language (M), the ones that changed the shape; the rest were
spellings of binders, fixed in place:

M1. *The wrappers were `tracked type` over a field that counts as `1`*,
    so a runtime's state and a handle were erased and every call through
    `R` was LUS4001. CONFIRMED. Fix: `Instance` and `Task` are plain
    `type`; `Handle` is tracked and the record's `Handle` former gives
    `tracked Type`.
M2. *`May` gave `-> Type`*, so `may` was named where `waits` is open.
    CONFIRMED. Fix: `-> tracked Type`.
M3. *`.Opened(socket, ...)` was wrong on four counts*, the mode a
    refutable match on an erased field among them. CONFIRMED. Fix:
    `Opened(waits)` carries the mode on the type; `listen_tcp` and
    `accept_connection` give `Opened(.NonBlocking)`.
M4. *`at` of the cell is a named binder* and was left out at every `reap`
    and `join`. CONFIRMED. Fix: `at = cell` written.
M5. *`system.accept`, `memory.fill`, `NoThread`, `Frame`,
    `runtime.notify`, `runtime.threads` and `runtime.evented` were used
    and not written.* CONFIRMED. Fix: `accept_connection`; `fill` added
    to memory.lus as a declaration; `NoThread` declared in
    invariant.lus; the leaves written; `threads` and `evented` are the
    two instances section 2 describes and 2c does not write.
M6. *`wait_event` and `wake_event` were not `pub`*; `inline.lus` imported
    no `ghost`; two.lus imported no `Event` or `Blocking`. CONFIRMED.
    Fixed.
M7. *The lemmas of the proof example were called by name* where every
    binder occurs under a defined function and is positional (2.3).
    CONFIRMED. Fix: positional, with `_` for the index.
M8. *`close_event` had no binder that named `R`*, so a wrapper over it
    could not find it. CONFIRMED. Fix: it takes the handle.
M9. *`Reply` took a `Request` apart with bare names on implicit and
    tracked fields*; `(fresh = fresh, result)` was out of order; `.Write`
    replied `Unit` where `write_bytes` gives `Wrote(count)`; `.Notify`
    replied a constructor where a tuple is expected; `turn` punned a
    found field. CONFIRMED. Fixed in place.
M10. *`Joined(did: List(Event))` inside `Event`* needs `Self` (2.4).
     PLAUSIBLE. Fixed.

What the review confirmed sound: a type taking `R: Runtime` as a
parameter and a field of type `R.Handle(inst)`, as `Vec` takes `A`; `R`
found from a found `on: Handle(R, inst)` (2.3, 4.6), failing only where
two handles answer, which the program then writes; a constructor on a
found binder, `ring = .Ring`; `at.ended.ref` as an address; the token
bindings `.Instance(inner = state) = rt`; the record held in the program
as LUS2018, and a top-level `inline: Runtime` as a value form; the loop
exits that give a result tuple of tracked fields. The research held,
with two words changed: Kotlin's `withContext`, Zig's `io.concurrent`.

Not done, and open: `threads.lus` and `evented.lus` are not written
out, so J17's "`runtime.threads` over `threads.spawn`" is a claim; the
`Bell`'s waiter slot has no lemma yet; `runtime.cancel` and
`runtime.race` on a ring are section 2's `cancel` and two tickets, not
written in 2c; `.seat`, `Seated`, the combinators and the `Wait` of several
requests are stated in 2b and not yet written in 2c, whose `Step` hands
up one request; and this text, 2b and 2c as they now stand, has been
reviewed once, by the two reviews above, and not again after the fixes.

## 7e. The sixth draft of the surface: a future that is a value, a sort for the functions

What the conversation after 7d settled, each with its reason.

N1. *The call that runs* (7c) needed a postfix form for each thing done
    to a call: `.spawn(`, `.seat(`, and one more per combinator. With
    the call building a value, every one of those is a plain function
    of the library taking the value. CONFIRMED by writing both. Fix:
    `f(args)` builds `Future(f)`; `await` is the one stop.
N2. *A future that is a value can be dropped*, Rust's warning. Fix: the
    record carries `Pending(F)`, a token only `await`, `spawn` and
    `seat` consume, so the drop is LUS4001.
N3. *A library function over "any async function" had no type to write
    for its key*: 7d proposed an uncurried view of every async
    function's type, a rule about tuples. Fix: `Async` is a sort, as
    `Type` is, with four built-in projections, `State`, `Result`,
    `Future`, `step_of`. That is the trait `Future` of Rust with no
    instances to write, since leaves are requests and combinators are
    async functions. The uncurried rule is withdrawn.
N4. *Why `await` is not a function*: it makes the callee's frame a field
    of the caller's and a stop of the caller's machine, which no
    function can do to its caller; it is control, as `loop` and `self`.
    A library `finish` was tried and regresses: it is async itself.
    Outside an async function there is no `await`, and `block_on` is
    the plain function.
N5. *Hand-written steps as the low-level form were considered and
    measured*: `echo` as a step is three times its async body plus a
    state type and a fact `Asked(state, got)` that refutes the replies
    that cannot come. Same proof, three times the text. Decided: the
    sugar stays, implemented after the ABI, which it erases to.
N6. *`Blocking` had the criterion "may never act" without its edge
    cases.* Fix: three notions named, "may not end" (2.8), `Exited`,
    and `Blocking` as "waits on another agent"; latency excluded on
    purpose; `sleep` loses the token; `wait_readable` asks it by its
    timeout; the list in 2b.
N7. *`Runtime` as a name* says a language runtime, which this language
    has none of. Researched: Tokio's "driver" is the part that waits
    on the OS and wakes tasks, "scheduler" the part that runs them,
    "runtime" both; Asio's `io_context` is both and its "executor" is
    the cheap handle to it; libuv and asyncio say "loop", Go and
    Erlang "scheduler", Swift "executor", Kotlin "dispatcher", Zig
    "Io" [P]. Decided: `Driver`, the word the note used for the role
    from the first round, and the record drives steps.
N8. *The allocator's `id`* is a convention forced by an extern token,
    and the comment in `memory.lus` promises a program's own identity
    that nothing can make. Decided: the allocator takes the driver's
    shape, a token former on the record, in a round of its own (2b,
    section 10).
N9. *Waiting on N children* had no shape. Fix: `Group(D, inst, k)`, a
    linear chain, and `Seats(F, k)` for the intra-task form; the
    examples `fetch_all` and `fetch_all_here` in 2b. Research: Trio's
    nursery, Kotlin's scope, Swift's `TaskGroup`, Rust's `JoinSet` and
    `FuturesUnordered`, and the scoped-task trilemma, which linearity
    dissolves here [P].
N10. *One request per stop* (L15) stays in `Step`, and several at once
     are `.Any(wants)`, `.Resume(rest)` and `Later`: the driver keeps
     the rest as tickets, section 2's `wait_op` from the task's side.
     `inline` performs the head and keeps the tail.

Open after this draft, before 7f: the bodies of `spawn`, `block_on`,
the group and seat functions and the combinators are declarations in
2c, loops of the shape `inline.spawn` shows; the fact that `.Any`'s
reply is to the `which`-th of `wants` is not stated in its type.

## 7f. The sixth round: the future as a value, reviewed

Two reviews of 2b and 2c as rewritten in 7e: twenty findings of the
design, thirty-one of the language. The ones that changed the shape,
and what was done; the rest were spellings, fixed in place.

P1. *`Task` did not carry `first`*, so `reap`, `claim` and `join` gave an
    access at any address a caller named: H1 open again. CONFIRMED.
    Fix: `Task(D, inst, first, at)`, `Running(inst, first, at)`, `first:
    0 S` everywhere, set at the spawn.
P2. *The combinators and `block_on` gave the child's result at `0`*,
    its tokens lost, since no cell named the state. CONFIRMED. Fix:
    `Future(F, first)` indexed by the state it holds, and results by
    value as `Output(F)(first)`; `Result(F)` renamed, since the
    prelude's `Result(T, E)` is on every signature.
P3. *An outstanding request could not be dropped, and a cancelled stop
    had no outcome*, so `first` and `timeout` could not be written and
    a cancelled child could not get its tokens back. CONFIRMED. Fix:
    `.Cancel(rest)`; every reply a `Result` whose error is `Stopped`,
    `.Failed` or `.Cancelled`; `Wake.Cancelled` gone; `first` and
    `timeout` drive the loser to its end under cancel and give its
    result too.
P4. *`Step` and `Wake` were `* type` over a `Request` with tokens*
    (LUS2018), and the request was used twice, in `submit` and in
    `Replied`. CONFIRMED. Fix: plain `type`; `want: 0 Request` beside
    the reply; `inline` performs through `perform` and hands the erased
    request down.
P5. *`may: May(waits)` inside a request* could not come back down
    through the step, put a `Blocking` in a state, and gave `inline` two
    that answer. CONFIRMED. Fix: a request is never on a `.Blocking`
    descriptor, `free: Free(waits)`; a blocking read is the plain call
    with the task's own `may`.
P6. *The trace index of a future was fixed twice*: a binder naming
    `done` sat in the state, built at one index and awaited at another,
    and the leaves gave `append(_, done)`, so the proof example could
    not check. CONFIRMED. Fix: a binder whose type names `done`,
    `thread` or `home` is given at the stop; each leaf gives its event,
    `.Cons(EventOf(want, reply), done)`; the driver's own events go to
    its trace.
P7. *A tracked `Handle` had no bytes* (H16 again). CONFIRMED. Fix: a
    handle is a value, the instance's address and a tracked right,
    written at every call.
P8. *A combinator over `F: Async` could not give a child what it asks of
    its driver*, and `inline`'s `suspend = .Blocking` left no room for
    locals in a seat. CONFIRMED. Fix: `Needs(F)`, the fifth projection;
    `Plain(F)` asked by every combinator and `seat`; `gives: Eq(Needs(F),
    D.Block(thread))` at `spawn`; `suspend` gone, every frame a state
    machine, `Seat(F)` with no driver in it.
P9. *Groups and seats lost the cells, the results and the accesses*,
    `join_next` chose an `F` at run time, and `fetch_all` claimed an
    access it could not have. CONFIRMED. Fix: `Group(D, inst, F, k)`
    of one `F`; `join_next` gives the cell, its `first`, the result by
    value and the access `.Uninit` again; `fetch_all` as two loops.
P10. *`NoThread(State(F))` was asked nowhere.* CONFIRMED. Fix: asked at
     `spawn`, `spawn_into`, `seat` and `block_on`; J4 applied to locals.
P11. *An async function with a key had no `State` or `Seat` that named
     it.* CONFIRMED. Fix: `F` is a name with its keys applied,
     `Seat(serve(D = driver.evented))`; keys are in no state.
P12. *`Later` had a private constructor, named no instance, and
     `inline`'s `.Any` blocked on its head.* CONFIRMED. Fix: `later`
     and `kept` of `driver.lus`; a `Later` is never stored and never in
     a result, as a `Mask`, so it stays with its task on its instance;
     under `inline` a race is stated to be sequential, as Zig's
     blocking `Io` refuses `asyncConcurrent`.
P13. *Lists of requests erased their tokens* (`List` is a `0 type`), and
     a `tracked List` has no tag to match on. CONFIRMED. Fix: `Wants`, a
     tracked chain indexed by the erased list, matched by its index, as
     `Holds` of chain.lus.
P14. *`Block` and `Launch` gave `-> Type`* (M2 again). CONFIRMED. Fixed.
P15. *The examples did not type*: `.made` off a `Result(.., Exited)`,
     the error branch taking the wrong tuple apart, a future passed by
     position, two handles answering at `serve(listener)`, `block_on`'s
     result dropped, `system.stdin`, `Either`, `succ`, `Ready`, imports,
     `main` twice, `fetch` undefined, `one_event` before its definition.
     CONFIRMED. Each rewritten; `spawn` returns no `Exited`.
P16. *The `Blocking` criterion against `std/`*: `open_file` cannot know
     a path is a regular file from its flags; `new_socket` sets no
     `O_NONBLOCK` and `accept` does not inherit it; `Accepted.peer` was
     dropped; `write_bytes` and the polls had no new signature; "a CAS
     loop does not" contradicted `mutex.lock`. CONFIRMED. Fix: `fstat`
     in `open_file`, `O_NONBLOCK` and `accept4` in the changed block,
     `Accepted(waits)` with its peer, the signatures added, `mutex.lock`
     explained by its futex wait, F4 narrowed in words.
P17. *A `Bell` in effects.lus and `inline` in driver.lus were module
     cycles.* CONFIRMED. Fix: `Bell` lives in effects.lus; nothing in
     driver.lus names `inline`.
P18. *The claim "leaked by name" had no leak to name*: 4.2 leaks `Alloc`
     only. CONFIRMED. Fix: the stronger claim, a `Task` or a `Group`
     cannot be leaked at all.
P19. *Stale text* in sections 1, 2, 4, 5, 10 and the table: fixed in
     place. `FuturesUnordered` allocates a node per future, `JoinSet` is
     not a nursery, Swift's `waitForAll` is implicit: said.
P20. *Rules of `await` no longer stated*: `await self`, a cycle through a
     `Future` parameter, a lambda, a tracked function, two awaits in two
     branches. PLAUSIBLE, taken: one paragraph in 2b.

Open after this round: the bodies of `spawn`, `block_on`, the group
and seat functions, the combinators and `cancelled` are declarations
in 2c; `.Any`'s reply does not state in its type that `want` is the
`which`-th of `wants`; `Needs(F)` as a tuple compared by `Eq` to
`D.Block(thread)` is a shape, not a checked rule; `cell.result` and
the mending of a cell's three accesses into one lean on 2.10 for
records, which names field addresses and not field accesses; and this
text has not been reviewed since the fixes.

## 7g. After the sixth round: no sort, a record; and the plan to test

Three decisions from the conversation after 7f, and the plan.

Q1. *The sort `Async` is withdrawn.* What 2b asked of it, five built-in
    projections of a key, the language already has as projections of
    a const record, `A.State` of `vec.lus`. So `async function` is a
    form of definition, as `tracked function` is, whose result is a
    constant of type `Machine`:

    ```
    Machine = * type {
        Machine(State: Type, Needs: tracked Type, Output: function (state: State) -> Type, Cell: Type,
                step: function (Block: function (thread: ThreadId) -> tracked Type) -> StepOf(Block, State, Output)),
    };
    Future = type (F: Machine, first: 0 F.State) { Future(state: F.State, pending: Pending(F)) };
    ```

    `echo: Machine` is filled by the compiler from the definition; a
    generic function writes `F: const Machine, fut: Future(F, first),
    at: Ref(F.Cell)`; the body of `echo` is checked as any body. A
    `Machine` is a key or nothing (LUS2018), as `malloc` is: a run-time
    choice is a `match` over const names or a sum type of futures. What
    stays built in: the mark, `await`, `Pending(F)`, and the filling of
    the record. No reflection over definitions is needed: no generic
    code looks inside an `F.State`; it moves it, as `A.State` is moved.
    2b and 2c still say `Async`; they are read with this substitution
    until the next rewrite, which waits on the checker.
Q2. *Where a future lives, with sizes.* The definition: no bytes, code
    in the text segment. The future: `size_of(F.State)`, the arguments
    only, on the stack or wherever the program puts a tuple. The cell:
    `F.Cell`, state plus result slot plus bell plus the locals that live
    across an `await` and the mark of where it stopped, placed by the
    program, as a field of the awaiting parent's cell, on the heap, in
    static memory or on the stack, and never moved. The task: one
    pointer and a `Listen`. The result: `F.Output(first)`, by value.
Q3. *The `_` of a trace is not inference.* The `did` the checker solves
    inside a body is not part of the function's type, as 2.8 says of an
    inferred fuel. A function type with `_` in the index converts with
    `_` there, and is accepted where a some-type is expected; a function
    whose signature writes the exact index is accepted where `_` is
    expected, with `did` solved by the finder's step; a function signed
    `_` is refused where an exact index is expected, on the first day,
    so a change of its body can never change what a caller sees. After
    a `match`, the index is the rule of 2.6 for accesses with different
    contents, extended to the `Host`. What a caller may expect lives in
    a signature, the callee's or a parameter's function type, and
    nowhere else.

The plan, in four stages, each with what kills it:

0. The trace in the compiler: `Host(done)`, the finder's step with its
   proof in the kernel, the merge after `match`, loops, `main`'s type,
   the rule Q3. Killed by: the kernel not checking the finder's proof,
   or the quadratic cost (H30) on a real program. Running in the
   worktree `trace`, branch `research/trace`.
1. The low-level layer as library, no new syntax: `system.lus` with
   `Open(waits)`, `Blocking`, `Stopped`; `driver.lus`; `inline`; a
   hand-written step; a program that spawns it under `inline`. Killed
   by: the record not being writable as `Allocator` is, or the loop of
   `inline` not typing. Running in the worktree `driver`, branch
   `research/driver`.
2. `Machine` and `await` in the compiler, tested by lowering the same
   step and compiling it against the same `inline`. Killed by: the
   order of elaboration not giving `F.State` before the body, or the
   layout of lent locals not closing. If killed, stage 1 stands as the
   low-level form.
3. `threads` over `threads.spawn`, `two.lus`, then `evented` over epoll
   with its externs and lemmas. Killed by nothing of the design.

Nothing leaves the scratchpad until the checker says yes; no commit
until asked. The names `Task`, `Output`, `Seat`, `Group` and the
record's fields are provisional and are the user's to choose.

## 8. Verified against the language and the compiler

Every claim of rounds two and three about `lang.md`, `std/` and the
compiler was read again before it was kept. What held: the whole access of
a local at its `}` (2.6, 2.10); the merge after a `match` written for "an
access with different contents" only (2.6); `NoMask` as "mentions no `Mask`
or `Opened`" (4.8); "may not end" as a property of definitions, found by
mention (2.8); the sentence of 2.15 on function types with key binders;
"marks are inferred nowhere" (1.2); positivity of a record's fields (2.4,
LUS5004); a key's value closed (2.15); nobody builds a `ThreadId` or a
`Name` (4.8, 4.9); an invariant content "at the lowest level, no field of
it is a type" (4.8); a `Mask` never stored (LUS4025); a `Host` among the
tokens that are not objective, so allowed under `At` (3.8, 4.10);
`fence(.Sequential)` as acquire plus release (4.10); `mutex.lus` asking no
`Objective(P)`; `append` unfolding on its first argument, and `append_nil`
and `append_assoc` in the prelude; `Runs(.Local(owner), thread)` as
`Eq(owner, thread)` (`invariant.lus`); the CAS loop of `arc.clone`
(`arc.lus:878`) and the loops of `lock` and `flag.wait`; `Acc` of the
prelude taking a function to `0 Type` as a parameter; a `0` binder of a
type of class `1` (`held: 0 Vec(T = T)`, 1.1); the constructor
`.Descriptor(number)` at `system.lus` 274 and 870; and in the compiler
H27 to H32, each at its file.

What was suspected of the language and is not a flaw: `threads.spawn`
without a token, sound by rule 6 of 1.3; a `Device` per core, harmless
since a `Device` carries no fact; "may not end" not passing through a
function value, by design, and relevant only to a rule this note dropped;
LUS4020, already fixed.

What the design asks the language to change, each a rule of `lang.md`:
the merge of 2.6 extended from an access to any index the search does not
choose a token by, with a `did` of a branch lifted into its value;
`NoMask` widened to `NoThread`, asked wherever `NoMask` is and of a
thread's and a task's result; LUS4025 widened from the `Mask` to `Host`,
`Blocking` and `Opened`; the finder's step for `append(_, done)` in a
result and for a `0` state `ran` at `self`, a decision as those of 3.1,
and no change to the bare entry of 2.5; the 84 sites of `host: Host`
written `done: List(Event), host: Host(done)` with `Host(append(_, done))`
in the result, and every extern with its event; `Open(file,
waits)` in `system.lus`; and one relaxation of 4.8, a `0 Type` field in an
invariant content under `NoThread` and a depth bound, for a pool in pure
Luminus.

## 9. What is proved, and what is assumed

- **The world.** That the kernel completes a read, that the peer answers,
  that the operating system schedules the thread. No system read proves
  this; it is the premise of each extern's lemma. Iris proves liveness
  only by fair refinement (Trillium, Fairis, Lawyer) and says the plain
  weakest precondition cannot [P]; IronSync, Pulse, Abstract I/O
  Specification and Hazel are partial correctness [P].
- **The runtime's own code, which is checked Luminus.** `Fair`, given by
  every `turn` and carried by `run` as a loop invariant, so it holds at
  every iteration boundary of a server that never returns: for `evented`,
  that every completion is followed by its resume before the next poll,
  given that each step returns; that a cancel is delivered at the next
  wake; the three obligations of the loop. IronFleet proves its liveness by
  the same structure, a loop of handlers that end [P]; here the premise is
  explicit and per instance, and a step that may not end is not refused,
  since `arc.clone` is one. A kernel runtime's queue, ring and completion
  are externs with the lemma of section 2; a pure runtime has none.
- **A program's protocol.** Deadlock between two tasks over channels is a
  property of that program's protocol. Session types get it from an acyclic
  structure [P]; a program that wants it states its protocol as a type, with
  the trace and `.Local` invariants, as `Control.ST` does [P].

## 10. What changes where

- `lang.md` 4.2: the index of `Host`, `.Cons`, the hole in
  `Host(append(_, done))`, `main`'s type, `Blocking` and its criterion,
  never stored, `NoThread`; 2.6: the merge rule; 2.14: the two states of a
  loop with effects, and the `serve` example; 3.1: the finder's step; 4.8: LUS4025
  widened, `NoThread`, the `0 Type` field; the thread section: `Host`
  polymorphic in `run`, `.Spawned`, `.Joined`, `NoThread` of `R(state)`; a
  section for tasks: `TaskCell` and the handle, the step and its ABI,
  `Wake`, tickets and the ghost map, `.Notify`, cancel as a request and
  `try_cancel`, `turn` and `Fair`, the obligations of the loop, no runtime
  as a value; 1.3 and 2.3: the `async` mark, a call of an async function
  as a value `Future(F, first)`, `await` as control with two rules,
  `Pending(F)` as the token a dropped future leaves, what the driver
  gives and takes back, `block_on` with `Blocking` (2b); 1.2 and 2.1:
  the sort `Async` and its five projections, the two words; 2.8: `F` in
  `Seat(F)` and `step_of(F)` exempt; 2.10: `Seat` beside
  `Frame(at)`; 1.1: `Pending(F)` as the token a dropped future leaves.
  `rationale.md` in the same places, with `snoc`, a global
  trace, cancel by drop, a hidden stack switch, a `Host` in a state, a step
  that must end, a vtable runtime, `Fair` as a rule, an event at request
  time only, `Descriptor(mode)`, the runtime as a key of every task, a
  call that makes a frame and runs nothing, and a handle given by the
  driver as rejected (7c).
- `effects.lus`: `Event`, `Host(done)`, `Blocking`. `system.lus`: each call
  gives its event, `Open(file, waits)`, `May`, `set_nonblocking`, and
  `Blocking` on the list. `threads.lus`: `spawn` and `join` take the
  `Host`; `join` takes `Blocking`; `NoThread` of `R(state)`. `mutex.lus`:
  `lock` takes `Blocking`. `runtime.lus`: the record, `TaskCell`, `Wake`,
  `Step`, `StepOf`, `CellAfter`, the wrappers `Instance`, `Handle`, `Task`,
  the generic `open`, `close`, `run`, `reap`, `event`, `close_event`, the
  leaves `read`, `write`, `accept`, `sleep`, `notify`, `join`, `threads`,
  `evented`, `inline`, `Bell`, `make_event`, `end_event`, the lemmas of
  `wait_event` and `wake_event`, `Future`, `Group`, `Seats`, the
  combinators, `block_on`; the module is `driver.lus`. `invariant.lus`:
  `NoThread`. `ghost.lus`: the map from `(ring, n)` to the request.
- `model/`: `Host(done)` is `trace(done)`; per extern "event appended if
  and only if effect performed"; the lemma of each extern of a kernel
  runtime: the handoff of the queue, a fresh id per submission, one final
  completion, read at acquire, `FEAT_NODROP`, one consumer, no double
  delivery, no double resume.
- Compiler: the merge rule in `meets.rs`; the finder's step for the hole
  of a result and the `ran` of a loop, with the proof from `append_nil`,
  `append_assoc` and a `match` per `match`, checked by the kernel; the sharing shortcut in the core
  conversion and the `zonk` reuse, measured by `bench.sh` and the probe of
  H30; `takes_and_gives_host` and `start_of_main`; the LUS4018 message for
  a token that is no access; then the sort `Async`, the `async` mark,
  the call that builds a `Future`, `await`, `Seat(F)` and `step_of(F)`,
  and the lowering to a step with lent locals as sibling fields. `compiler.md` 396
  says the store is not hash-consed, and it is.
- `concurrency.md` section 5 and 10.3: no vtable at run time.
- `memory.lus`, another round: the comment on `Region` promises a
  program's own allocator identity that nothing can make; a program's
  allocator wants its token beside its record, as a runtime's are (2b,
  "whether the allocator is wrong").

## 11. Sources

Rust: [RFD 400](https://rfd.shared.oxide.computer/rfd/400),
[RFD 609](https://rfd.shared.oxide.computer/rfd/609),
[AsyncDrop tracking](https://github.com/rust-lang/rust/issues/126482),
[2026 roadmap](https://goals.rust-lang.org/2026/roadmap-just-add-async.html),
[move trait goal](https://github.com/rust-lang/rust-project-goals/blob/main/src/2026/move-trait.md),
[boats: asynchronous clean-up](https://without.boats/blog/asynchronous-clean-up/),
[boats: changing the rules](https://without.boats/blog/changing-the-rules-of-rust/),
[boats: pinned places](https://without.boats/blog/pinned-places/),
[boats: io-uring](https://without.boats/blog/io-uring/),
[Mandry: scoped tasks](https://tmandry.gitlab.io/blog/posts/2023-03-01-scoped-tasks/),
[std::pin](https://doc.rust-lang.org/std/pin/index.html),
[RUSTSEC-2020-0021](https://rustsec.org/advisories/RUSTSEC-2020-0021.html),
[RUSTSEC-2023-0005](https://rustsec.org/advisories/RUSTSEC-2023-0005.html),
[PinChecker](https://arxiv.org/html/2504.14500v2),
[rust#153438](https://github.com/rust-lang/rust/issues/153438),
[tonbo: async Rust is not safe with io_uring](https://tonbo.io/blog/async-rust-is-not-safe-with-io-uring),
[tokio-uring](https://github.com/tokio-rs/tokio-uring),
[monoio](https://github.com/bytedance/monoio),
[tokio::spawn](https://docs.rs/tokio/latest/tokio/task/fn.spawn.html),
[spawn_blocking](https://docs.rs/tokio/latest/tokio/task/fn.spawn_blocking.html),
[Ryhl: what is blocking](https://ryhl.io/blog/async-what-is-blocking/),
[corrode: async](https://corrode.dev/blog/async/),
[Waker](https://doc.rust-lang.org/std/task/struct.Waker.html),
[async-trait](https://docs.rs/async-trait/latest/async_trait/),
[Wuyts: effect system](https://blog.yoshuawuyts.com/extending-rusts-effect-system/),
[effects initiative](https://github.com/rust-lang/effects-initiative),
[rust#62958](https://github.com/rust-lang/rust/issues/62958),
[Swatinem: future size](https://swatinem.de/blog/future-size/),
[Embassy book](https://embassy.dev/book/),
[Embedonomicon: DMA](https://docs.rust-embedded.org/embedonomicon/dma.html),
[embedded-dma](https://docs.rs/embedded-dma/latest/embedded_dma/trait.WriteBuffer.html),
[tokio scheduler](https://tokio.rs/blog/2019-10-scheduler),
[tokio runtime shutdown](https://docs.rs/tokio/latest/tokio/runtime/struct.Runtime.html),
[Mio Poll](https://docs.rs/mio/latest/mio/struct.Poll.html).

Zig, Kotlin, Swift, Go, Trio, sans-I/O:
[Zig 0.16 release notes](https://ziglang.org/download/0.16.0/release-notes.html),
[Io.zig](https://codeberg.org/ziglang/zig/raw/branch/master/lib/std/Io.zig),
[Kristoff: new async I/O](https://kristoff.it/blog/zig-new-async-io/),
[LWN](https://lwn.net/Articles/1046084),
[matklad: Io.Threaded](https://matklad.github.io/2026/08/06/neat-io-threaded.html),
[lalinsky](https://lalinsky.com/2026/05/11/async-io-in-zig-016-today.html),
[ziggit: devirtualization](https://ziggit.dev/t/the-limits-of-devirtualization/14015),
[Marionette](https://github.com/sb2bg/marionette),
[Kotlin KEEP](https://github.com/Kotlin/KEEP/blob/master/proposals/coroutines.md),
[runBlocking](https://kotlinlang.org/api/kotlinx.coroutines/kotlinx-coroutines-core/kotlinx.coroutines/run-blocking.html),
[SE-0304](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0304-structured-concurrency.md),
[SE-0306](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0306-actors.md),
[SE-0414](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0414-region-based-isolation.md),
[Go context](https://go.dev/blog/context),
[Go race detector](https://go.dev/doc/articles/race_detector),
[Go stacks](https://blog.cloudflare.com/how-stacks-are-handled-in-go),
[Smith: structured concurrency](https://vorpus.org/blog/notes-on-structured-concurrency-or-go-statement-considered-harmful/),
[Trio core](https://trio.readthedocs.io/en/stable/reference-core.html),
[sans-io](https://sans-io.readthedocs.io/),
[fasterthanlime: sans-io](https://fasterthanli.me/articles/the-case-for-sans-io),
[Firezone: sans-io](https://www.firezone.dev/blog/sans-io).

Operating systems and targets:
[io_uring(7)](https://man7.org/linux/man-pages/man7/io_uring.7.html),
[io_uring_cancelation(7)](https://man7.org/linux/man-pages/man7/io_uring_cancelation.7.html),
[io_uring_prep_cancel(3)](https://man7.org/linux/man-pages/man3/io_uring_prep_cancel.3.html),
[io_uring_setup(2)](https://man7.org/linux/man-pages/man2/io_uring_setup.2.html),
[io_uring_register(2)](https://man7.org/linux/man-pages/man2/io_uring_register.2.html),
[registered buffers](https://man7.org/linux/man-pages/man7/io_uring_registered_buffers.7.html),
[multishot accept](https://man7.org/linux/man-pages/man3/io_uring_prep_multishot_accept.3.html),
[multishot recv](https://man7.org/linux/man-pages/man3/io_uring_prep_recv_multishot.3.html),
[epoll(7)](https://man7.org/linux/man-pages/man7/epoll.7.html),
[epoll_ctl(2)](https://man7.org/linux/man-pages/man2/epoll_ctl.2.html),
[signal(7)](https://man7.org/linux/man-pages/man7/signal.7.html),
[write(2)](https://man7.org/linux/man-pages/man2/write.2.html),
[signalfd(2)](https://man7.org/linux/man-pages/man2/signalfd.2.html),
[timerfd_create(2)](https://man7.org/linux/man-pages/man2/timerfd_create.2.html),
[pidfd_open(2)](https://man7.org/linux/man-pages/man2/pidfd_open.2.html),
[kqueue(2) FreeBSD](https://man.freebsd.org/cgi/man.cgi?query=kqueue&sektion=2),
[xnu event.h](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/sys/event.h),
[libuv design](https://docs.libuv.org/en/v1.x/design.html),
[tokio AsyncFd](https://docs.rs/tokio/latest/tokio/io/unix/struct.AsyncFd.html),
[CancelIoEx](https://learn.microsoft.com/en-us/windows/win32/fileio/cancelioex-func),
[IOCP](https://learn.microsoft.com/en-us/windows/win32/fileio/i-o-completion-ports),
[ioringapi](https://learn.microsoft.com/en-us/windows/win32/api/ioringapi/),
[component model concurrency](https://github.com/WebAssembly/component-model/blob/main/design/mvp/Concurrency.md),
[WASI 0.3](https://bytecodealliance.org/articles/WASI-0.3),
[Asyncify](https://kripken.github.io/blog/wasm/2019/07/16/asyncify.html),
[stack switching](https://github.com/WebAssembly/stack-switching/blob/main/proposals/stack-switching/Explainer.md),
[kernel.io_uring_disabled](https://docs.kernel.org/admin-guide/sysctl/kernel.html),
[seastar](https://seastar.io/shared-nothing/).

Typed and verified systems:
[Hazel](https://dl.acm.org/doi/pdf/10.1145/3434314),
[de Vilhena thesis](https://devilhena-paulo.github.io/thesis/de-vilhena-thesis.pdf),
[Affect](https://iris-project.org/pdfs/2025-popl-affect.pdf),
[Soundly Handling Linearity](https://par.nsf.gov/servlets/purl/10493965),
[OCaml 5 effects](https://ocaml.org/manual/5.3/effects.html),
[WasmFX](https://arxiv.org/abs/2308.08347),
[Idris ST](https://docs.idris-lang.org/en/latest/st/state.html),
[Ferrite](https://arxiv.org/abs/2009.13619),
[Rumpsteak](https://arxiv.org/abs/2112.12693),
[Separating Sessions Smoothly](https://arxiv.org/abs/2105.08996),
[Verus](https://arxiv.org/abs/2303.05491),
[Verus async PR](https://github.com/verus-lang/verus/pull/3234),
[IronSync](https://par.nsf.gov/servlets/purl/10379023),
[IronFleet](https://6826.csail.mit.edu/2019/papers/ironfleet.pdf),
[PulseCore](http://www.normalesup.org/~ramanana/research/pulsecore/paper.pdf),
[Trillium](https://arxiv.org/abs/2109.07863),
[Fairneris](https://cpv.au.dk/pdfs/2024-fairneris.pdf),
[Lawyer](https://iris-project.org/pdfs/2026-oopsla-lawyer.pdf),
[Iron](https://iris-project.org/pdfs/2019-popl-iron-final.pdf),
[CQS](https://arxiv.org/abs/2111.12682),
[Theorems for Free](https://cs.au.dk/~birke/papers/free-theorems-sep-logic.pdf),
[Abstract I/O Specification](https://arxiv.org/abs/1901.10541),
[FCSL histories](https://arxiv.org/abs/1410.0306),
[Capturing Types](https://se.cs.uni-tuebingen.de/publications/boruch2023capturing.pdf),
[Gears book](https://blog.nkagami.me/gears-book/),
[Austral spec](https://austral-lang.org/spec/spec.html),
[System C](https://plg.uwaterloo.ca/~e45lee/publication/boxes/boxes.pdf),
[Wuyts: async cancellation](https://blog.yoshuawuyts.com/async-cancellation-1/),
[Holk: perspectives on async cancellation](https://blog.theincredibleholk.org/blog/2022/03/25/perspectives-on-async-cancellation/).
