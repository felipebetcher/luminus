# Host: the root capability, and what opens from it

Depends on `lends.md` (`ref` and `mut`, lends the caller keeps), `extern.md`
(a declared type with no size), `traits.md` (`Allocator` with a `State`
type, `Heap` the state of `allocator.malloc`) and `labels.md` (a `0`
binder of a runtime callee is left out and found). The other files of the
round wrote `World` and `world`; they now write `Host` and `host`, and
nothing else in them changes.

## Decision

- `World` is renamed `Host`. It is `extern Host: 1 Type` in
  `effects.lus`, a token with no size, as today.
- `Host` is the root capability: the right to do anything observable, and
  what every other capability opens from. `main` receives it lent and
  returns nothing: `main = function (host: ref Host)`.
- An effect is a function whose signature takes a capability. A function
  whose signature takes none is one the checker may evaluate
  (`const.md` K8). Which capability an effect takes is the library's
  choice: the root, `puts(ref host, text)`, or one opened from it,
  `push(mut heap, ...)`.
- Order is textual order (2.7). A capability is lent and gives nothing
  back, so nothing is threaded, and "sequencing comes from the data
  dependency" goes.
- `Heap` is the `State` of `allocator.malloc` (`traits.md` T5), opened
  from the root: `heap = open_heap(ref host);`. Another allocator's state
  opens from what it is built on, a pool from a `Heap`.
- A thread is given a `Host` of its own by the extern that starts it, and
  the handle of a thread is `1`. A runtime that runs tasks is a trait with
  a `State`, as `Allocator` is, and its default instance's state opens
  from the root as `Heap` does.

## Why

**What the token does.** It marks the stage: an extern that takes a
capability never reduces (`const.md` K8), and a signature with none is
pure. The hole of 4.2, a resource made from nothing, is closed by
`marks.md` R1 now: a `Vec` is `1` by its type, so `v = new(cap)` used
twice fails with or without a token. What the token no longer does is
carry state from line to line: `puts(ref host, "a"); puts(ref host,
"b");` are ordered by 2.7, the only sequencing construct, and the two
lines of `effects.lus` on the data dependency say "capability" instead.

**The name.** `World` is Clean's uniqueness world and GHC's
`State# RealWorld`. To a reader who does not come from there, `main =
function (world: ref World)` reads as a game, and "a heap opened from the
world" explains nothing. What the thing is: the environment that hosts
the program, which gives it memory, I/O, threads, time and the way out.
`Host` is the word WebAssembly and bare-metal targets use for exactly
that, "host functions", "host environment", and it reads in every use:
`puts(ref host, text)`, `heap = open_heap(ref host)`, `spawn(ref host, ...)`,
`exit(ref host, 1)`.

`Io` was tried, after Zig 0.16, where an `Io` value is passed to every
function that does I/O. It names one branch, not the root: under it
`open_heap(ref io)` reads as "memory from I/O", and the way out is to make
`Heap` a sibling of `Io` in `main`, as Zig does with `Allocator`. Then
`main` grows with every capability, or memory is the one exception. The
root has a name of its own, and the branches open from it. `Process`,
`Os`, `System`, `Env`: `Os` is false on a target with no system, `Env`
means the environment variables, `System` and `Process` read worse in a
call.

**One root, and branches.** Every capability opens from the root, and the
chain exists in the library already: `World → Heap → Pools`, `Region`.
Memory comes from the environment as much as I/O does: `mmap` on a hosted
target, a region on bare metal. A branch is what a library takes when it
wants to say less than "I do anything": `vec.lus` takes and returns a
`state: mut A.State` and never the root, so a data structure is pure to every reasoning that
is not about memory, which is why the deferred checker's memory can give
a `Heap` where no I/O exists. Whether a signature says which effect it
does, `Console`, `Clock`, `Net`, is the same choice, and the library
makes it per capability when it wants to. Zig puts everything on `Io`;
Austral opens `FileSystem` and `Network` from a root capability. Both
shapes are this one.

**Threads.** A thread body runs after the call that started it returned,
and a reader made for a call ends when its call ends (`lends.md` L3). So
the body cannot hold the parent's `ref host` of the `spawn` call, and the
extern gives it a `Host` of its own, of the same type, for as long as
the body runs, or for as long as the child's result holds it. A lend made
as a value, `r = ref buf;`, goes into the body and comes back in `T`
(`lends.md` L7). It is the extern's promise, at the trust boundary, as
`open_heap`'s `Heap` is. A smaller type for what a thread may do was
considered and dropped: what a thread may do is what `main` may, and a
smaller type is a list of what it may not, which nobody has. Each `Host`
is one sequence: the child's orders the child's effects, the parent's the
parent's, and between the two there is no order until `join`, a mutex or
a channel gives one. Iris's `spawn` and `join` are this: the child gets
its own state, `join` brings back what the child established.

**A runtime as a trait.** Zig's `Io` interface, Rust's executors and
Embassy show that who runs tasks is a library choice: OS threads, an
event loop over io_uring, an interrupt-driven loop on a microcontroller.
A5 gives the record, on the shape of `Allocator`.

What the trait has to fix is the shape of a task, and that is where the
languages differ. A thread runtime runs a function. An event loop cannot:
a function does not suspend, and without a coroutine in the compiler the
task has to be data that the runtime steps. The shape every runtime can
run is a state and a step: `S`, a `start: S`, and `step` from a state and
an event to the next state or the result. It is Rust's `poll` written by
hand, the sans-I/O protocol, the protothread. The frame is the `S` the
author wrote, its size is the size of `S`, it lives where the author puts
it, and it never moves while suspended, so nothing like `Pin` exists.
What is given up is `await` inside a function; what is kept is that what
is read is what runs. A stackless coroutine derived from a `loop`, if one
ever comes, produces exactly an `S` and a `step`, and the trait does not
change.

**What the research found and this design does not have.** Cancellation
by drop, which gave Rust its cancel-safety bugs and made io_uring with
borrowed buffers unsound: here a handle and an in-flight operation are
`1`, consumed by `join`, `await` or `cancel`, and a buffer's permission
goes into the operation and comes back with its completion. Safety that
depends on a destructor running, which Rust's leak rule broke: there is
no destructor. Hidden allocation in the machinery: `Waker`,
`swift_task_alloc`, Kotlin's continuation, Koka's closures, OCaml's
fibers. Frames that grow without saying so: the frame is a type. A
"must await" that is a convention: here a `1` handle cannot be forgotten.
Stacks that move (Go copies a stack as it grows; OCaml 5 reallocates a
fiber's): no runtime. Each of these is one system's; `Pin` and
cancellation by drop are Rust's alone, and Kotlin and Swift cancel
cooperatively.

## Rules

### A1. The name

`World` becomes `Host`, `world` becomes `host`, everywhere: the type in
`effects.lus`, every signature, every example, every message.
`open_heap`, `close_heap`, `puts`, `exit` and `abort` keep their names.

### A2. `main`

```
main = function (host: ref Host) { ... };
```

The one type of `main` (LUS6005) is this one. The body has no value
(`blocks.md`). Everything the program can do opens from `host`.

### A3. Capabilities

```
pub extern Host: 1 Type;
pub extern puts: function (host: ref Host, text: ref Str);
pub extern exit: function (host: ref Host, status: u64);
pub extern open_heap: 0 function (host: ref Host) -> Heap;
pub extern close_heap: 0 function (host: ref Host, heap: Heap);
```

A capability is a `1 Type` with no size, and a lend of it has none
(`lends.md` L2). It is lent to what reads it and consumed by what closes
it. A branch opens from the root or from another branch, by an extern or
by a definition over one: `open_heap(ref host)`, `open_pools(mut heap)`
(`const.md` K8).

Order is textual (2.7).

### A4. Threads

```
pub extern Thread: function (T: Type) -> 1 Type;
pub extern spawn: function (T: Type, S: Type, host: ref Host, state: S, body: function (state: S, host: ref Host) -> T) -> Thread(T);
pub extern join: function (T: Type, host: ref Host, thread: Thread(T)) -> T;
```

A lambda captures erased variables only (`marks.md` R1), so what the
body needs at runtime is its `state`, an argument like any other, and the
body is a plain function value. `spawn` and `join` are instructions of
the backend's table, lowered per `T` and `S` as `alloc_array` is, since a
C symbol has one type (LUS6006). The body receives a `Host` of its own,
of the same type as the parent's, which it may keep in `T`: a reader of
`Host` gives the parent nothing it lacks. `Thread(T)` is `1`: it is
joined, or stored in a `1` field that carries the obligation, and never
dropped; there is no detached thread, and a `Thread` is stranded only
where any token is, by `abort` or a loop that never leaves (4.2). What
the body needs goes in the state by move: a `1` value, a `Ptr` from
`split`, or a lend `ref buf.val` that comes back in `T` and dies in the
parent at its last mention, leaving `buf` whole (`lends.md` L5, L7). The
reader of the
`spawn` call itself, `ref host`, does not cross, because a reader made
for a call ends with the call. A body that allocates opens its own
`Heap` from its own `Host`: there is one `malloc` behind every `Heap`,
and a `Ptr(T, heap)` names the allocator and not the state, so a `Ptr`
allocated in the child and returned in `T` is freed under the parent's
`Heap`. A local allocator is one value and is lent to one thread at a
time. All of that the checker asks already.

```
t = spawn(ref host, state = ref buf.val, body = function (r, host) {
    (total = sum(ref r, count = 4), r)          // -> (total: u64, r: ref [u64; 4])
});
biggest = max(ref buf.val, count = 4);
(total, r) = join(ref host, thread = t);        // r is not mentioned again: it dies, buf is whole
buf[0] = total;

(left, right, _, _) = split(buf, at = 2);
t = spawn(ref host, state = left, body = function (left, host) { fill(n = 2, mut left.val, value = 0); left });   // -> Ptr([u64; 2], heap, .Part(4, 0))
fill(n = 2, mut right.val, value = 1);
left = join(ref host, thread = t);
buf = memory.join(left, right);
```

A loop that keeps a `Thread(ref [u64; n])` per turn in a state, and a
recursion that lends one level at a time, need nothing written
(`lends.md`, examples; `cells.md` C8).

### A5. A runtime

```
pub Runtime = * type {
    Runtime(
        State: Type,
        Task: function (S: Type, T: Type) -> Type,
        spawn: function (T: Type, S: Type, state: mut State, start: S,
                         step: function (state: mut State, s: S, event: Event) -> Step(S, T)) -> Task(S, T),
        join: function (T: Type, S: Type, state: mut State, task: Task(S, T)) -> T,
        cancel: function (T: Type, S: Type, state: mut State, task: Task(S, T)) -> Result(T, S),
    ),
};

pub threads: Runtime = .Runtime(spawn = spawn_thread, join = join_thread, cancel = cancel_thread);
```

`State` and `Task` are `0` fields, found from the type of `spawn_thread`
(`labels.md` N6). The trait needs no identity index: the instance is a
key, so `R.Task(S, T)` is another type for every `R`, and only that
runtime's `join` and `cancel` take it back. A task
is a state `S`, its first value and a `step`; a `step` returns the next
state and what it waits for, or the result. The thread instance runs
`step` in a blocking loop on a thread; an event loop runs it over its
completion queue; an embedded instance runs it under an interrupt. A
function that runs tasks takes the instance as `Vec` takes its allocator,
`R: const Runtime = runtime.threads` and `rt: mut R.State`, and the
call is direct (`const.md` K6). `cancel` returns `Result(T, S)`: done, or
the state it stopped in, which holds what the task held, a buffer's
permission included, so nothing linear is dropped; a task stopped
halfway has no `T` to give. `spawn_thread`, `join_thread` and
`cancel_thread` are instructions of the table, as `spawn` and `join`
are.

The default instance's state opens from the root: `rt = open_threads(ref host);`.

### A6. Removed

- The name `World`, and the sentence "every effectful function consumes a
  `World` and returns a new one".
- "Sequencing comes from the data dependency; there is no monad" in 4.2.
  It becomes "order is textual (2.7); a capability is lent".

## Before and after

```
// hello.lus
pub main = function (1 world: World) -> World { puts(world, "hello") };
pub main = function (host: ref Host) { puts(ref host, "hello"); };

// effects.lus: before; after is A3
pub axiom World: Type;
pub extern puts: function (1 world: World, * text: Str) -> World;
pub axiom open_heap: function (1 world: World) -> tuple (1 world: World, 1 heap: Heap);

// rc_main.lus
(world, heap) = open_heap(world);
...
world = close_heap(world, heap);
heap = open_heap(ref host);
...
close_heap(ref host, heap);

// a server, with the loop of `recursion.md` and the binding of `match.md`
serve = function (host: ref Host) {
    loop () unbounded {
        .Some(command) = poll(ref host) else { .None { self() } };
        match command {
            .Stop { }
            _ { self() }                    // Command has more than two constructors
        }
    }
};

// abort, effects.lus: exit returns nothing now
abort = function (host: ref Host, status: u64) -> Empty {
    loop () unbounded { exit(ref host, status); self() }
};

// a thread
thread = spawn(ref host, state = .Unit, body = function (_, host) { count(ref host) });   // -> u64
total = join(ref host, thread);
```

## What is in the library

| what changes                                   | where                                   | how many |
|------------------------------------------------|-----------------------------------------|----------|
| `World` becomes `Host`, `world` becomes `host` | `effects.lus`, `memory.lus`, `rc.lus`, `hello.lus`, `rc_main.lus` | 36 mentions |
| the head comment of `effects.lus`              | `effects.lus`                           | 1        |
| `Thread`, `spawn`, `join`; `Runtime`, `threads` | new files, when written                | 0 today  |
| `abort`'s loop, since `exit` returns nothing   | `effects.lus`                           | 1        |

The `ref` and `mut` spelling of the lines above is `lends.md`'s and is counted there.

## What each document does

- `lang.md` 2.2: `World` becomes `Host` in the list of declared types and
  in "taking a `World` does not save it".
- `lang.md` 2.14: `loop serve(world, heap) unbounded` becomes the server
  above.
- `lang.md` 4.2: "`Host` is the root capability: the right to do anything
  observable, and what every other capability opens from. `main` receives
  it lent. Order is textual (2.7). `Heap` is the state of the `malloc`
  allocator, opened from `Host`; allocation and freeing lend it, so a
  data-structure library depends on `Heap` and not on effects." The word
  "monad" goes.
- `lang.md` 4.5: `world` becomes `host`; "a thread body" in the table
  points to A4.
- `lang.md` 5: `main` is `function (host: ref Host)` (LUS6005).
- `lang.md` 6: the table row of `effects.lus`.
- `lang.md` 8: LUS6005's message.
- `rationale.md` 2.2: `World` becomes `Host` in the entry on `Empty`.
- `rationale.md` 4.2: this file's Why: the token as a capability, the
  name, one root and branches, a scope as a library shape; rejected:
  `World` (the name), `Io` as the name of the root, `Heap` as a sibling
  of the root in `main`, a smaller type for a thread, a coroutine
  transform in the compiler, an `async`/`await` pair, stackful coroutines
  and green threads, each with what is its own system's.
- `rationale.md` 5: LUS6005.
- `rationale.md` 7: the Clean line stays, "`World` as uniqueness token",
  as the origin of `Host`.
- `std/`, `examples/`: the table.
- Compiler: the name of the type in LUS6005 and in the backend's list of
  tokens.

## Open

- `Event` and `Step(S, T)`: what a step waits for and how a completion
  is delivered, and the I/O operations of the trait (`read`, `write`,
  with the buffer's permission moved into the operation and returned with
  the completion). A library question, decided when `runtime.lus` is
  written.
- Whether the checker's memory, when it comes, gives its `Heap` through a
  `Host` it owns (README, "Under discussion").
