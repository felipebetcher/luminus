# A channel local to one thread: the task contract and `.SpawnHere`

A proposal, not decided. Any change to the language goes to the user first.

## What it is for

On one thread a channel should pay no fence and no atomic instruction.
Today `channel.lus` sends with a release store and receives with an acquire
load, plus, on x86_64, a fence and a load of the other side's flag per
message. On `inline` and `evented` that is about 4 instructions per side per
message more than the mutex channel was (prodcons on `inline`: 62.2M
instructions against 51.2M). A channel whose cells sit under a
`.Local(home)` invariant could use plain loads and stores. It needs a
proof that every step of the two tasks that hold its ends runs on `home`.

## The task contract

- `Machine`'s families and `step` take `home: 0 ThreadId`, and each step
  is given `here: Eq(thread, home)`. The driver keeps `home` for the
  task's life, erased, beside its frame.
- It holds on every driver: `evented`, `ring` and `inline` run on one
  thread, and `workers` moves a child once, when its thread starts, and
  never again (defect 60).
- The compiler: `machine.rs` gives a step `thread#`, `root#` and `mail#`
  (since #603's mail contract). It needs a `home#` binder that, unlike
  `thread#`, a state may keep, since it is the same at every step.
- **Open question for the user:** how an async function's parameters name
  its own `home`, so that a local end can be an argument. A body finds the
  `Mask` by its type and never names `thread#`; a local end's type has to
  name the thread it belongs to.

## The refusal at compile time

A local end's type names its `home`. A child started by `.Spawn` has a home
of its own: it can neither use a token that names its parent's home (no
step proves `Eq(thread#, parent_home)`) nor drop it (it is linear), so its
body is refused when it is checked. That is the role Rust's `Send` bound
plays on `tokio::spawn` against none on `spawn_local`, decided here by the
type of the token, not by an auto trait.

`.SpawnHere` gives the child the parent's home, so the child may take a
local end.

## The deadlock, and what real runtimes do

Running a `.SpawnHere` child to its end inside the spawn deadlocks a
producer and a consumer: the child fills the channel and waits for its
parent, which waits for the spawn. This is not only `workers`: `inline`
runs every spawned task to its end inside its spawn, and has the same
deadlock for any bounded channel (prodcons on `inline` passes only because
its ring holds every message).

What runtimes do (tokio 1.54 `LocalSet` and `LocalRuntime`, async-executor's
`LocalExecutor`, glommio, Seastar, libuv):

- A task confined to a thread is put on that thread's own queue, which no
  other thread takes from, and the thread runs a loop over it:
  `LocalSet::block_on` on a thread of its own, or a `tick` loop.
- tokio's `spawn_local` outside a `LocalSet` panics at run time; the
  compile-time part is the `Send` bound on `spawn`, not on `spawn_local`.
- A blocking wait of the parent starves the local tasks: every wait has
  to return to the loop.

## Options

1. **`.SpawnHere` means "put it on the spawner's own queue".**
   - `evented` and `ring` do this already for every spawn.
   - `workers` would run a small local loop on each of its threads, as
     `LocalSet::block_on` does, and its requests would have to return to
     that loop instead of blocking the thread. That is the largest piece:
     a thread of `workers` becomes an event loop of one thread.
   - `inline` has no loop. It would get one, or refuse `.SpawnHere`.
2. **Refuse `.SpawnHere` where the driver has no loop.** At run time, as
   tokio does, is the weak form. At compile time it needs a key on the
   driver record that the request checks, and a body that is generic over
   its driver cannot see the key without naming its driver.

## Recommendation

Option 1 for `evented` and `ring`, and local loops on the threads of
`workers`. For `inline`, either the same loop or a refusal: the user
decides, together with the open question on how a function names its
`home`. Nothing of this is written in `lang.md` until then.
