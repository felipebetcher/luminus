# A channel local to one thread: where the design stands

Not decided, and not built. The user chose `Send` (a "stays" judgment)
for how a local end crosses between tasks. That work, the task contract
and the local channel are a later round of their own, which starts from
this file. Nothing here is in `lang.md` yet.

## What it is for

On one thread a channel should pay no fence and no atomic instruction.
Today `channel.lus` sends with a release store and receives with an acquire
load. On x86_64 it also pays a fence and a load of the other side's flag
per message. On `inline` and `evented` that is about 4 more instructions
per side per message than the mutex channel had (prodcons on `inline`:
62.2M instructions against 51.2M).

A channel whose cells sit under a `.Local(owner)` invariant could use plain
loads and stores. Each access opens that invariant with the `Mask` of the
thread that runs, so it needs `Eq(thread, owner)` at every step of every
task that holds an end.

## The two parts

1. **The task contract (the base).** Each step of a task knows it runs on
   its task's home thread.
2. **The handoff.** A local end can be handed to another task, and the
   checker refuses it where that task may run on another thread.

The base alone serves only code inside one machine. Any two pieces of code
that run at once are two machines: spawned tasks, or child futures awaited
in a parent's slots. A child future that gets a local end as an argument is
checked for any home, as a spawned task is. So prodcons cannot use a local
channel until the handoff exists, and there is nothing to measure before.

## The base, as planned

- A step is given `home: 0 ThreadId` and `here: Eq(thread, home)`, beside
  `thread#` and `root#`, as given binders in `machine.rs`. Unlike
  `thread#`, `home` is the same at every step, so what a state keeps may
  mention it.
- A body never names `here#`. It finds it by its type: an API that opens
  a local end asks `Eq(thread, ?owner)`, and the search solves
  `?owner := home#`. So a local end is typed at `home#`, never at
  `thread#`.
- Every driver proves `here`. `evented`, `ring` and `inline` run on one
  thread. `workers` moves a child once, when its thread starts, and never
  again (defect 62).

### Only the tracked side takes `home`

`prepare` builds a child's first state on the spawner's thread, before
`workers` picks the child's thread. So a cell whose type names `home`
cannot be typed at the right home in time. Retyping the cell later does not
work: `memory.retype` moves a `Ref`, not an `Init` access, and a state holds
erased fields, so it has no byte form to read back.

So:

- `SlotAccess(args, home, at, state)`, `start(args, home, ...)` and
  `step(..., home, here: Eq(thread, home))` take `home`. `Own`, `After`,
  `OwnOf` and `AfterOf` follow (about 58 sites in `driver.lus`).
- `State`, `Slots`, `Output`, `Awaiting`, `Frame` and `TaskCell` stay as
  they are, and the cell's type and layout do not change. Adding `home` to
  every family would touch 311 sites, and `TaskCell` would need a home
  before one is known.
- At a stop, the state keeps an erased copy of the home, `ho#k`, and
  `SlotAccess` keeps `Eq(ho#k, home)`. A stop already keeps the frame's own
  addresses this way (`la#k`, `kids_facts`).
- At a task's first step, the driver moves the first state's `SlotAccess`
  from the home `prepare` used to its own thread with `rehome`. That is a
  tracked lemma the compiler makes for each machine and adds to `Machine`.
  Its proof:
  - the first state's `SlotAccess` names no home, so its type is the same at
    both homes;
  - `fresh: Eq(Awaiting(...), .None)` refutes every other state;
  - a stop that awaits a child has `Awaiting` equal to the child's, which
    nothing refutes, so that stop also keeps the child's
    `Eq(Awaiting, .Some(...))`, which is erased.
  
  It is checked, not trusted, and costs nothing at run time.
- `Started` keeps the home `prepare` used. `Fresh`, for the root of
  `block_on`, runs on the thread that built it and needs no `rehome`.

Rejected for the base:

- A hidden first field `home#` in `Args`. It breaks the 148 places where
  programs write a task's arguments as a tuple (`TaskCell(produce, (...))`,
  `driver.prepare(..., args = (...))`).
- `TaskCell(F, args, home = invariant.first)`, retyped by the driver. That
  is the retyping refuted above.
- A ghost name per task, or the frame's address, as the task's identity.
  The state would have to name it, and a state is over `args` alone.

## The handoff: `Send`, a "stays" judgment

The user's choice. A type "stays" when a value of it may hold a token tied
to the thread that holds it, as a local end does. Like Rust's `Send`, it is
decided by the type, structurally: no keyword, no marked parameter, no
special type.

### Why the model does not prove it today

- In the model, `Mask(th, bd)` is `running th ∗ mask_at …`, and `running th`
  is half of the authority over thread `th`'s view
  (`theories/invariants/thread.v`). The other half is held by that
  thread's weakest precondition, and both change at every instruction. That
  exclusive half is the only thing in the model that says "the thread that
  runs".
- Iris resources have no location. A token held by many local ends cannot
  hold a share of that authority, since every holder would take part in
  each update. So `Pin(owner) ⊢ Eq(thread, owner)` is not provable.
- The `NoMask` precedent does not carry over. The model reads `NoMask` as
  `True`: the rule is the checker's, and soundness never relies on it.
  "Stays" would be a typing rule that soundness depends on and the model
  does not prove.

### The model it needs: RustBelt's thread index

- RustBelt interprets each type with a thread id, `ty_own tid …`. `Send` is
  "the interpretation does not depend on `tid`".
- Here, the interpretation of every token takes the thread: `token_interp`
  in `invariants/tokens.v`, and everything built over it. `Pin(owner)` at
  thread `tid` is `⌜owner = tid⌝`. A type that does not stay is one whose
  interpretation does not depend on `tid`. Each crossing lemma is proved
  only for those.
- This reworks the whole token semantics of the model, not one lemma. It is
  the largest part of the work.

### The crossing points that must refuse a type that stays

- `.Spawn` on `workers`: `threads.spawn`, and the result `join` hands back
  (`Thread(R)`).
- The content of `.Atomic` and `.Sequential` invariants. That covers the
  messages of the threaded channel.
- `At(P, v)`, objective today whatever `P` is. The rule becomes "objective
  when `P` does not stay".
- `Pending` and `Released`, which hold an `At`.
- A driver that keeps a task's state in a shared invariant. `evented` and
  `ring` keep parked tasks in `.Local(home)` invariants, where a type that
  stays is fine. `workers`' `Send` field becomes "does not stay" for what
  crosses at thread start.

These ask nothing: `.SpawnHere`, an await in a slot, and `.Local`
invariants.

### What it costs

- A new judgment in both checkers, `lus_core` and `lus_kernel`, beside
  `Objective` and `Capturable`.
- Changes to every rule that decides objectivity, `At` among them.
- The refusals at the crossing points above.
- The thread-indexed rework of the model.
- Several times the cost of the keyword below. What it buys: no new word,
  and a local end's type alone decides.

## What was rejected for the handoff, and why

- **A parameter of type `Home`** marks one parameter as the task's home.
  Rejected: a special type with a rule of its own.
- **A reserved keyword `home`**, in scope in an async function's parameters,
  result and body, like `self`. A future runs at the home where it is used:
  an await in a slot and `.SpawnHere` keep the spawner's home, `.Spawn`
  gives a fresh one, and a parent's local end fails to type in a `.Spawn`
  child by ordinary typing. It is sound with the model untouched, and costs
  about the base again, plus checking `.Spawn`'s arguments under a fresh
  erased home. Rejected by the user: it is special syntax.
- **An inferred home.** `Future(T, h)`, with the home an implicit the
  elaborator solves from the body and generalizes when nothing pins it.
  Precedent: Rust leaks a future's `Send` from its body. Rejected by the
  user: a function's type would change with its body.

## The spawns, whatever the handoff

Running a `.SpawnHere` child to its end inside the spawn deadlocks a
producer and a consumer: the child fills the channel and waits for its
parent, which waits for the spawn. `inline` runs every spawned task to its
end inside its spawn, so it has this deadlock for any bounded channel
(prodcons on `inline` passes only because its ring holds every message).

What runtimes do (tokio 1.54 `LocalSet` and `LocalRuntime`,
async-executor's `LocalExecutor`, glommio, Seastar, libuv):

- A task confined to a thread goes on that thread's own queue, which no
  other thread takes from, and the thread runs a loop over it
  (`LocalSet::block_on`, or a `tick` loop).
- tokio's `spawn_local` outside a `LocalSet` panics at run time. The
  compile-time part is the `Send` bound on `spawn`, none on `spawn_local`.
- A blocking wait of the parent starves the local tasks: every wait returns
  to the loop.

The recommendation stands:

- `.SpawnHere` puts the child on the spawner's own queue. `evented` and
  `ring` do this already for every spawn.
- `workers` runs a small local loop on each of its threads, and its requests
  return to that loop instead of blocking the thread. That is the largest
  driver piece.
- `inline` gets the same loop, or refuses `.SpawnHere`. Refusing at compile
  time needs a key on the driver record, which a body generic over its
  driver cannot see. Refusing at run time is what tokio does. The user
  decides.

## Where the later round starts

1. The model: the thread-indexed token semantics, and the crossing lemmas
   for types that do not stay.
2. The judgment in `lus_core` and `lus_kernel`, and its refusals.
3. The base as above, with `rehome`.
4. `.SpawnHere`, the local loops of `workers`, the local channel, its fail
   tests (a local end used by a `.Spawn` child, sent to another thread, and
   a `.SpawnHere` on a driver that refuses it), `lang.md` 4.11 and
   `rationale.md`.
5. Measure prodcons on `inline`, `evented` and `workers` against the mutex
   column.

No code for any of this is written. The branch `wip/task-home` was not
made.
