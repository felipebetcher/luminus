# The request and the reply in the task's mail (draft for lang.md 4.11)

Status: draft. It goes into `lang.md` 4.11 and `rationale.md` 4.11 with the
code that implements it. It depends on the rule of section 5 that a sum
written to memory writes its tag and its constructor's fields and no other
byte (#613).

## Rule

A task's `mail` is one cell of `Mail`:

```
pub Mail = type {
    pub Asked(want: Request),
    pub Replied(want: 0 Request, reply: Reply(want)),
};
pub TaskCell = type (F: Machine, args: 0 F.Args) {
    pub TaskCell(header: Header, mail: Mail, result: F.Output(args), frame: Frame(F.State(args), F.Slots(args))),
};
```

A step that waits writes its request into the mail and hands up no request
by value. The driver reads the request where it lies (a match on the
mail's address, section 2.6), takes out the tokens the operation needs, and
writes its reply over it. The step reads the reply where it lies. A child
awaited in place is given its parent's mail, so a parent passes up its
child's request as it lies, with nothing copied.

The root of `block_on` has the mail of its `TaskCell`, as a spawned task
does.

## The contract of `step`

`step` takes the mail's address, `mail: Ref(Mail)`, beside `at` and `out`.
The mail's access comes in through what woke the step and goes out through
what it hands up:

```
pub Wake = type (mail: Ref(Mail), asked: Option(Request)) {
    pub Start(none: Eq(asked, .None), empty: Access(mail, .Uninit)),
    pub Replied(
        want: 0 Request,
        reply: 0 Reply(want),
        same: Eq(asked, .Some(value = want)),
        access: Access(mail, .Init(.Replied(want, reply))),
    ),
};
pub Step = type (mail: Ref(Mail)) {
    pub Done(empty: Access(mail, .Uninit)),
    pub Wait(want: 0 Request, access: Access(mail, .Init(.Asked(want)))),
    pub WaitShielded(want: 0 Request, access: Access(mail, .Init(.Asked(want)))),
};
```

At run time `Wake` and `Step` are a tag each: every token and every request
is erased. `After` at `.Wait(want)` is `Own` at `after` with
`Eq(F.Awaiting(args, after), .Some(value = want))`, as today.

The lowering of the step (section 2.5):
- An `await` of a request writes `.Asked(want = <request>)` into the mail
  and gives `.Wait` with the access.
- At the resume it reads the reply in place, through the mail's address,
  and moves out of it only what the code after the `await` takes.
- An `await` of a child passes the parent's `mail` and its access to the
  child's step. The child's `.Wait` is the parent's `.Wait`, with the same
  access.

## The driver

- `Stepped.Asked` carries the mail's address, the access at `.Asked(want)`,
  the answer's invariant and what the step keeps.
- `Letter` and the `Answer`'s letter become the mail at `.Replied`.
- `begin`/`try_now` match the request through the mail's address.
- A request that waits stays in the mail. The sleeper keeps no copy of it,
  only what the wait adds: its bound and its parked state. A parked seat
  keeps its tag.

## Cost, measured and expected

- Today a yield's step stores the 96-byte `Stepped` through its result
  pointer: the request's 7 words, mostly zeros, and the rest. The driver
  copies it again.
- With the rule of section 5, a yield writes its tag and its bound into the
  mail (3 words) and hands up a tag.
- A park today moves the whole `Tried`/`Parked`/`Option(Sleeper)` by value,
  about 1,340 instructions per park on prodcons (evented). With the request
  in the mail, a park writes its seat's tag and its bound.

## Rejected

- The request by value in `Stepped`, today's: a yield pays the size of a
  read.
- The request copied once into the mail by `stepped_from`: the step still
  builds it by value, and the copy remains.
- A separate request cell and reply cell: two cells per task; the reply
  never coexists with the request.
- `Mail(F)` sized by the machine's requests: it saves memory per task, not
  instructions; later (item 5).

## Item 5: the mail sized by the machine's own requests

Today every task cell holds a `Mail` of 64 bytes, the largest request and an
8-byte tag, whatever the task asks. A task that only yields needs 3 words.

### How Rust and C++ size the same thing

- **Rust (`async fn`).** The future is an enum with a variant per suspension
  point. Each variant holds the locals live across that `.await`, and the
  awaited future by value. The layout pass overlaps fields of variants that
  are never live together. An operation's data (its buffer, its result) lives
  in the leaf future that performs it, inside the variant of the `.await` that
  waits on it. No mailbox exists: the result comes back as the return value
  of `poll`. A future that only yields holds nothing for I/O.
- **C++20 coroutines.** The frame is sized by the compiler (LLVM's CoroSplit)
  from the locals and temporaries live across each suspension. Among them is
  the awaiter object of each `co_await`, which stays in the frame while
  suspended; an I/O awaiter holds the operation's arguments and the result
  the completion writes, and `await_resume` reads it. Allocas never live
  together share frame bytes. A coroutine that awaits only a yield's awaiter
  pays for that awaiter only.

Both put the request and its reply *in the frame, at the suspension point
that awaits it*. The frame is the largest of its points, with overlap.

### The two ways here

(a) **The mail in the frame's state, at the stop that awaits it.** The state
    is already a sum over stops (lang.md 2.5). Each stop that awaits a
    request holds its mail cell in its own variant, sized for that stop's
    request and reply. The lowering knows each stop's operation from the
    request's equation (`same: Eq(want, .Request(op = .Yield, ..))`). The
    step hands up the cell's address with `.Wait`, as `Stepped.Asked`
    already carries an address. The driver reads the tag and the fields of
    the operation it finds, at the offsets of the general `Mail` layout,
    and writes only the reply constructor's fields (the rule of section 5,
    in since 0d6dea3f). A child awaited in place writes into its own frame,
    and the parent hands up the child's address: nothing is copied. What it
    needs:
    - a layout rule (section 5): a cell whose content is known to be one
      constructor of a sum may be laid out at that constructor's size, the
      fields at the offsets of the whole sum's layout;
    - the lowering to place a mail cell per stop in the state's variants.
    The `TaskCell` loses its mail field: 64 bytes less per task cell. A
    yield-only task's frame grows by 3 words at its stop, overlapping the
    locals of its other stops.
(b) **A layout rule over an erased index: `TaskCell(F).mail: MailOf(F)`.**
    `MailOf(F)` has `Mail`'s layout, with every constructor's fields at the
    same offsets, cut to the largest of the operations `F` and its children
    can ask. The driver reads it through the general layout, never copies
    it whole, and never learns `F`. What it needs:
    - the set of operations of a machine, computed by the lowering over its
      stops and its children, transitively;
    - a layout rule: a sum indexed by an erased set of constructors is laid
      out at the largest of the ones the set names.

### Which, and why

(a), for three reasons.
- It is what Rust and C++ do: the request and the reply live where the
  task waits on them. The frame is the largest of its stops and overlaps
  what is never live together, so a task pays for one mail of its largest
  live stop, not one mail per task beside its frame.
- It needs no set of operations computed over a machine and its children,
  and no index type on `TaskCell`. A child's requests lie in the child's
  own slot, which the parent's frame already sizes.
- It removes the mail field from `TaskCell`, and with it the 16 bytes that
  item 2 added.
(b) is simpler to lower, but it keeps one mail per task beside the frame,
sized by the largest operation of the whole machine and its children: a
task that reads once and yields often pays for the read at every yield.

The layout rule (a) needs is the one section 5 already implies since a sum
write writes only its constructor's fields: a cell known at one constructor
is never read or written past that constructor's fields.

## Item 5, as built: the mail of a stop, by its operation's kind

No rule of lang.md changes. A sum over an erased index keeps one layout at
every index, so the mail of a stop is not `Mail(k)` but `MailOf(k)`, a
function that computes one small sum per kind (lang.md 2.2: a type computed
by a function of a known value is the type it reduces to).

### Types (driver.lus)

- `OpKind = * type { Read, Write, Accept, Connect, Ready, Notify, Sleep,
  Yield, Spawn, Join, Cancel, JoinNext, CancelAll, Room }`.
- One record per operation, the fields of today's `Op` constructor: `ReadOp`,
  `WriteOp`, ..., `YieldOp` (no field), and `OpOf(k)` by a `match` on `k`.
- One reply per operation, today's `Reply` constructors of that operation:
  `ReplyOf(k, op: 0 OpOf(k), bound: 0 Bound)`, a small sum where an
  operation has two (`.Read`/`.ReadStopped`), a record where it has one.
- One mail per operation: `MailOf(k)` reduces to
  `Asked(op: OpOf(k), bound: Bound) | Replied(op: 0 OpOf(k), bound: 0 Bound, reply: ReplyOf(k, op, bound))`.
- `Request` stays, erased: `Request = 0 type { Request(kind: OpKind, op: OpOf(kind), bound: Bound) }`,
  for `Awaiting`, `Wake`, `Step`, `Laid` and every fact that names a request.
  No cell or value of it exists at run time.
- A builder gives the operation's record and bound by value at its kind,
  with the erased request: `yield_now = function () -> (op: YieldOp, bound:
  Bound, want: 0 Request, same: Eq(want, .Request(kind = .Yield, op, bound)))`.

### The step (machine.rs), as built

A mail inside the stop's own variant of the state needs two rule changes
(lang.md 2.10: a tag read through a shell, a variant field's address named in
a family; 2.4: a field of a type stuck on a kind in the cycle of `Stepped`),
so it waits. What is built needs none:

- The mail lies in the frame's `Slots`: one cell for each operation kind the
  machine's own stops await, as a record field a family can name. A stop
  whose operation the code does not show holds the mail of every kind.
- `Awaiting(args, at, state)` gives an erased `Asking` (kind, operation,
  bound and the mail's address), so `Wake.same` ties the driver's box to the
  cell. `Stepped` and `Answer` have one constructor per kind.
- At the stop the step writes `.Asked(op, bound)` into its kind's cell and
  hands up `.Wait(kind, box, op, bound, access)`; at the resume it reads the
  reply where it lies. A child's mail lies in the child's slots.
- `TaskCell` has no mail: a task cell that only yields is 88 bytes (it was
  112). The mail in the stop's variant would take it to about 48.

### The drivers

- `Stepped.Asked` carries `kind` and `box: Ref(MailOf(kind))`: two words.
- begin/try_now/retry/give_up/perform/arm_parked match on `kind`, and in each
  branch the cell is its operation's mail.
- A parked seat keeps `kind` and `box`.

## Open: a stop where a token is live

A stop where a token is live across the `await` keeps its mail in the
slots, and so does a stop in a loop of a function with an erased
parameter (lang.md 2.5). The cut that lends the mail gives each token out
by a name of its own, through `SlotAccess`, and the mend at the reply
builds the frame of those names, which the facts the state keeps do not
name. Lifting it needs the token's identity to survive the round trip
through the driver: an equation of each token to its field carried in
`SlotAccess`, or a mend that gives a token back as the shell names it and
is sound for a type of several values.

With the shell that names its tokens (lang.md 2.10) the second way is
there, and the condition was lifted once to see what is left. Three things,
each in the lowering:

- The record the stop lends up, `(fields: <the stop's pieces>, frame:
  Shell(frame, .Init(frame#)), state: Shell(..))`, writes the frame's
  shell with no `taken`, while the cut names the stop's tokens:
  `an_array_mended_from_four_tasks_on_workers` asks a
  `Shell(fr#.state.ref.frame.ref, Start(..))` that no cut gives (LUS4018).
  The record has to name its own token fields in the shell's `taken`, as
  `Rest` of `vec.lus` does, one `match` on the frame's constructor per stop.
  That is what carries a token's identity through the driver and back.
- The state read whole at the reply, through `f0#`, loses what it keeps of
  an array it holds by value: `a_task_borrows_a_buffer_beside_an_array`
  reads `f0#.own`, "not known to be full" (LUS4005).
- `a_task_borrows_a_buffer_on_one_thread`: core takes `largest_later#step`
  and the kernel refuses it (LUS7001). It is an ill-typed term of the
  lowering, which the kernel catches; the path is switched off today, so
  nothing unsound is accepted. Reduced to `live_token/main.lus` beside this
  file: a token whose content is a `List`, with its length fact, held
  across one yield, and nothing read after. Reproduce it by dropping
  `seen.unused.is_empty()` from the test in `find_kinds` of `machine.rs`
  (`self.keys.is_empty() && seen.unused.is_empty() && params_kept`). What
  is known: the kernel refuses a `Mismatch` in `check_asked`, an argument of
  a call in the step whose type is the state with its fields as variables
  where the place asks the state with the mail written (`Asked(..)`), a
  decided proof where the found has a proof variable, and another variable.
  Neither checker converts a decided proof with a variable (lang.md 3.1), and
  core types a call by its callee without its arguments, so the elaborator
  is what took the argument. Not known: which call. Next step: print the
  generated step as source (`Gen::finish` gets no statements there; the
  definitions are elaborated one by one), find the argument the lowering
  builds with the wrong state, and fix the in-state path.

It is left for now: the gain is nil today. `bench/async/parked_*` (4,000
and 10,000 tasks parked on a read, benchmarks.md) costs 144.3 bytes a task
before and after, since each task keeps the `Alloc` of its buffer across
its one read, and a task of one stop pays the same bytes for its mail in
the slots or in its stop. The mail in the stop saves only where stops of
two kinds overlap with no token live across them.

## Open: the registration of a descriptor kept with the descriptor

`evented` arms a descriptor at each park: `epoll_ctl` modify, and an add
where the modification gives `ENOENT`. In the 10,000-connection run of
`parked` that is 9,938 `epoll_ctl`, 4,968 of them the failed modification
of a new descriptor before its add: one park per connection there, so the
cost per connection is two calls, and P + 1 for a connection parked on P
times.

(B), not built: a word in `Open` holding the key and side its registration
has. A park modifies only where they change, and adds where the word says
none: 0 calls for a task that parks again on the same descriptor and side,
1 for a new descriptor. A word stale after the `Open` moved to another
loop falls back to the add on `ENOENT`. It is left for a measured change:
the word costs every driver, since every function on a descriptor passes
it, and every mail of an I/O request grows 8 bytes, and `Open` is a token
of no size today. Edge-triggering makes a registration with the same key
and side need no modification; the race of a change between the call that
would block and the park is to be checked first.

The other way, mio's: register a descriptor once where the driver makes
it, at `accept` and at a socket's creation, edge-triggered, for both sides,
with a key that stays. It needs a key that does not change while tasks
take the descriptor in turn, which here is the seat of who waits: tokio
keys it by a `ScheduledIo` in a slab, which is the table of descriptors
again, and a descriptor the program made outside the driver is not
registered at all.
