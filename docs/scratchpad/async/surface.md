# The async function as the program sees it and as the checker makes it

Proposal for lang.md 2.5 and the `Machine` of 4.11. Research only: no file of the repository was changed. Written at `791ef0b8`.

Probes and measurements: file  (programs, errors seen, sizes). A number marked *measured* comes from `lus build --emit-ir` on a small program. A number marked *estimate* comes from the layout rule and was not run.

## 0. Summary

1. `Machine` has 11 fields today. It can have 8: drop `Needs`, drop `Cell`, drop `start` and `first`. The cell is indexed by the arguments.
2. A driver should see a task through `F: const Machine` and `args`, not through six loose parameters (`S, T, first, Asks, C, Kids`). `StepOf` takes the families without lambdas. `Capturable(Args)` goes away.
3. Split the cell. A child's slot holds a `Frame` (state and slots of its own children). Only a root task also has a result and a bell. *Measured*: a child that awaits a sleep takes 32 bytes today and 16 of them are a bell it never rings. *Estimate*: 1 byte after the split.
4. Slots are by callee, not by `await` site. Awaits are sequential, so two sites of one callee can share a slot. Later, slots of different callees share one area (a union), as Rust overlaps the futures of its variants. Without it the frame is the size of the whole static call tree. The `Slots` name hides this from every driver.
5. A `Future` stays a value. It is its arguments plus the `Pending` token, not a frame. `e.await` is accepted on any expression of type `Future(F, _)`. A call is the common case.
6. `await` may stand wherever its value is bound at once: a binding, a statement, the end of a block, the scrutinee of a `match`, the base of a `.field`. Anywhere else the error says: bind it first.
7. Recursion stays refused. The error names the way out: a loop over an explicit stack.
8. The diagnostics are rewritten: one error for one cause, the rule in the terms of the machine, and the fix as code.
9. An async function cannot be generic today: not in a type (`T: Type`), not in a machine (`F: const Machine`). Probes n1, n2, g2. The binders of sort `Type` and the keys become parameters of the machine, not part of `Args` (D10). A join, a race and `retry(f)` need it.
10. The probes found defects in the current compiler (child with arguments, child in a loop, child of another result type, position errors). They go to the compiler session as follow-ups (section 9).
11. Names: keep `Machine`, `Future`, `Pending`, `Args`, `Output`, `State`, `step`, `await`. Rename `Asks` to `Awaiting`, `Children` to `Slots`, `Kids` to `SlotAccess`, `begin` to `start`, `TaskCell` to `Frame` and `Root`. Section 8 gives the reasons.

Everything below that mentions `Later` waits for the session on requests and races. If `Later` disappears from the contract, each `Later` binder below disappears with it. Nothing else changes.

## 1. What the checker makes today

`lus_elab/src/machine.rs` writes eleven definitions for `name = async function ...`: `name#plain`, `#Args`, `#Frame`, `#Held`, `#State`, `#Output`, `#Children`, `#Kids`, `#Asks`, `#start`, `#step`, and `name#future`. The record `Machine` holds eight of them, plus `Needs`, `Cell`, `begin`. `#Frame`, `#Held` and `#plain` are internal and never reach a driver. That part is already right.

Measured sizes of `TaskCell`, in bytes (*measured*):

| task | size | what is in it |
|---|---|---|
| `leaf`: one sleep, a `u64` result | 32 | state 8, result 8, bell 16 |
| three `u64` arguments, one sleep | 56 | state 32, result 8, bell 16 |
| `parent1`: awaits `leaf` once | 64 | 32 own + one slot of 32 |
| `parent2`: awaits `leaf` twice, in a row | 96 | 32 own + two slots of 32 |
| `parent3`: awaits `leaf`, then `parent1` | 128 | 32 + 32 + 64 |
| `parent4`: awaits `parent3`, then `parent2` | 256 | 32 + 128 + 96 |

Two facts stand out. A slot repeats the whole `TaskCell`, so each child pays for a result field and a bell. And the size is the sum over every `await` site of the whole static call tree, not the depth of it.

## 2. Is every field of `Machine` needed?

Who reads each field today:

| field | program | driver | checker's proof |
|---|---|---|---|
| `Args` | yes: `Future(F, args)` | threads it | yes |
| `Output` | yes: reads the result after a join | threads it | yes |
| `State` | no | threads it | yes |
| `Needs` | no | **no one reads it** | no |
| `Cell` | yes: `memory.alloc(T = F.Cell(...))` | no | `Slot` |
| `Children`, `Kids` | no | threads them (`C`, `Kids`) | yes: layout and what a parked parent holds |
| `Asks` | no | threads it, and `park` asks `asks: Eq(Asks(current), .Some(want))` | yes: it types the reply |
| `start` | yes: indexes the cell type | threads it as `first` | yes |
| `begin` | no (`spawn` calls it) | no | gives the first state a value |
| `step` | no | calls it | yes |

### D1. The record has eight fields

**Proposed.**

```
Machine = * type { Machine(
    Args:       Type,
    Output:     function (args: 0 Args) -> Type,
    State:      function (Later, args: 0 Args) -> Type,
    Awaiting:   0 function (Later, args: 0 Args, state: 0 State(Later, args)) -> Option(Request(Later)),
    Slots:      function (Later, args: 0 Args) -> Type,
    SlotAccess: function (Later, args: 0 Args, at: Ref(Slots(Later, args)), state: 0 State(Later, args)) -> tracked Type,
    start:      function (Later, args: Args) -> (state: State(Later, args), filled: Filled(state),
                                                 fresh: Eq(Awaiting(args, state), .None)),
    step:       function (Later, hold, args: 0 Args) -> StepOf(...),   // D2
) }
```

- `Needs` goes. No driver or program reads it, and `machine.rs` only fills it. Add a field when a driver asks for one.
- `Cell` goes. It is a definition, not a datum: `Frame(F, Later, args) = ...` in `driver.lus` (D3). A record field is for what the checker must make and a library cannot derive.
- `start` (erased) and `first` go. The cell was indexed by the first *state*, so that the result type `T(first)` stays fixed while the state changes. For a `Machine` the result type is `Output(args)`. It never depends on a state, so the arguments fix it just as well. `begin` is renamed `start`, and it returns what the old `same` and the driver's `fresh: Eq(Asks(first), .None)` said: the state is the first one, so nothing is awaited yet.
- `Later`: see the note at the top.

**Why.** Every driver signature carries `first` and the six loose parameters. `park` takes 29 parameters and `spawn_step` 30. Six of each (`S`, `T`, `first`, `Asks`, `C`, `Kids`) are the machine, and `first` is in the type of nine of the others. In the tests I read, no task has a result type that depends on its first state (`PCount` in `a_parent_runs_a_child_in_its_slot` is `u64` for every state). A task written by hand is a `Machine` written by hand: it fills the same eight fields.

**What the projects do.** Rust's `Future` has one associated type (`Output`) and one method (`poll`). The state machine is anonymous. C++ gives the promise a handful of hooks and the frame stays the compiler's. Kotlin gives `Continuation<T>` one type parameter and one method. None of them exposes a type for each part of the proof. Luminus needs those types because its checker proves the driver and the task agree. The answer is to keep the types as fields and make the driver name them once (D2).

**Rejected.** Keeping `first` as a way to let the result type follow the first state. It is a generality no program uses, and it costs a parameter in every function of the driver.

**Changes.** lang.md 4.11, the bullet list of `Machine` and the paragraph on `TaskCell`. rationale.md 4.11, "A task's cell is fixed at the state it started with" and "The first state is an erased function, and `begin` builds it". std: `driver.lus` (`Machine`, `TaskCell`, `Slot`, `start_machine`, `spawn`). Compiler: `machine.rs` no longer writes `#start` as an erased function, and `Needs` is not written.

*Risk.* The cell type no longer names a state, so the checker's `Filled` and `Asks` facts at the first step come from `start`'s `filled` and `fresh`. This is a reading of the rules, not a run. The compiler session should try it on `a_parent_runs_a_child_in_its_slot` first.

### D2. A driver sees a task as `F` and `args`

**Proposed.** `StepOf(F, args)` is the type of a step, over the machine. It is written with the families as binders that take `args`, not as lambdas that capture it:

```
StepOf = function (Later, F: Machine, args: 0 F.Args) -> Type { function (at: Ref(Frame(...)), state, own: Own(...), got: Wake(...), thread, done, host, root) -> ... }
```

`step` is a field whose type mentions the fields above it, as `begin` does today. It cannot mention the record, so the field type spells the families by name. Driver functions (`park`, `reap`, `claim`, `finish`, `Running`, `Task`, `spawn_step`) take `F: const Machine` and `args` where they take `S, T, first, Asks, C, Kids` today. `spawn` already does.

**Why.** Today's `StepOf(Later, S, T, first, Asks, C, Kids)` is fed `function (state) { Output(args) }` and `function (at, state) { Kids(Later, args, at, state) }`. Each lambda captures `args`, which is why a step needs `Capturable(Args)` (lang.md 2.5, 3.8) and why `spawn` takes `args_capturable` and `capturable`. With `args` a binder, nothing is captured and the fact has no use. `F` is a key, so every call through it is direct, as through a `Driver`. Code size does not change: each `Type` binder is monomorphized today, and a task has one `(S, T, first, Asks, C, Kids)` for each machine, which is one `F`.

**Projects.** Rust passes the executor one type, `Future`, and `tokio::spawn<F: Future>` is monomorphized per future type. Same cost, same one parameter.

**Rejected.** `StepOf(F)` over the record, with `step` typed by it. A field cannot mention its own record.

**Changes.** lang.md 4.11, "The type of a step", "What a driver asks of a state", "The record of a driver". rationale.md 4.11, "`Capturable(Args)` is the step's, not the machine's" (its premise, that the step captures the arguments, is gone). std: `driver.lus`, `inline.lus`, `workers.lus`. This item is the contract session's to integrate. It needs one check from it: can a field of `Driver` have a binder `F: const Machine`? `Slot` and `spawn` take `F: Machine` and `F: const Machine`, so it very likely can.

### D3. A child's slot holds a frame, not a task

**Proposed.** Two types replace `TaskCell`:

```
Frame(F, Later, args) = (state: State(Later, args), slots: Slots(Later, args))
Root(F, Later, args)  = (frame: Frame(F, Later, args), result: Output(args), ended: Bell)
```

A program that spawns allocates a `Root`. A `Slot` holds a `Frame`. The step takes `at: Ref(Frame)` and `out: Ref(Output(args))` with `out_access: Access(out, .Uninit)`, and at `.Done` it gives `Access(out, .Init(value))`. The driver passes `out = at.result.ref` for a root. A parent passes a cell of its own step for a child, moves the value out at once and ends the cell.

**Why.** A child's result is moved out in the same call that gives it (`a_parent_runs_a_child_in_its_slot`: `move_out` right after `.Done`). A child's bell is written `.Bell(count = 0, waiter = 0)` and moved out again: nothing rings it. So each slot pays a result and a bell that no one uses. For `leaf` that is 24 of 32 bytes. Without them a leaf is its state alone, one byte of tag when nothing is kept. *Estimate* with the same layout rule: `leaf` 1, `parent1` 2, `parent2` 3, `parent3` 4, `parent4` 8 bytes, against 32, 64, 96, 128, 256 *measured*. A root adds `result` and 16 bytes of bell once, not at every level.

**Projects.** Rust's `Poll<Output>` is returned from `poll` and not stored in the future, so an inner call has no result field of its own. I did not check how C++ promises, Swift task contexts or Kotlin continuations place the result of an inner call.

**Rejected.** A bell for each cell so that any task can be joined. A child is never joined. It is awaited by its parent, which is stepped by whoever runs the parent.

**Changes.** lang.md 4.11, "The cell of a task", "Slots", "Bells"; the `Task` token names the root's address. rationale.md 4.11, "A task's cell...". std: `driver.lus` (`TaskCell`, `CellAfter`, `Slot`, `spawn`, `join`, `reap`, `claim`). The bell stays a token pair on the root, so `make_event`/`end_event` do not change.

### D3a. The tokens of a cell go in one record

**Proposed.** `Own(F, args, at, state)` is a tracked record of what a task owns between two steps: the access to the state, `Filled(state)`, the access to the empty result, and `SlotAccess`. `StepOf` takes `own` and gives `own` of the state after, as `CellAfter` does for its parts today.

**Why.** `StepOf` takes 11 parameters and `spawn_step` loops over 12 binders, four of them (`state, filled, slot, kids`) always together. `park`, `finish`, `reap` and `claim` repeat the four. A tracked record is erased: no byte, no instruction. This is taste more than a decision (section 10), but it removes about a third of the signatures of `driver.lus`.

## 3. A slot for each awaited child: bytes and what it forbids

Today each `await` on a future has its own slot in the parent's cell, side by side. Costs, from the table in section 1: a slot is a whole task cell (fixed by D3), and the total is the sum over sites. For a static call tree where `f` calls `g` `k` times in a row and `g` has size `s`, `size(f) = k·s` today. Over `d` levels, `k^d`. Rust overlaps the locals of different suspension points, and the 2026 goal on future memory keeps working on it because a nested `async fn` doubled in size ([rust#62958](https://github.com/rust-lang/rust/issues/62958), [project goal](https://goals.rust-lang.org/2026/async-future-memory-optimisation.html)). The same error costs a Luminus server one `Frame` of kilobytes for every connection.

### D4. Slots by callee now, a union of callees later

**Proposed, in two steps. Neither changes `Machine` or any driver.**

- *L1.* One slot for each distinct callee machine, not for each site. Awaits are sequential: a site's child ends (`.Done`, slot emptied) before the next site starts, and a site in a loop reuses its own slot already. The `Slot` of `driver.lus` was made for this: "a cell of `Slot(F = F, Later = Later)` holds a child at any arguments". *Measured size would be*: `parent2` 64 instead of 96. It is a change in `machine.rs` where `#Children` is built.
- *L2.* The slots of different callees share one area, as the variants of a Rust future do. Memory.lus already has it: "two cells of two types over the same bytes are read and written in turn, with no call: that is a union" (lang.md 2.10), and an indexed family has the layout of its largest constructor with no tag (lang.md 5). `Slots(Later, args)` becomes that union, and `SlotAccess` says which constructor is live in each state. Size is the largest live set, so a chain of sequential calls costs the deepest path, not the whole tree. The checker cannot compute `size` of a state over a generic `Later` (the probe on `size(parent1.Cell(...))` is stuck), so L2 asks one built-in form for the union of slots, like the cell of a local, which the checker already has.

**Why hide it.** `Slots` is opaque to every driver (D2). A driver never reads a slot, and a program never names one. The layout can improve without a change to the contract. This is the strongest reason to keep `Children`/`Kids` as fields of the record and not to expose their parts.

**Where parallel children come in.** A combinator that runs two children at once keeps two slots live. It is one `await` on the combinator's own machine, whose `Slots` holds both. The parent sees one child.

**What this layout makes impossible, by design.**
- Recursion (D6): a slot inside the cell it belongs to has no size.
- A future with progress of its own. A future is arguments only, so nothing runs until it is awaited or spawned (D5).
- Any state whose size depends on a runtime value. A cell is a closed number at the instance.

**Alternatives.**

| | frame of the callee | recursion | cost per call | who decides the size |
|---|---|---|---|---|
| Luminus slot (proposed) | in the parent's frame | refused | none | the checker, at the definition |
| Rust | the future is the frame, moved into place | `Box::pin` per level | none; `Pin` forbids moves after the first poll | rustc |
| C++20 | heap by default; elided only if the callee is inlined into a caller that sees its size | free (heap) | one `operator new` unless elided ([P2477R1](https://open-std.org/JTC1/SC22/WG21/docs/papers/2021/p2477r1.html): elision cannot be required) | the optimizer |
| Zig (0.5 to 0.10) | `@Frame(f)` provided by the caller, on its frame or an allocator | explicit allocation of the frame | none | the compiler |
| Swift | task allocator, a LIFO bump allocator over slabs (first slab inline in the task) | allowed, unbounded: Joe Groff calls it "the fundamental limitation" ([forum](https://forums.swift.org/t/why-stackless-async-await-for-swift/52785)) | a bump per call | runtime |
| Kotlin | one continuation object for each call that suspends, reused across its suspension points | free | one allocation per call | runtime |
| Go | a goroutine stack of 2 KB (adaptive since 1.19), copied when it grows ([go1.4](https://go.dev/doc/go1.4)) | free | copy on growth; the `g` is about 448 bytes | runtime |

Rust and Zig give the same answer as the slot: the callee's frame is part of the caller's. Swift and Go give up a static size to get recursion. C++ and Kotlin pay an allocation. The goal says no hidden call and no GC, so the slot is the only one of the three families that fits. Its cost is that the size is the largest path, which L2 makes true.

## 4. A future as a value

A `Future(F, first)` is `args` and a `Pending` token. It has no frame. A call builds one with a move of the arguments and runs nothing. This is unlike Rust, where the future is the whole state machine, `poll` needs it pinned, and moving it is `memcpy` of its full size.

### D5. The value stays. `.await` takes any expression of type `Future(F, _)`

**Proposed.**
- `Future(F, args)` exists as a value. It can be passed, returned, stored in a record or a `Vec`, and given to `spawn`, to a join or to a race (the other sessions' business).
- `e.await` accepts any `e` of type `Future(F, _)` with `F` known at the instance. `f(args).await` is the common case. `fut.await` on a variable is the same: the slot is that of `F` (D4), the arguments are the future's, and the `Pending` is consumed. Today `fut.await` on a parameter is LUS2043 and on a local `f = naps(); f.await` is eight copies of LUS2044 (probes g1, t1).
- Held across a stop, a future is kept as its arguments. `Pending` has no bytes.

**Why.** Without a value, every combinator would be a form of the language: `spawn f(x)`, `join { a(), b() }`, `select { ... }`. The rationale already rejects that: "a syntax that grows with the library". With a value of the size of its arguments, passing it costs a move of what the caller already built, nothing is allocated, and the frame appears where the future runs. What "await where you call" alone could not do is `retry(f)`: a function that takes work and runs it again.

**What each choice costs.**

| choice | what the program can write | cost |
|---|---|---|
| no future value: `await` at the call only | sequential code and `spawn` as a form | each combinator a form; no `retry`, no helper that builds work and returns it |
| value, awaitable at the call only (today, with `spawn` taking the value) | the above plus `spawn(fut)` | `fut.await` refused; a function that builds a future for its caller can only hand it to `spawn` |
| value, `.await` on any future (proposed) | the above plus helpers and combinators that take futures | one more rule for the slot: `F` must be known where the `await` stands |

**The one trap.** A future does not start when it is built. An LLM that knows JavaScript expects `a = fetch(x); b = fetch(y);` to have both running. In Rust and here they do not. `Pending` already makes the mistake loud: a future never awaited or spawned is LUS4001. The error text should say so (section 6).

**Projects.** Rust, C++ (a coroutine object), Kotlin (`Deferred`) all have a first-class handle and pay for it: the size of the whole frame moved, `Pin`, an allocation, lifetime hazards (Clang added `coro_lifetimebound` for them, [RFC](https://discourse.llvm.org/t/rfc-lifetime-bound-check-for-parameters-of-coroutines/74253)). Swift's child tasks have no handle on purpose: no reference can escape the scope, which is what makes them cheap ([SE-0304](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0304-structured-concurrency.md)). Luminus has the Swift property for the frame (it lives in a slot) and the Rust property for the call (it is a value). The two do not meet, because the value holds no frame.

**Rejected.** A handle for the running task that the parent can hold and await later (`Deferred`, `JoinHandle`). It needs a frame that outlives the call that made it, so a heap cell, which `spawn` already provides explicitly when the program wants it.

**Changes.** lang.md 2.5, bullet "`e.await`": "On a future, `e` is any expression of a `Future` type". rationale.md 2.5: "A call of an async function builds a future and runs nothing" gains the sentence on what a value is. Compiler: the `await` on a future reads the arguments from the value, not from a call node (probe g1).

## 5. Where an `await` may stand

Today: "as the value of a statement, at the end of a block, or in a branch of a `match` or the body of a `loop` that is one" (LUS2043). Probes show what this rules out: `x = pair().await.a`, `match r.await { ... }`, `leaf().await + 1`, and a body that is only `leaf().await`. rationale.md 2.5 gives `f().await.x` as the reason for the postfix form, and `f().await.x` is refused.

### D6. An `await` is a binding in disguise

**Proposed.** An `await` may stand where its value is bound at once, with nothing evaluated before it in the same expression:

1. as the value of a binding or a statement: `x = e.await;`, `e.await;`;
2. at the end of a block, including a body that is only `e.await`;
3. as the scrutinee of a `match`: `match e.await { ... }`;
4. as the base of a projection chain: `e.await.field`, `e.await.a.b`;
5. in a branch of a `match` and the body of a `loop` that are themselves positions 1 to 3.

Anywhere else it is LUS2043, and the error says to bind it first.

**Why.** The state keeps "what the code after it reads by name". An await inside `f(a(), g().await)` has to keep the value of `a()` across the stop, and that value has no name. Keeping it is a hidden spill, which may hold a token. Rust, C++ and Kotlin spill silently. Here a reader must see what the state holds. Positions 3 and 4 have nothing evaluated before the `await`, so the rewrite to `t = e.await; match t {...}` is exact and nothing is spilled. They are also what an LLM writes first (`match r.await`, `x.await.field`), and they are what the rationale already promised.

**Rejected.** (a) Any expression position, with silent spills: the hidden spill is a hidden keep. (b) Only positions 1 and 2, today's rule in practice: refuses what its own rationale defends.

**Changes.** lang.md 2.5, "Where it stands". rationale.md 2.5, "`await` is postfix": say that positions 3 and 4 are why. Compiler: positions 2, 3, 4 are probes i2, m1, m2, k1.

## 6. What a stop keeps and cannot keep

The rule stays (lang.md 2.5, "What a stop keeps"): the state keeps what the code after reads by name, the tokens nothing used, what the request names, and, erased, every fact. A kept fact costs nothing that runs. Rust keeps locals live across a yield by liveness and shares slots of locals never live together ([rustc coroutine layout](https://doc.rust-lang.org/stable/nightly-rustc/rustc_mir_transform/coroutine/layout/index.html)). Luminus keeps by name, which is the same set and is what a reader can check. Luminus has the extra step of keeping facts. No project does that. It is what lets `.Yes = 0 < left` before an `await` still prove `left - 1` after it.

What a stop costs at run time, per `await` that stops: a read of the state tag and a jump; a move of the kept values out of the cell at entry and back at the stop (one `memcpy` of the size of the kept values, twice); a return of a `Step` by value (12 scalar words in the emitted IR, about 96 bytes); no allocation. A kept value of class `*` that is large, an array held by value, is `memcpy`ed twice at every stop; the program keeps it behind a `Ref` to avoid it. *The instruction counts were not measured.* The sizes and the shape of the return type are from the IR of `a_child_awaited_twice`.

### D7. A stop that cannot keep: the three errors

Three things cannot be kept (LUS2044 today): a value of the driver's `Later`, a token in a field of a record, and a type that names what the driver gives (`Host`, `Mask`, the thread).

**Proposed.** One error for each, each with the code to write instead:

```
error[LUS2044]: `r` cannot live across this `await`: it holds the driver's `Later`
  --> main.lus:14:5
   = why: the driver chooses what a `Later` is, so the state of this task can keep it only erased
   = fix: use `r` before the `await`, or ask for it again with `.Resume` after
   = rule: lang.md 2.5, "What a stop cannot keep"
```

```
error[LUS2044]: `f` cannot live across this `await`: its field `f.access` is a token
  = why: the state keeps tokens by name, and a token inside a record has no name of its own
  = fix: take the record apart before the `await`: `.Conn(socket = s, access = a) = f;`
```

```
error[LUS2044]: `host` cannot live across this `await`: the driver gives it again at each step
  = why: a step starts with the `Host` the driver holds, at the trace it holds
  = fix: do not name `host` after the `await`; the body names it again where it resumes
```

The text names the variable, the field, and the line of the `await`. The same cause is reported once, not once for each state it reaches (probe t1 prints the same error eight times for one `await`).

**An open question for the compiler.** Is "a token in a field of a record" a limit of the layout, or only of the way the checker counts uses by path (lang.md 2.10)? A state could hold the record whole, with its tokens, and the use after the stop would be counted on the path. If so the restriction can go and the error with it. This was not tested. The mechanical fix (take it apart) stays valid in the meantime.

### D8. An `await` that cannot stand: the five errors

LUS2043 has one text today for four causes. It reads "an `await` stands as the value of a statement, at the end of a block, or in a branch of a `match` or the body of a `loop` that is one: in the start value of a loop's state, a lambda or an expression no state of the machine can stand". A model reads a list and guesses which item is the cause.

**Proposed.** One text for each cause:

| cause | text, after `error[LUS2043]: ` |
|---|---|
| outside an async body | ``` `await` outside an async function: `outside` is not `async`. An `await` stops the task, and only an async function has a state to stop in. Write `outside = async function ...`, or call it from one.``` |
| in an expression | ``` `await` inside an expression: the task stops here, and what is evaluated before it would have to be kept with no name. Bind it first: `x = g().await; f(a(), x)`.``` |
| in a lambda | ``` `await` inside a lambda: a lambda is a code address with no state of its own, so it cannot stop. Await before the lambda and pass the value in.``` |
| in the start value of a loop | ``` `await` in the start value of a loop: the loop has not begun, so no turn of it can stop. Bind it before the loop: `first = e.await; loop (x = first) { ... }`.``` |
| an async function awaits itself | ``` `ping` awaits itself, through `pong`: its frame would hold a slot for its own frame, which has no size. Write the recursion as a loop over a `Vec` of pending work.``` |

Each error carries the line of the `await` and the section: `lang.md 2.5`. The `not checked:` lines (13 for each failing async function) and the cascade that follows the first error (probe g2: 13 errors for one cause) are suppressed once the cause is reported: the parts of the machine are not checked because the body is not.

A future left on the floor (LUS4001) gets a text of its own:

```
error[LUS4001]: `fut` is a future that was never awaited or spawned
   = why: calling an async function runs nothing; the work starts where the future is awaited or given to `spawn`
   = fix: `x = fut.await;` or `driver.spawn(fut, ...)`
```

## 7. Recursion

### D9. An async function does not call itself. The way out is a loop

**Proposed.** The rule stays: `self(args).await` and a cycle through other async functions are errors (LUS2043 today, cause row 5 above). The text points to a loop over an explicit stack of work, which is what C does:

```
// instead of: walk(dir).await in the body of walk
loop (stack: Vec(Path) = .., ...) { dir = pop(stack) else ...; names = list(dir).await; push(stack, names); self(...) }
```

**Why.** A slot inside its own frame has no size. Every other way out puts the frame somewhere the program did not write: Rust's `Box::pin(fib(n - 1)).await` allocates per level ([1.77 notes](https://blog.rust-lang.org/2024/03/21/Rust-1.77.0/)), Zig's old async needed `allocator.create(@Frame(fib))` and could fail with `OutOfMemory` ([zig#1639](https://github.com/ziglang/zig/issues/1639)), Swift lets it grow without bound and calls that its fundamental limitation, Kotlin and C++ allocate each frame. The goal rules out the hidden allocation, and Zig's own 0.11 notes list "async function pointers preventing the stack size from being known" as unsolved when they removed the feature ([zig commit 40d11cc](https://git.medv.io/zig/commit/40d11cc25a469dc6bb0f9fbba4d05e7210a23b3f.html)).

**Rejected, and deferred.** An explicit box: `walk` declared before its body, and the recursive call written `spawn` into a cell the program allocated. The allocation is visible and the frame has a size (the cell holds a `Ref`). It needs a forward declaration of an async function (LUS0005 refuses it) and a cycle among the generated `State`, `Slots` and `Args`. No program in the tests or in the goal needs it, and a loop does the same work. Reopen when a program cannot be written as a loop.

### D10. Async functions are generic: types and keys are parameters of the machine

**What is wrong.** `ident = async function (T: * Type, x: T) -> T { ... }` fails with LUS2006 (universe levels form a cycle), LUS4028 and LUS4005 (probes n1, n2). `async function (F: const Machine, a: F.Args)` fails the same way (probe g2). So an async function is monomorphic. A generic helper, `read_all(T)`, a `join` of two futures, a race with a timeout and `retry(f)` cannot be written in the library. Each would have to be a form of the checker, which the rationale rejects ("a syntax that grows with the library"). An LLM reaches for them first.

**Why it fails.** `#Args` is the tuple of all the parameters, so it holds `T: Type`. `Machine` is a record of types, so it lives one universe above the `Args` of its own machine, and `Machine.Args: Type` closes the cycle.

**Proposed.** The leading binders of sort `Type`, and every `const` binder, are parameters of the machine, not fields of `Args`. A key is known where the machine is used (lang.md 2.15), so the machine of `ident` at `T = u64` is a machine, and `ident` is a function from keys to a machine, as `Vec` is a function from `T` to a type. A call writes the keys with the arguments, by name, as any generic call does: `ident(T = u64, x = 5)`. The checker splits them: the keys pick the machine, the rest are `Args`. The machine is derived once for each instance, as a generic function is compiled once for each instance (lang.md 5). `F: const Machine` is the same: `join(F = a, G = b, ...)` picks the machine of the join.

**What it costs.** One new case in `machine.rs`: the eleven parts are functions of the keys. The rule "`async` stands before the `function` of a definition of the top level" stays. LUS0005 stays for forward declarations (D9).

**Projects.** Rust: `async fn` is generic like any function, and `impl Future` is one type for each instance. Kotlin: `suspend fun <T>` is generic. C++: a coroutine template is instantiated for each type. Zig: comptime parameters are part of the function. All four have generic async. It is not a feature to argue about. It is a gap.

**Rejected.** Combinators as forms of the checker. It makes the language grow with the library, and each form needs its own rule for slots.

**Changes.** lang.md 2.5, "Async functions": the first sentence ("`name = async function (binders) -> T`, a `Machine`") says a key binder is a parameter of the machine. lang.md 4.11: "`Machine`". std: none. Whether `join`, a race and a scope are written this way is for the tasks session. I did not test the compiler side of D10.

## 8. Names

An LLM guesses a name from the common vocabulary of the field. A name changes only when the common word is better or when today's word means something else elsewhere.

| today | proposed | reason |
|---|---|---|
| `Machine` | keep | "state machine" is what Rust and Kotlin docs call exactly this lowering. `Coroutine` is the C++ word and would suggest a stack |
| `Future` | keep | it is awaited, lazy and runs nothing until polled or spawned, as Rust's |
| `Pending` | keep | JavaScript's sense: not settled yet. Rust's `Poll::Pending` is another thing, but a program rarely writes the token |
| `Args`, `Output`, `State` | keep | `Output` is Rust's `Future::Output` |
| `Asks` | `Awaiting` | `Asks` reads as the task asking a question. What it is: what the task waits on in a state, which is what `await` says |
| `Children`, `Kids` | `Slots`, `SlotAccess` | `Slot` is already the word of the doc. `Kids` is a name no field uses, and `SlotAccess` says it is the access the task holds of its slots |
| `begin` (and `start`) | `start` | one is left (D1). "start" is what a reader expects of the first state |
| `TaskCell` | `Frame` (embedded) and `Root` (allocated to spawn) | "frame" is what C++, Zig, Swift and Go all call it. `Task` is taken by the driver's handle |
| `step` | keep | see the taste list |
| `Slot` | keep | it is the word |
| `Wake` | keep | `Resume` is taken by a request |

One collision to flag for the contract session: the driver's handle `Task` shares a word with the common name for what `spawn` runs. `JoinHandle` is the name of Rust, Tokio and Java for it, and is what an LLM writes. The session that owns it decides.

## 9. Findings for the compiler session

The probes in  show defects in what exists. None needs a language change. They bear on D5 and D6, and on the claim that a child can be awaited at all.

| # | probe | what happens |
|---|---|---|
| P1 | h5, j1, j3 | a child with a parameter, `leaf(n = 5).await`: LUS9003 "a function got the wrong number of arguments". Every build test awaits a child with no parameters |
| P2 | k2, k3, k5 | a child whose result type differs from the parent's: LUS2001 `Ref(a2#Output(args#))` against `Ref(pair#Output(a#0))`. The generated code seems to move the child's result into the parent's result slot |
| P3 | g4, i7 | a child awaited in a `loop`: LUS2020, LUS2024, LUS2001 |
| P4 | i2, j5 | a body that is only `child().await`: LUS2043, though "at the end of a block" is allowed |
| P5 | k1, m1, m2 | `e.await.field` and `match e.await {...}`: LUS2043 (D6 admits both) |
| P6 | g1, t1 | `fut.await` on a variable: LUS2043 on a parameter and eight copies of LUS2044 on a local |
| P7 | g2, n1, n2 | an async function with `F: const Machine` or `T: Type`: LUS2006 universe cycle, then more errors (D10) |

P1, P2 and P3 mean that a parent with a child works only in the narrow case the tests cover. The session on the compiler should start there.

P7 (generic async functions) is D10.

## 10. Taste, kept short

- `step` against `resume`. C++ and Zig say `resume`, Rust says `poll`. `step` is already everywhere in the docs. Keep.
- `Own` as a record of four tokens (D3a) against four loose parameters.
- `Awaiting` against `Waits`. `Waits` is taken by descriptors.
- Keep `Wake` and `Wake.Start`/`.Replied`: its shape is for the requests session.
- D3a, the `Own` record, is the most taste of the decisions.

## 11. The settled rules: what I found

The user lifted the limit on the four settled rules. I looked at each from this area. I have an argument for none of them, and I say why, so the list is a result and not a silence.

- **`await` is postfix after a dot.** Keep. The one objective problem is that the rule as written did not hold: `f().await.x` and `match e.await` are refused (P5). D6 makes it hold. The alternatives lose: a prefix `await f().x` means `await (f().x)` in JavaScript and Python, and Kotlin has no keyword at all, so a suspension is invisible at the call. Rust chose the same postfix form for the same chain-reading reason, and nothing since has made it worse.
- **The checker guarantees safety only, never liveness.** Keep. In this area the one place liveness could enter is a task that never stops or never ends. The `Pending` token already catches the one case a checker can see, a future that is never run (LUS4001). A proof that a task ends is `fuel` or a measure on a loop (lang.md 2.8, 2.14), and that already works through an `await` (`a_task_sleeps_in_a_loop`). Nothing here asks for more.
- **A step never holds `Blocking`.** Keep, with one cost to measure and not to argue. A request on `inline` is built (a `Leaf` of up to 80 bytes, a `Step` of about 96 bytes returned by value, measured in the emitted IR), matched in `submit`, performed, and its reply built and read back. A direct blocking call would be one call. The cost is the price of "the same body runs on `inline` and on `threads`" and of "asynchronous is not concurrent". Both are worth it: the other choice makes a body that blocks on one driver and not on another. Because the driver is a key, every call is direct, so LLVM can see step, `submit` and `perform` together and drop the encoding. Whether it does is a measurement. The session that measures steps owns it. If it does not, the answer is a smaller `Step` and `Request` for the common case, not a `Blocking` in the step.
- **The trace of effects lives in `Host(done)`.** Keep. In this area a stop keeps no `done` and the step gives back what it did (lang.md 2.5, "The trace"). D2 touches it only by moving `done` and `host` through `StepOf` as they are.

Rules of lang.md that this proposal changes, with the reason in the section named: the first bullet of 2.5 "A call" (D5), "Where it stands" (D6), "What a stop cannot keep" (D7), "Recursion" (D9), the first sentence of "Async functions" (D10), and 4.11 `Machine`, the cell, the slots and the type of a step (D1 to D4).

## 12. Changes, section by section

**lang.md 2.5** "Async functions": the first bullet (what a call gives) says `Future` is its arguments. "`e.await`": any expression of a `Future` type. "Where it stands": the five positions of D6. "What a stop cannot keep": three causes with their errors (D7). "Recursion": the loop instead.
**lang.md 4.11**: the bullet list of `Machine` (eight fields); "The cell of a task" (`Frame`, `Root`); "The type of a step" (over `F` and `args`, with `Own`); "Slots" (by callee, then a union); "What a driver asks of a state" and "The record of a driver" (D2, for the contract session).
**rationale.md 2.5**: the postfix paragraph (why 3 and 4 of D6), the future paragraph (a value is arguments), the recursion paragraph (the loop as the way out, the box deferred).
**rationale.md 4.11**: "A task's cell is fixed at the state it started with" and "The first state is an erased function" (D1), "`Capturable(Args)` is the step's" (D2), a new paragraph on slots by callee (D4) and on the frame (D3).
**std/driver.lus**: `Machine`, `Slot`, `Frame`, `Root`, `Future`, `Pending`, `StepOf`, `CellAfter`, `step_child`, `step_machine`, `start_machine`, `spawn`, `join`. `inline.lus` and `workers.lus` follow the new `StepOf`.
**Compiler**: `machine.rs` (no `Needs`, no `#start`, `#Children` by callee, `Frame` and `Root`), `codes.rs` for the five texts.
