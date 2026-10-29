# Machine notes: `async function` and `await` in the compiler

Where the sections from "The four things after the first program" on
differ from the ones before them (the `Machine` record, what is not done),
they are what stands.

Stage 2 of 7g. The compiler accepts `name = async function (...) -> R { ...
e.await ... }` and lowers it to a step of the type `StepOf` of
`std/driver.lus`. The program of `tasks_on_the_inline_driver`, rewritten
with `async function` and `await`, checks in `lus_core` and `lus_kernel`,
builds, and prints the six lines with exit 0. The stage is not killed.

## What there is

- `std/driver.lus`: `Machine`, the record of 7g Q1, adapted (below).
- `compiler/crates/lus_syntax`: the reserved words `async` and `await`;
  `Expr::Async`, `Expr::Await`; `Expr::Machine` and `Expr::Core`, which
  only the checker's trees hold; `MachinePart`. The parser writes seven
  definitions before each `name = async function ...;`: `name#plain`,
  `name#Frame`, `name#Held`, `name#State`, `name#Output`, `name#Asks`,
  `name#step`. A name with `#` is none a source can write.
- `compiler/crates/lus_elab/src/machine.rs`: the lowering. Hooks in
  `top.rs` (`item_statement`, `machine_part`), `expr.rs` (`infer`),
  `ctx.rs` (the tree read in place of the module's, the origins kept
  apart by tree), `inductive.rs` (`definition_item`), `lookup.rs`
  (`root_part` reads a path of a built tree by its text).
- Fixtures:
  - `build/tasks_written_with_await`: naps and race as async functions,
    spawned on `inline` through a generic `spawn_on_inline(F: const
    Machine, ...)`. Same output as the hand-written fixture.
  - `build/a_state_keeps_what_lives_across_an_await`: a parameter and a
    transparent binding live across two awaits; the result reads both.
  - `check/fail/an_await_where_no_state_stands`: an `await` outside an
    async body, and one in a loop (LUS0005).
- The generated step of naps is the hand-written `naps` but for names.
  The `.rir` of the two differ in three lines: `Nap` is `naps#Frame`,
  `Fresh/Once/Twice` are `Start/Await1/Await2`. The generated step is a
  lambda that `naps#step` gives, so there is one extra call that returns
  a code address, and its first argument loses `nonnull`.

## The decision: where the lowering lives

The lowering lives in the elaborator, as definitions it builds as trees
and then elaborates as any definition. Nothing is a new core form;
`lus_core`, `lus_kernel` and `lus_backend` are unchanged.

1. `name#plain` is the body as written, in a plain function over the
   driver's `Later` and `Block`, the parameters, a function `perform#`
   that answers a request, and what the driver gives (`thread`, `host`,
   `root`, `may`). `pat = e.await;` is a marker, then `(reply = reply#k)
   = perform#(want = e); pat = reply#k;`. This is "the body is checked as
   any body" of 2b, literally: a real definition, checked by the passes
   and the kernel.
2. At each marker the checker notes the scope: every local with its type
   and value, and the tokens nothing used yet.
3. After `name#plain` is defined, the request of each await is read off
   the call of `perform#` in its final body, where the checker settled
   every argument the program left out.
4. From these, each await gets a state (below), and the other parts are
   built as trees: a `type` for the frame, functions for the rest, and the
   record. The types of what a state keeps are the plain function's own
   terms, re-read in the new scope (`Expr::Core`, `Reaching`).
5. The step is the body cut at each await. Each await ends its block: the
   statements after a `match` that holds an await are written again into
   each branch. A resumption is a branch of the step's `match` on the
   frame, with the rest of the body after the await.

Why: rustc lowers on typed MIR after borrowck, Kotlin on bytecode after
codegen, Zig stage1 from its typed IR (sources below). All three need
the type of each saved local, which only the checker knows. Here the
checker is also the only trusted part, and the kernel must see the
result: so the lowering writes source-level trees the elaborator checks,
and the kernel checks again. The transform is untrusted, as rustc's is
not re-borrowchecked but is only an optimisation pass; here a wrong
lowering is refused, never accepted.

Rejected:

- A pass on core terms before the backend (rustc's place). The core is
  fully explicit: casts, decided holes, moves of tokens, the `cell` the
  token search builds. Writing a step in core by hand means writing all
  of that, and the kernel must accept it. The elaborator already writes
  it from a tree.
- A purely syntactic transform at parse time. The state needs the types
  of the saved locals and of the unnamed tokens, which the text does not
  give.
- Requiring the program to write the types of what crosses an await, as
  a `loop` writes its state. 2b derives the state; this keeps it so.
- Re-elaborating the request erased at the marker. That fixed the leaf a
  `.Resume(rest)` keeps to an unnamed variable before the checker had
  settled it; the call's own argument has the concrete leaf.

## What a state keeps

For each await, read off the plain function's scope there:

- every local the code after it reads by name, as it is held;
- every token nothing used yet (found again after the stop by type);
- what the request names that is not kept otherwise: erased, behind
  `function (u: Unit) -> T`; and a value of the driver's `Later(kept)`
  through `hold` (below);
- every erased local the types of those name, erased, inferred at the
  stop and left unnamed after it.

What the driver gives (`Host`, the `Mask`, `Block#(thread)`, `thread`)
is never kept; it is found again. A transparent binding is read through
its value in types, and kept as a field where the code after reads it.

The state is `name#State(Later#) = State(frame: name#Frame, held:
name#Held(Later#, frame))`. `name#Frame` is closed: a constructor per
await, and `Start` with the parameters. `name#Held` is a function to `0
Type`. So the layout is the frame's, whatever the driver.

## What nearly killed the stage

Neither kill condition happened, but four findings each forced a design
change, and two of them are rules of the language.

1. **The order of elaboration gives `F.State` before the body only if the
   body is checked first.** It is: `name#plain` is the first definition,
   and the state's types come from it. Definitions are elaborated in
   source order, so `F.State` is known to everything after `F`, as any
   constant's projection is. A signature before `F` that names `F.State`
   would need a forward declaration of `F`, as for any constant. Not
   tried.
2. **A type of several constructors with a parameter that names a
   variable has no layout in the kernel.** `size.rs` `several` refuses:
   whether a constructor holds nothing, and so the tag, may change with
   the parameter. The core decides some of these where the kernel does
   not (a `Filled` proof of a nullary constructor of such a type is
   accepted by `lus_core` and refused by `lus_kernel`: LUS7001). So the
   state is a one-constructor record over `Later` with a closed frame.
   That is the right layout anyway: the frame is the machine's, `Later`
   is erased.
3. **A state generic in the driver's `Later` cannot keep a kept leaf by
   itself.** The hand-written race keeps `rest: 0 function (u: Unit) ->
   Kept(...)`: the lambda captures `rest`, and the capture rule (lang.md
   2.5, 3.8) asks that what a lambda captures hold only objective facts.
   With `Kept` known, it does. With `Later` a variable, it is not decided
   (LUS4028), and `Objective(Kept(leaf))` is false (the leaf holds an
   `Access`), so no fact can be given. Fixed by `hold`: the step takes,
   erased, a function the driver writes where its `Later` is known:
   `hold: function (kept: 0 Leaf, rest: 0 Later(kept)) -> (get: 0
   function (u: Unit) -> Later(kept), same: Eq(get(.Unit), rest))`. It
   costs nothing at run time. `inline`'s is `function (kept, rest = rest)
   { (function (u) { rest }, .Refl) }`.
4. **A value of `Later` kept in the program across an await is refused.**
   Its layout is the driver's. A race whose loser is kept in a local and
   resumed two awaits later must keep it erased in the request (as
   `.Resume` does) or not at all.

Smaller findings:

- `Later` must range over `function (kept: 0 Leaf) -> 1 Type` in the
  machine: what a driver keeps is a value in the program, never a fact.
- The plain body binds the reply to a variable by a pattern before the
  program's pattern reads it, as the step does: then a `match` on it is
  read as the step reads it.
- A path from a root in a built tree is no node the graph read; it is
  read by its text, as a module the file reaches or one before it.
- Unnamed erased fields of a pattern cannot be reached by a path
  (`answer.second`), so whatever a state keeps without a name is a token
  (found) or an erased value inferred from the types around it.

## How `Machine` differs from 7g Q1

```
pub Machine = * type {
    pub Machine(
        State: function (Later: function (kept: 0 Leaf) -> 1 Type) -> Type,
        Needs: tracked Type,
        Output: function (Later: ...) -> function (state: State(Later)) -> Type,
        Cell: function (Later: ...) -> function (first: 0 State(Later)) -> Type,
        Asks: 0 function (Later: ..., state: State(Later)) -> Option(Request(Later)),
        step: function (Block, Later, hold, first: 0 State(Later))
            -> StepOf(Block, Output(Later), first, function (state) { Asks(state, Later = Later) }),
    ),
};
```

- Every field is over `Later`, which stage 1 made a former of the driver
  after 7g was written: a request names it, so the state may.
- `Asks` is a field: `StepOf` and `spawn` ask it of a step.
- `Cell` is `TaskCell(Output(Later), first)`: the saved locals live in
  the state, as rustc's variants, not in room after the three fields.
- `Needs` is `Unit` for every body this stage accepts: the body's `may` is
  `Block#(thread)`, opaque, so no body can use a `Blocking`.
- `Output` and `Cell` are curried, so `F.Output(Kept)` is the `T` of
  `TaskCell`. `Asks` is not: a curried erased field made the kernel refuse
  the lambda that fills it (a lambda in a runtime position is typed as
  running, against `0 function`). Not chased further.
- A generic program reaches the step through `F: const Machine`. The
  record has a `Type` field, so it is a key or nothing, and `naps.step(...)`
  in runtime code has no layout (LUS6002), as the design says.

## What is not done

- **`await` on a `Future`.** Only the `Request` rule is in. A child's
  machine nested in its parent needs the child's cell at an address in
  the parent's state, since `StepOf` takes `at: Ref(TaskCell(T, first))`.
  A field of a sum type has no address (2.10), so the frame cannot hold
  it. A way that fits: `TaskCell` gains a field `frame: F` of the child
  cells, one per await on a future (Zig's embedding, no overlap), cut at
  spawn and lent to each step. That changes `StepOf`, `spawn`, `inline`
  and `workers`. `Future` and `Pending` are not added, since nothing
  would use them. `driver.sleep(short).await` is written here as
  `.One(leaf = .Sleep(duration = short)).await`, which is what a leaf of 2b is
  once inlined.
- **A request built by a call.** A call that makes a `Request` is an
  action (rule 6 of 1.3): it is bound in front of its statement, and the
  reply's type is `Reply(x)` of that opaque `x`. So `.One(answer = ...) =
  sleep(duration = short).await`, with `sleep` a plain function, is
  refused in the body itself: the pattern cannot refute `.Any`,
  `.Resume`, `.Cancel` (LUS2014). The same holds in a plain function
  that calls a performer. Leaves as async functions (2b) need the
  `Future` rule; a leaf as a plain function would need its result to say
  the request it built (an equation), as `Answer` is indexed by its
  leaf.
- **`await` in a `loop`, a lambda, an `else` or an expression**: LUS0005.
  A loop needs its state saved across the stop and re-entered, which 2b
  describes and this does not do.
- **A result that names a parameter**: refused. The slot is
  `T(first)`, and a later state does not hold the parameters `first`
  started with, nor an equation to them.
- **Code size**: the statements after a `match` that holds an await are
  copied into each branch. A join state would avoid it.
- **A transparent binding kept as a field** loses its value: the code
  after reads the field, not the definition.
- **A token whose type a branch refined**: the state's type is the one at
  the plain function's merge; a stop inside the branch may see another.
  Not met.
- **Built trees are leaked** (`Box::leak`), one per async function and
  run, since the core's origins point into them for the life of the
  process.
- **Diagnostics** of a part point at the async function; of the body, at
  the body. A failed body lists each part as not checked.
- **Error codes**: LUS0005 and LUS2002 are reused. New codes need a row in
  lang.md section 8 (a test reads it); proposed below.

## lang.md changes

- **2.1, reserved words**: add `async` and `await`. `await` stands after
  a dot only, as `ref` and `deref` do.
  - Rationale (2.1): the words of Rust, Swift, JavaScript, Python, C#;
    2b, "the words, and what was rejected".
  - Rationale (2.5), the postfix form: `e.await` has no precedence
    question, `f().await.x` reads in the order it runs, where the prefix
    `await f().x` means `await (f().x)` in JavaScript and Python, and a
    chain needs no parentheses. Rejected: the prefix `await e`, familiar,
    for that ambiguity; `await(e)`, a prefix with parentheses, which looks
    like the application of something that is no term of the core.
- **2.5, Functions**, after the bullet on `0 function` and `tracked
  function`, add:
  > `name = async function (binders) -> T { body }` is a definition of
  > the top level, and its value is a `Machine` of `driver.lus`: the
  > checker makes the states of the body, what it waits on in each, and
  > its step. The body is checked as any body, with `e.await` the reply
  > to the request `e`, of type `Reply(e)`, or the result of the future
  > `e`. The form is `e.await`, after any postfix expression, where a
  > projection or a constructor's fields stand; `await` is a reserved
  > word, so no field is named `await`. An `await` stands as the
  > value of a statement, at the end of a block, or in a branch of a
  > `match` or the body of a `loop` that is one, in the body of an async
  > function, and nowhere else (LUS0005): not in the start value of a
  > loop's state. `T` names no parameter.
  >
  > The state after an `await` keeps what the code after it reads by
  > name, the tokens nothing used yet, and what the request names; what
  > the driver gives a step, its `Host`, its `Mask`, its `Block` and the
  > thread, is found again after it and never kept. It keeps, erased,
  > every fact the checker holds of what it keeps: each hypothesis whose
  > type is a fact of numbers (3.1) naming only kept values, and the
  > definition of each kept local bound to a value, as an equation. A stop
  > decides each fact again where it stands (3.1, "When"), and the code
  > after the stop reads them as hypotheses.
  >
  > A `loop` that holds an `await` is written again where a stop resumes,
  > at the top of the step's branch, with the resumed turn as its first:
  > its states start from what the state kept, and the turn's first `self`
  > owes the loop's measure as any turn does, proved from the kept facts. A value of the
  > driver's `Later` is kept only erased, behind the driver's `hold`,
  > since its layout is the driver's (LUS2002).
  - Rationale (2.5): the state is derived from the checked body, as
    rustc derives a coroutine's layout from typed MIR and Kotlin spills
    from typed bytecode; what the checker cannot lay out is refused, not
    boxed. The body is checked once, as written; the step is checked
    again by the kernel. The facts are kept because a stop must not lose
    what the code after it was checked under, and they cost nothing: a fact
    has no bytes. Rejected for a loop: writing it again inside the resumed
    turn, which binds again names the turn already has; `unbounded` on it,
    which makes the step a definition that may not end, which no type can
    mention. Rejected: a state the program writes (as a
    `loop` does), since 2b derives it; a lowering on core terms, since
    the core is fully explicit and the kernel would check a hand-built
    term.
- **4.x, driver.lus, `Machine`**: the record above, with the rule
  "`Later` ranges over `function (kept: 0 Leaf) -> 1 Type`: what a driver
  keeps is in the program". And `hold`: "a step that keeps a value of
  `Later` erased gets, from the driver, a function that keeps it behind a
  function of `Unit`, with its equation."
  - Rationale: a step generic in `Later` cannot capture a value of it,
    since what it captures must hold objective facts and nothing says so
    of a variable (3.8); the driver knows its `Later` and writes the
    lambda once. Rejected: an `Objective(Later(kept))` premise, false for
    `inline`'s `Kept`, which holds a leaf with an `Access`; a state over a
    fixed `Later`, since the body names no driver.
- **Section 8, errors** (proposed, not added): LUS2043 "an `await` where
  no async body stops" for LUS0005 here; LUS2044 "what lives across an
  `await` cannot be kept" for LUS2002 here.
- **Section 5 / 2.10, layout**: the kernel's rule that a type of several
  constructors over a parameter that names a variable has no layout,
  which the core does not always follow (finding 2), should be stated,
  and the two checkers brought to one reading. Not changed here.

## Follow-ups outside this stage

- `docs/compiler.md` 3.1 and 3.3: the parser's seven definitions, and the
  module `machine` in the table of elaboration.
- The core/kernel disagreement of finding 2 (`Filled` of a nullary
  constructor of a type over a variable parameter).
- The kernel's typing of a lambda in a curried erased field (the `Asks`
  note above).

## Sources

- rustc: `compiler/rustc_mir_transform/src/coroutine/{mod.rs,layout.rs}`,
  `compiler/rustc_abi/src/layout/coroutine.rs`; the transform runs after
  borrowck; saved locals are live across a yield and need storage;
  variants `UNRESUMED`, `RETURNED`, `POISONED`, then one per yield.
- Kotlin: KEEP `proposals/coroutines.md`, "State machines";
  `CoroutineTransformerMethodVisitor.kt` spills the slots alive at each
  suspension, on bytecode after codegen.
- Zig 0.6–0.10: `@Frame(func)` holds the resume index and the spilled
  values, sized at compile time; a callee's frame is embedded in the
  caller's, so recursion needs an explicit buffer
  (ziglang/zig#6025, `src/stage1/analyze.cpp` `resolve_async_frame`).

## Tests run

- `cargo test --profile checked -p lus_cli --test build -- NAME`, each
  alone:
  - `tasks_on_the_inline_driver`: 2 passed.
  - `tasks_written_with_await`: 2 passed (run and `.rir` snapshot).
  - `a_state_keeps_what_lives_across_an_await`: 2 passed.
- `cargo test --profile checked -p lus_cli --test check_fail --
  an_await_where_no_state_stands`: 3 passed.
- `cargo test -p lus_testkit --test sections`: 7 passed.
- `cargo test --profile checked -p lus_syntax`: 411 passed (the token
  tables and the walk over every kind of node changed).
- `lus check --root std=std std` and over `examples`: exit 0.
- `cargo clippy --profile checked -p lus_syntax -p lus_elab --all-targets`:
  no warning. `cargo fmt` on both crates.
- Not run: `check.sh`, the full suite.


## The four things after the first program

Done, each committed at its green point: a request a call builds (3), a
result that names a parameter (4), `await` on another async function (1).
Not done: `await` in a `loop`, an `else` and an expression (2). Commits:
`d30c222f` (driver snapshot after merging `b7eb0aa7`), `3412933b` (3),
`66123547` (4), `31524084` (1), `c58b9569` (the threads program).

### 3. A request a call builds: the rule gave the equation

Rule 6 of 1.3: a function that gives a value of a type known to be used once
is an action; its call is no term, never reduces, and what it gives is a
new value only its result type speaks of. `Request` holds a `Leaf`, which
holds tokens, so `driver.sleep(duration)` is an action and its result is
opaque. So the wrappers give the equation:

```
pub sleep = function (Later: function (kept: 0 Leaf) -> 1 Type, duration: Duration)
    -> (want: Request(Later), same: Eq(want, .One(leaf = .Sleep(duration)))) { ... };
```

and `pause` the same. The lowering writes, for `f(args).await` with `f` no
constructor: `asked#k: (want: Request(Later#), same: Eq(want, _)) = f(args);
(want = want#k, same = same#k) = asked#k; .Refl = same#k;`, then hands up
`want#k`. The written type fixes `Later`; the hole is the request the call
states. The state reads the request off `same#k`'s type, as it reads a
transparent binding through its value. `naps` now awaits
`driver.sleep(duration = short)`; its reply is still `Reply(want)`, matched
`.One(answer = .Sleep(result = slept))`. 2b's form, `(result) =
driver.sleep(...).await`, needs `sleep` as an async function; with 1 below that
is a child awaited, and is not written yet.

### 4. A result that names a parameter: the state is over the arguments

Keeping the parameters erased in the frame is not enough. The slot is
`T(first)`, and nothing ties a later state's parameters to `first`. So:

- `name#Args` is the parameters as a tuple type (`* type { Args }` with
  none, so that `args: 0 Args` in the step fits it; `0 Unit` says nothing,
  LUS2018, and the step's binder must match the record's).
- `name#State(Later#, args#)` is over the arguments, and `T = function
  (state) { name#Output(args#) }`, the same at every state.
- Each parameter a state keeps is equal to its argument by an erased
  equation in `name#Held`, matched (`.Refl = held#.f#224`) at each entry
  of the step, so a value computed from the parameter has the slot's type.
  None of it is in the program.
- `name#start(args#, Later#)` makes the first state; the program writes
  `first = F.start(args = ..., Later = Kept)`, and `const` where it writes
  it to the cell (LUS2028 otherwise).
- `echoes(count) -> (value: u64, same: Eq(value, count))` in
  `a_state_keeps_what_lives_across_an_await` gives its argument back after
  an await.

`Machine` gained `Args`, `start` and `objective: Objective(Args)`. The last
is there because the lambda `function (state) { Output(args) }` in the
step's type captures `args` of the generic `Args`, and lang.md 4.5 asks
that a lambda capture only objective facts. The kernel refuses it without
the field; the core accepted it (a third disagreement, below). The record
leaves it to the checker, which decides it at the arguments.

### 1. `await` on another async function: its body written in

`child(args).await`, with `child` an async function of the module, is
written as the child's body before anything is lowered: each parameter
bound to its argument (`p: T = a`), the body's statements spliced into the
block of the await, the body's tail the value, at the child's result type
where the program wrote none. The plain function and the step are both
built from that expanded tree. So the child's stops are stops of the
parent, its saved locals are fields of the parent's frame (Zig's embedded
`@Frame`, flattened), and the parent waits on what the child waits on. An
async function that awaits itself, directly or through others, is refused
with the cycle named.

Why not child cells in `TaskCell`: `StepOf`'s step takes `at: Ref(TaskCell(T,
first))`, `cell: Access(at.state.ref, .Init(state))` and `slot`. A child's
cell inside the parent's state would leave an `.Uninit` slot inside a cell
the step must hold `.Init`. A cell beside the state means a new field of
`TaskCell` and a new binder of the step, which changes the type of every
step: the hand-written `naps` and `race` would no longer be steps, and
`inline` and `workers` would change. The expansion changes no ABI and no
driver, and `tasks_written_with_await_on_threads` shows it: the same text on
`threads`.

What it costs, and what it does not do yet:

- Code size: an awaited body is copied once per await of it, and through
  every level.
- Names: the child's names stay in scope after the await in the parent, in
  the plain function and in the step. A name the parent binds again is
  refused as any rebinding is (LUS2032). Renaming is not sound by the text
  alone: a bare name in an argument list is a pun or a positional
  argument, and only the callee's roles say which.
- A free name of the child that a local of the parent hides at the await is
  read as that local. Not met; qualifying the child's globals would fix it.
- Only an async function of the same module, called by its name.
- `Future(F, first)` and `Pending(F)` are not added: nothing builds or
  takes a future yet. The first use is a future that is a value (`fut =
  child(args); ... fut.await`, or `driver.spawn(fut, ...)`), which needs
  the call of an async function to build `.Future(state = args, pending =
  .Pending)`; with `Args` and `start` the spawn of a future is `start(args)`
  written to the cell.

### 2. `await` in a `loop`: not done, and how

The design that fits the cut:

- A `loop` that holds an `await` is written in the step as the same loop,
  its body cut; a stop inside it is an exit of the loop, whose value is the
  step's result. So every other exit of the loop must also be a step
  result: the statements after the loop are written into each exit, as
  they are into the branches of a `match`.
- The resumption after a stop inside the loop runs the rest of that turn
  outside any loop, and writes each `self(x = e)` there as the loop started
  again at `x = e`, with its body cut.
- A turn's rest uses the saved locals, which may be used once; a loop body
  may not capture what is used once (it would be used each turn), which is
  why the rest runs outside the loop.
- 2b's J3: in a loop that holds an `await`, `host`, the `Mask` and `may`
  are states the checker adds, found at the start and at each `self`; the
  plain function needs them as the step does.
- An `await` in an `else` or in an expression: bind the value first, a
  statement before, as hoisting does.

## A third core/kernel disagreement

A lambda in a type that captures a variable of a generic type `Args`:
the core accepts `function (state) { Output(args) }` in `Machine`'s step
type, the kernel refuses it (LUS7001, "a lambda captures a fact that is not
objective"). lang.md 4.5 sides with the kernel. With the two of finding 2
and of the curried erased field, for the session that takes the list.

## lang.md changes, added

- **2.5**: an `await` on a call that is no constructor reads the request
  through the equation the call gives (`want`, `same`); a call that builds
  a request is an action, so its result says what it built. `await
  child(args)` with `child` an async function runs the child's body inside
  this one, its stops this one's; an async function that awaits itself is
  refused. The result type of an async function may name its parameters:
  it is read off the arguments the task started with.
- **driver.lus, `Machine`**: `Args`, `start`, `objective`, and `State`,
  `Output`, `Cell`, `Asks`, `step` over the arguments; `sleep` and `pause`
  give their request with its equation.
- Rationale: the rule of 1.3 makes a built request opaque, so the equation
  is the price of a wrapper, paid once in the library; the arguments index
  the state because the slot's type is fixed at the start and no later
  state can restate it; the body of an awaited function is written in
  because a child's cell changes the step's type, and with it every
  driver.

## Tests run, after the four things

- `cargo test --profile checked -p lus_cli --test library` with no filter,
  after the merge of `b7eb0aa7` and recording `driver`: 44 passed.
- `--test build`, one filter each: `tasks_on_the_inline_driver` 2,
  `tasks_on_the_threads_driver` 2, `tasks_written_with_await` 2 (eleven
  lines with the parent), `a_state_keeps_what_lives_across_an_await` 2
  (with `echoes`), `tasks_written_with_await_on_threads` 2.
- `--test check_fail -- an_await_where_no_state_stands`: 3.
- `--test library -- driver` after each change of `driver.lus`: 1.
- `cargo test -p lus_testkit --test sections`: 7. `cargo test -p
  lus_syntax`: 411. `lus check` of `std/` and `examples/`: exit 0. clippy
  on `lus_syntax` and `lus_elab`: no warning.

## The view, the future, and what stops the slot

### The rule (commit 2286d58d)

Written as #494 chose it, as a rule of the language, in `lang.md` 2.10
(two bullets and a row of the table of what makes a `Ref`), 2.3 (the `Ref`
paragraph and the cut bullet) and 3.4 (no cast; the view instead), and in
`rationale.md` 2.10. A field whose type mentions erased fields only, the
parameters a some-type leaves out or fields of class `0`, is at the values
the access to the record states: `Access(at, .Init(v))`, or the shell its cut
left. `self` of a some-type is such a field, and its address is the address
of the cell.

- Core: `Form::View(address, token)`. Its value is the address; it types at
  the parameters the token's content packs. The cut types such a field's cell
  at the stated values (the content of the access), and the mend reads them
  off the shell, whatever content it gives.
- Kernel, from the rule: `view_type`; `cutting` carries the stated instance,
  `piece_type`, `fits` and `cell_content` use it; `field_type` takes the
  address of such a field in a type at the values its type names there,
  found by a first-order match (values erase the view, so a token type quoted
  back writes `Field(at.slot.ref, result)` with no view in it).
- Elaborator: where `Ref(F(p))` is asked of a `Ref(S)` and a token states
  the content, the address is viewed; a path through a cell of a some-type
  whose content a token states goes through the view, so it agrees with the
  cut. The token may be the shell: the search cuts the access to reach a
  field asked by the same call.
- Fixtures: `build/a_view_of_a_slot_while_its_access_holds` (prints its
  line, exit 0; the kernel accepts it); `check/fail/
  a_view_of_a_cell_whose_content_is_gone`: a read after a move out through
  the view (LUS2002), a write through the view after the cells are emptied
  and mended to `.Uninit` (LUS4018: the only access is at the some-type), and
  no view with no token (LUS2001).
- Found on the way, not fixed: `memory.move_out` of a whole cell of a
  some-type, `(got = task) = memory.move_out(at = parent.slot.ref)`, is an
  internal error (LUS9003, "an id that this store does not hold"), with or
  without a view. The fixture empties the slot field by field.
- The LUS4018 of a use after the write-back prints the request as
  `Access(at.slot.ref, Uninit)`: the view prints as its address, and the type
  that differs is not shown. A reader may take it for the access that is
  there.

### Step 1: `Future` and `Pending`

`driver.lus`: `Pending = tracked type (F: Machine) { Pending }` and
`Future = type (F: Machine, first: 0 F.Args) { Future(state: F.Args,
pending: Pending(F)) }`, as 7g has them over our `Machine` (`State(F)` of 7g
is our `F.Args`). The parser writes `name#future` after the record, public
where the record is; the checker builds it as
`function (params) -> std.driver.Future(name, (params)) { .Future(state =
(params), pending = .Pending) }`, and a call whose callee is the name of an
async function is a call of it. Nothing runs. Dropping a future is LUS4001
with the generic message; 7g's "nothing ran: `await` it, spawn it, or seat
it" needs the library table to know `Pending`, and is not done. Fixtures:
`build/a_call_of_an_async_function_runs_nothing`, `check/fail/
a_future_left_on_the_floor`.

### What stops step 3

A child's cell is never whole while it runs. `StepOf` takes `cell:
Access(at.state.ref, .Init(state))` and `slot: Access(at.result.ref,
.Uninit)`: the result is empty until the child ends. So the slot's access is
`.Uninit` when the child starts, and per field while it runs: no token states
`.Init(value)`, and the rule above gives no view. Starting a child in an empty
slot is refused:

```
mut parent.slot.state = 7;
mut parent.slot.ended = .Bell(count = 0, waiter = 0);
step(at = parent.slot.ref, first = 7);
error[LUS2001]: type mismatch: expected `memory.Ref(driver.TaskCell(Out, 7))`,
  found `memory.Ref(driver.TaskCell(Out, S = u64))`
note: the argument that differs is a `Type`, and section 3.4 takes no cast there
```

Proposed, not done: an empty cell of a some-type is a cell of the full type
at any parameters. A token move, both ways, for `.Uninit` only:
`Access(S, at, .Uninit)` to `Access(F(p), at, .Uninit)` with `p` the
parameters asked, and back. An empty cell holds no value its parameters must
agree with, and the layout is the same at every `p` (section 5), so nothing
runs. The parent then starts the child at its first state, the child's
fields are at `F(p)` for its whole life, and when it ends the parent empties
them, mends the cell at `F(p)` and moves it back to the some-type. Rejected
for now, so #494 decides: the bytes route of 3.5 (`bytes_of`, `value_at`),
which needs `size(S)` and `size(F(p))` to convert, and they do not for a
generic `Output`; a result field filled at the start, which has no value of a
generic `Output`.

## The empty cell, the message, and `move_out` of a some-type cell

- `0caae83f`: the rule #494 accepted, in `lang.md` 2.10 and the list of
  built-in moves of 4.6, and in `rationale.md` 2.10. Core: `Empty(access,
  some, params)`; a view also reaches an access at the full type. Kernel:
  `empty_type`, the view at a full-type access, and `full_address`: an
  address of a cell of a some-type stands at the full type where it is
  erased, in the type of a token or of a fact stated of one (values drop the
  view, so a token type written back names `at.slot.ref`, typed at the
  some-type). Elaborator: the move is raised where `Ref(F(p))` is asked of
  the address of an empty cell, where an access at the other type is asked,
  and where a mend asks a field empty at the other type. Fixtures:
  `build/an_empty_cell_taken_at_its_full_type` (a child started at its
  first state in an empty slot, run, emptied, the record freed),
  `check/fail/an_empty_cell_at_another_type` (a cell cut by a write, and a
  full cell at another first state, refused). The view fixture changed: a
  write through the old view after the write-back now takes the empty cell,
  as the rule says; a read is refused.
- `21455f9d`: LUS4018 names the access at the address and both cell types
  where they differ: "`whole` is at that address with a cell of
  `driver.TaskCell(Out, S = u64)`, and the request asks a cell of
  `driver.TaskCell(Out, value.first)`".
- `memory.move_out` of a whole cell of a some-type, not fixed. Two repros,
  for the disagreements session:

  ```
  // LUS7001: the kernel refuses what the checker accepted.
  (Ref, Access) = std.memory;
  (TaskCell, Bell) = std.driver;
  memory = std.memory;
  Out = function (state: u64) -> Type { u64 };
  moved = function (at: Ref(TaskCell(T = Out)), value: 0 TaskCell(T = Out), whole: Access(at, .Init(value)))
      -> (whole: Access(at, .Uninit)) {
      (got = task) = memory.move_out(at);
      .TaskCell(state, result, ended) = task;
  };
  ```

  ```
  // LUS9003 "an id that this store does not hold": the same move on the
  // field of a record allocated in `main`.
  Parent = type { Parent(count: u64, slot: TaskCell(T = Out)) };
  ... memory.alloc(T = Parent) ...; mut parent.slot = .TaskCell(...);
  (got = task) = memory.move_out(at = parent.slot.ref);
  .TaskCell(state, result, ended) = task;
  ```

  A field by field move works, and the fixtures use it.

## lang.md 2.5, to write

A call of an async function runs nothing: it evaluates its arguments, finds
the tokens as any call does, and builds `.Future(state = (args), pending =
.Pending)` of type `std.driver.Future(f, (args))`. `Pending(f)` is a token
with no bytes, so a future left on the floor is the usage error of a token
(LUS4001); `await` and a driver take it, and taking the future apart,
`.Pending = p;`, ends it.

## Step 3, the design

- **The slot.** The child's cell is `F.Cell(Later, args, first)`: its type
  names the child's arguments and first state, which are values of the
  parent's run. `TaskCell` has no parameter for the arguments, so a slot is a
  former of its own in `driver.lus` that leaves both out:
  `Slot = type (F: Machine, Later, args: 0 F.Args, first: 0 F.State(Later,
  args)) { Slot(cell: F.Cell(Later, args, first)) }`. A cell of
  `Slot(F = F, Later = Later)` holds a child at any arguments.
- **The record of slots.** `name#Children(Later, args)` is a generated
  record with one field `c#k` per `await` on a future, each a
  `Slot(F = F_k, Later = Later)`, `F_k` read off the type of the future
  (`args.F` where the future's machine is a parameter). No overlap.
- **What the task holds of its slots, `name#Kids(Later, args, at,
  state)`.** At a state that awaits no child: `Access(at, .Uninit)`. At the
  state of `await` number `k` on a future, with the child's arguments `a`,
  first state `f` and current state `s` kept erased in the parent's state:
  the tokens the cut leaves, in order: the shell of the record of slots, the
  empty access to each other slot, the shell of the slot at `Slot(F_k,
  Later, a, f)`, the shell of the child's cell at `F_k.Cell(Later, a, f)`,
  `Access(state, .Init(s))`, `Access(result, .Uninit)`, the bell's access,
  and `F_k.Kids(Later, a, at.c#k.cell.children.ref, s)`. A tuple of tokens,
  found field by field as `CellAfter` is.
- **The state.** The frame of `await` number `k` on a future keeps erased
  the child's `a`, `f`, `s`; `name#Asks` there is `F_k.Asks(a, s, Later =
  Later)`.
- **The step at that state.** Calls `F_k.step(...)` on `at.c#k.cell` with
  its fields' accesses and the parent's `got`, which is a wake for
  `F_k.Asks(a, s)`. On `.Wait(want)` it hands `want` up and the parent's
  next state keeps `s := after`. On `.Done` it reads the result, moves the
  child's fields out, takes the slot back to the some-type (the empty-cell
  move), mends the record of slots to `.Uninit`, and runs the code after the
  `await` with the result. The child's state is never copied into the
  parent's frame: it is in the slot.
- **The start of a child.** At `fut.await` the parent takes `fut` apart
  (`.Pending = p`), takes the empty slot at `Slot(F, Later, a, F.start(a))`,
  writes the child's state and bell, and steps the child once at once, so
  the parent stops only where the child asks something.
- **The plain function.** `fut.await` there is a call of one more given
  function, `child#`, generic in the machine: it takes the future and gives
  `F.Output(fut.state)` and the tokens that `Output` names, so the body is
  checked as any body and the scope is noted at the marker, as for a request.

## Step 2, as built (5d49a96e)

- `TaskCell(S, T, first, C = NoChildren)` with the last field `children: C`;
  `NoChildren = * type { NoChildren }`. The default checks, so
  `TaskCell(T, first)` still means a task with no child.
- `StepOf(Block, T, first, Asks, Kids, C = ...)` and `CellAfter(Asks,
  Kids, at, next, after)`: `Kids` by position, `C` found or named. The step
  takes `kids: Kids(at.children.ref, state)`; `.Wait` leaves `kids:
  Kids(at.children.ref, after)`, `.Done` leaves `Access(at.children.ref,
  .Uninit)`.
- `spawn` and `park` take two facts the checker fills, `slots: NoMask(C)`
  and `holds: function (at, state) -> NoMask(Kids(at, state))`: a parked
  task is stored on a thread, and LUS4025 asks it of what is stored.
- `Running`, `Task`, `Finished`, `Worker`, `Job` carry `Kids`; `Task`
  defaults it to the empty access. `finish`, `reap`, `claim` give back
  `Access(at.children.ref, .Uninit)`.
- A disagreement found on the way, for the disagreements session: with
  `Kids: 0 function (at: Ref(C), state: S) -> tracked Type` hidden in
  `Worker.Unstarted`, the checker accepts and the kernel refuses
  `CellAfter`, `StepOf`, `Driver` and `spawn` with LUS7001 "a class written
  on a type does not fit the type". Without the `0`, LUS2006, a cycle of
  universe levels.
- `ad6cdd3e`: a field of no byte, `children: NoChildren`, moved out at run
  time was LUS9003 "the address of a field with no cell" in the backend. Its
  address is now the record's. Fixture `build/a_field_of_no_byte_is_moved_out`.

## Step 3, by hand first (bc1720e6)

`build/a_parent_runs_a_child_in_its_slot` is the shape the lowering will
write, by hand: a parent task over `TaskCell(PCount, .PStart, Kids0)` with
one slot `c0: Slot(F = naps, Later = Kept)`, awaiting the generated `naps`.
It prints naps' two lines and "the parent ended with what naps gave", exit
0, core and kernel agree. What it took, each now in the compiler:

- `driver.Slot` and `driver.step_child`. A step of the child is called
  through a function over `F: const Machine`: the record `naps` has no
  layout (a `Type` field beside fields that mention it, LUS6002), and a key
  is resolved where the program is built.
- In a type, the address of a cell of a some-type, or of a field naming its
  erased fields, stands at the full type the type names (lang.md 2.10, new
  bullet; rationale 2.10). `Kids` names the child's fields through the
  slot's address, and no token is in scope in a type to view it. The kernel
  reads it the same way (`full_address`, `full_cell`, matching after
  unfolding).
- A view through a token at the full type: the access an empty cell was
  taken to, or the shell its cut left. Where the empty slot is inside the
  access to the record of slots, the view asks the cut first, and only a cut:
  a view forgets and mends nothing.
- 3.4 reads a call of a defined former whose body is stuck on a `match` as
  the former at its arguments. In the branch of the step at the waiting
  state, `kids: Kids(at, state)` is taken at `Kids(at, .PAwait(s))` by the
  equation `init_same(read)`: the state read is the state of the cell, and
  `state` cannot be replaced by a value naming `s`, bound after it. `got`
  is cast the same way, with its family written.
- Two workarounds the generated code will repeat, both compiler limits:
  - the `apart` fact between the parent's result access and the child's is
    stated in its own statement, `memory.apart(a, b, left, right)`: stated
    by the search inside the building of the result, the branch merge gave
    the parent's `slot` back beside the result that already held it
    (LUS4001, used twice);
  - `init_same`, two contents `.Init` equal only where the values are, is a
    lemma of the program; the library has none.

## After #494's answer to the hand-written step

- The 3.4 change of `bc1720e6` is a fix, not a rule: 3.4 already names "a
  stuck call of a type former" as a former, and the checker forced the call
  before reading it, so it saw the stuck `match` and no former.
- `init_same` is in the prelude.
- The search defect, to fix later: where the result of a branch is a tuple
  of tokens that holds the parent's empty result access `slot` and the
  child's `cslot`, at one cell type and at addresses that are two paths, the
  search states `apart(slot, cslot)` in front of the statement. The move
  takes both and gives both back renamed; the merge of the branches of the
  `match` the statement stands in then hands the renamed `slot` back beside
  the result, and the result holds it too: LUS4001, `slot` used more than
  once. The generated step states `memory.apart` in a statement of its own
  first, so the fact is in scope and the search states none.

## An `await` in a loop (d65a8fb4)

- **As built.** A loop whose body holds an `await` is written again in the
  step where the step enters it: at its start (the start branch, or a
  statement or tail that is the loop), and in a resume branch, for the
  `self(...)` the code after the stop reaches, from the values it gives.
  The body runs to the next stop, which is an exit whose value is the
  step's result. A value that leaves the loop runs the code after it in
  that exit. A `self(...)` inside a loop the step writes is copied; one
  outside every written loop (where a stop resumes) writes the loop again.
  A loop written inside another one reaches it by its label: the source
  label, or `loop#d` at the depth `d` of the written loops around it.
- **Written states.** A stop writes the cell of the state and the end
  writes the slot of the result, so both are states of each written loop
  (2.14, "Writes"): `cell#: Access(at#.state.ref, .Init(state))`, `slot#:
  Access(at#.result.ref, .Uninit)`, and with children `kids#`. The
  outermost loop finds them by search (the read of the state gave a new
  access back, so the step's own `cell` is used); a loop inside starts
  from the loop around's, which no turn used. The step's lambda now names
  `state`.
- **Exits of a binding.** The branches after `else` of a binding were
  copied as they stood, so their values became the step's result. Each is
  now lowered with the frames outside, as a branch of a `match` is. This
  was wrong for any async body with a binding with exits, loop or not.
- **Three checker defects found on the way, fixed.**
  - The plain function bound the body `{ loop ... }` as the value of
    `result#`; the parser reads a block of a tail alone as that tail, and
    the elaborator puts a loop that gives tokens back in front of its
    statement only where it is that tail. A block of a tail alone around
    it gave the tokens nowhere: "`host` went to `loop`". The plain function
    now binds the tail.
  - `Ctx::is_fuelled` and `Ctx::written` named a loop by the module, and
    `Ctx::written_at` by the tree key, so a loop of a lowered tree that the
    structural check refused was never found fuelled: LUS5001 on the
    plain function's loop (f55efb17).
  - Two equal `FormValue::Empty` never converted: the head case was missing
    in `lus_core` conv (2e1560fe).
- **Fixture.** `build/a_task_sleeps_in_a_loop`: a countdown of 3 that sleeps
  at each turn, runs on `inline`, four sleeps and the result 0.

### The open case, and a proposal

Where a stop resumes, the loop written again stands inside the scope of
the turn it resumes: the held locals restored by name, and what the code
after the stop bound. Its body binds those names again, which the checker
reads as a write of the outer local, not as a new one (LUS2032 in the
program's text; in a lowered tree the loop then carries it as a change).
The countdown escapes: its body binds nothing before its `await` that the
resumed turn holds. The nested case does not (an inner loop that ends
before it sleeps, inside an outer loop whose `self` follows it: `naps` is
bound in the resumed turn and again in the outer loop written again).
Neither does `x = ...; await ...; use(x); self(...)`.

What was tried, and why it fails:

- Skip LUS2032 in a lowered tree: a binding of a name in scope is a write
  in this checker, so the loop carries the outer local as a change.
- Rename the binders of each copy (`x#t1`): a bare name in an argument is
  positional for an erased callee and a pun for a counted one, and only
  the elaborator knows which, so a renamed pun changes its meaning.
- `unbounded` on the written loops: the step, and the `Machine` record that
  names it, then may not end, and a type cannot mention it (2.8, LUS5003).

What would work: write the loop at the top of the resume branch, before
any binding, with one more state `from#` that says the first turn is the
resumed one: `match from# { .Yes { the code after the stop } .No { the
body } }`, and every `self` gives `from# = .No`. The resumed turn and the
next are turns of one loop, and no name is bound twice. Its `self` from
the resumed turn then owes the loop's measure, which the plain proves with
facts from before the `await`: `.Yes = 0 < left` before it, `left - 1`
after it. A state does not keep those.

So the proposal is a rule of 2.5: **the state after an `await` keeps,
erased, every fact the checker holds of what it keeps**, a hypothesis of a
test whose type names only kept values, and the definition of a kept local
bound to a value, as an equation. It is erased, so it costs nothing that
runs. Without a loop the same loss should make `.Yes = 0 < x else { ...
}; e.await; x - 1` fail in the step where the plain function checks; it
could not be seen yet, since that body stops earlier on the defect below.

### A meet defect, in hand-written code

A block with an exit, where the tail path calls a function that gives a
token back and the exit does not, is LUS4023, though 2.6 says the exit is
asked for a token of that type and has one:

```lus
run = function (host: Host, x: u64) -> (host: Host, result: u64) {
    kept: u64 = {
        .Yes = 0 < x else { .No { 0 } };
        (reply = r) = poke(n = x);   // poke takes and gives back a Host
        x - 1
    };
    (result = kept)
};
```

"this branch does not leave `poke(n = x).host` ... `host` was used at line
11" (the exit). Every async body with an exit before an `await` hits it in
the plain function, since `perform#` gives the tokens back the same way.


### Settled (fa23d4da, 6b11975d)

- #494 took the rule: the state keeps every fact, erased, and a hole whose
  goal holds no unknown is decided where it stands (3.1 "When", written).
- Facts kept are the hypotheses whose type is a fact of numbers (`Eq` over
  `Nat`/`Int`, `Le`, or a proposition a function gives, `Lt`, `Not`,
  `Less`, `Fits`, ...) naming only kept values; a fuel (`Acc`) and the
  equation a branch leaves of a non-number are not. A stop binds each with
  no name as `h#i: <fact> = _;`, decided there, and gives it by that name:
  a left-out implicit field of a constructor of a runtime type is only
  unified, never decided, and an open hole left the step's result with an
  unknown the token search could not choose by.
- The definition of a kept local is kept as `Eq(field, value)` when its
  value names only kept values. In the plain function `next` showed no
  value and the equation of `-` named the hidden result of the call, which
  is not kept. The countdown checks and runs all the same; which kept fact
  proves `next < left` in the resumed turn was not traced.
- The loop written at the top of the resume branch carries `from#:
  Option((got, what the turn uses once, e#j: Eq(state_j, field)))`. Erased
  entries come after the runtime ones, in the type, the value and the
  pattern alike.
- Deciding a hole in place first broke two failing cases of `bytes.lus`: a
  hole made for a left-out binder is made before the call's result is
  unified with what is expected, so its goal may still hold unknowns, and a
  failure there was reported at once. The elaborator now decides in place
  only a goal with no unknown at all, and a refusal there is left to the
  end, which reports it as before.
