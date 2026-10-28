# Machine notes: `async function` and `await` in the compiler

Stage 2 of 7g. The compiler accepts `name = async function (...) -> R { ...
await e ... }` and lowers it to a step of the type `StepOf` of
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
   `root`, `may`). `pat = await e;` is a marker, then `(reply = reply#k)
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
  would use them. `await driver.sleep(short)` is written here as `await
  .One(leaf = .Sleep(duration = short))`, which is what a leaf of 2b is
  once inlined.
- **A request built by a call.** A call that makes a `Request` is an
  action (rule 6 of 1.3): it is bound in front of its statement, and the
  reply's type is `Reply(x)` of that opaque `x`. So `.One(answer = ...) =
  await sleep(duration = short)`, with `sleep` a plain function, is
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

- **2.1, reserved words**: add `async` and `await`.
  - Rationale (2.1): the words of Rust, Swift, JavaScript, Python, C#;
    2b, "the words, and what was rejected".
- **2.5, Functions**, after the bullet on `0 function` and `tracked
  function`, add:
  > `name = async function (binders) -> T { body }` is a definition of
  > the top level, and its value is a `Machine` of `driver.lus`: the
  > checker makes the states of the body, what it waits on in each, and
  > its step. The body is checked as any body, with `await e` the reply
  > to the request `e`, of type `Reply(e)`. An `await` stands as the
  > value of a statement, at the end of a block, or in a branch of a
  > `match` that is one, in the body of an async function, and nowhere
  > else (LUS0005). `T` names no parameter.
  >
  > The state after an `await` keeps what the code after it reads by
  > name, the tokens nothing used yet, and what the request names; what
  > the driver gives a step, its `Host`, its `Mask`, its `Block` and the
  > thread, is found again after it and never kept. A value of the
  > driver's `Later` is kept only erased, behind the driver's `hold`,
  > since its layout is the driver's (LUS2002).
  - Rationale (2.5): the state is derived from the checked body, as
    rustc derives a coroutine's layout from typed MIR and Kotlin spills
    from typed bytecode; what the checker cannot lay out is refused, not
    boxed. The body is checked once, as written; the step is checked
    again by the kernel. Rejected: a state the program writes (as a
    `loop` does), since 2b derives it; a lowering on core terms, since
    the core is fully explicit and the kernel would check a hand-built
    term; an await in a loop, which needs the loop's state saved (left
    for later, not refused for good).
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
