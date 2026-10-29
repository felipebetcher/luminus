# The trace on the Host: what was built and what it showed

Branch `research/trace`, not committed. `lang.md` and `rationale.md` are not
touched; what they would say is listed at the end.

## What was built

- `std/effects.lus`: `Event` (`Read`, `Wrote`, `Put(text: Str)`, `Slept`,
  `Spawned`, `Joined(did: List(Self))`), `Host: function (done:
  List(Event)) -> tracked Type`. `puts` gives `Host(.Cons(.Put(bytes),
  done))`. `exit`, `open_heap` and `close_heap` take `done, host:
  Host(done)`.
- `std/system.lus`: `read` gives `Host(.Cons(.Read(descriptor, fresh),
  done))`, with `host` moved after `fresh`. Every other extern and function
  takes `done, host: Host(done)` and gives `host: Host(append(_, done))`.
  `std/threads.lus`: `run` and `start` the same.
- `std/prelude.lus`: `append_same`, proved by `match same`.
- `examples/`: all 21 rewritten. `main` is `function (host: Host(.Nil)) ->
  (host: Host(_))`.
- Compiler:
  - `lus_elab/src/trace.rs` (new, 750 lines). The finder's step:
    - It reads the index held as layers: `.Cons`, `append` with a stuck
      front, written or unfolded, and a stuck `match` on a variable.
    - It builds `did` and the proof `Eq(held, append(did, done))` from
      `cons_same`, `append_assoc`, `sym`, `trans` and `append_same`, and a
      proof `match` for a `match` layer.
    - `hides_trace` tells a result whose trace a body finds.
    - `widen` writes a function whose type writes its trace as a lambda
      where a `_` trace is asked.
  - `tokens.rs`: `same_argument` runs the step when the argument asked is
    `append(?did, done)`. The candidate carries `did` and the cast in its
    `Fit`, and `take` solves `did` first. On a path that stops, `did` is the
    `match` with no branch on the `Exited`.
  - `meets.rs`:
    - The `Host`'s index merges as a content does.
    - Where the scrutinee is no variable, or a branch's trace names the
      branch, the `match` keeps the trace it started with. The field is
      what the branch did, and the type after is `Host(append(field,
      before))`.
    - A trace field is always found by the search, never at its own path.
  - `expr.rs`: `check_against` tries `widen` before unification.
  - `error.rs`: LUS2001 gets a note where the found result hides a trace
    that the expected one writes.
  - `lus_kernel/src/held.rs`: `start_of_main` asks for `Host(.Nil)`.
  - `lus_backend/src/lower/instance.rs`: `takes_and_gives_host` and
    `MAIN_TYPE` read the new type of `main`.
  - `lus_core/src/library.rs`: `PreludeEqCtorRefl`, `PreludeConsSame`,
    `PreludeAppendAssoc` and `PreludeAppendSame`.

## Fixtures

- `compiler/tests/build/the_trace_of_two_writes`: `main` with two `puts`.
  `two`, signed `append(_, done)`, gets `did = Cons(Put("b"), Cons(Put("a"),
  Nil))` (from `lus dump core`). `written` writes the trace out. `after`
  needs `append_assoc`.
- `compiler/tests/build/a_match_leaves_the_trace_of_each_branch`: on a
  variable, the index after the `match` is `match pick { .First {
  .Cons(.Put("first"), done) } .Second { ... } }`, and the exit is proved by
  the same `match`. On `count == 2`, it is the field.
- `compiler/tests/build/a_loop_carries_what_it_ran`: `ran` is found at
  `self` as `.Cons(.Put("turn"), ran)`, and is `did` at the exit.
- `compiler/tests/build/a_function_that_writes_its_trace_stands_where_one_is_found`:
  `twice(say = puts)` with `say: Say`, a `_` trace.
- `compiler/tests/elab/fail/a_found_trace_stands_where_its_events_are_asked`:
  LUS2001 with the note "write the trace in its signature".

## Where the design had to change

1. **`puts` writes `.Put(bytes)`, not `.Wrote(1, bytes)`.** Its bytes are a
   `Str`, and nothing maps a `Str` to a `List(u8)` without a new extern.
   `Put(text: Str)` was added. Only `puts` and `read` write their exact
   event. `read` already has `fresh: List(u8)`. `write`'s bytes are an
   array's contents, which no function turns into a list.
2. **A `match` on no variable.** The design says the content is an erased
   field of the branch's value. For the trace, that field alone loses
   `done`, so no exit after the `match` can find `did` (H21). The field is
   what the branch did, and the type after the `match` is
   `Host(append(field, before))`, with `before` the trace where the `match`
   starts. The same holds where a branch's trace names a local of the
   branch: a nested `match` in `examples/table.lus`. Such a field may name
   locals of its branch, since it is made in the branch.
3. **A tail call of an effectful function.** `.No { quiet(descriptor) }` in
   `system.lus` was LUS4018 (`host` went to `socket`). A call checked
   against an expected type meets it before its arguments (`call.rs`). That
   fixed `quiet`'s `done` to the caller's `done`, not to the `Host` in
   scope. It was rewritten as `(result) = quiet(descriptor); (result)`.
   This hits any effect in tail position after another effect. The fix in
   the checker is a repack: bind the call and build the expected tuple with
   the step. It is not written.
4. **`did` on a path that stops** is the `match` with no branch on the
   `Exited`, as a found token there is. Before that, `halves.lus` was LUS2002.
5. **Test 5 costs a call.** `puts` where a `_` trace is asked becomes
   `function (...) { (did, result.host, result.read) }` around `puts`. The
   RIR keeps it as `main_dmain_dlambda_d0`, which calls `puts`. The two types
   differ only in erased fields. A backend that passes the callee for a
   lambda that only forwards would remove it. That is not done.
6. **`main`'s result `(host: Host(_))`** is a tuple of two fields, the
   erased `_` then `host`. The backend and the kernel read that shape.
7. **`Pick = type { First, Second }` is class `0`.** A runtime enum is
   `* type`. This is not new; it misled the first probe.

## Cost (`lus check --timings`, `checked` build)

Externs in one file, as H30 measured: `bare` a token with no index, `exact`
`Tok(.Cons(.Spawned, done))` with `Tok(_)` at the end, `found` with
`append(_, done)` at the end. `assoc` is `found` with a callee signed `_`
every tenth event.

| body   | 100 events | 800 events | 1600 events |
| ------ | ---------- | ---------- | ----------- |
| bare   | 0.09 s     | 0.25 s     | 0.82 s      |
| exact  | 0.12 s     | 2.18 s (kernel 1.13) | LUS9002 |
| found  | 0.13 s     | 2.53 s (kernel 1.44) | LUS9002 |
| assoc  | 0.20 s     | 14.93 s (kernel 12.69) | not run |

- The step costs about 15% over a written trace.
- The index itself costs about 9 times a bare token at 800, as H30 found.
- `assoc` is the problem. Each stuck front carries a proof that quotes the
  whole list behind it, so the proof is quadratic in size, and the kernel
  checks it whole.
- 800 `puts` with string literals hit LUS9002 even in `main`, where the step
  does not run. A literal adds the statements of its `Frozen` and `thaw`.

## Not done

- The test sources that still write a bare `host: Host`: the Rust tests
  with Luminus inline, the `compiler/tests/build/*/main.lus` that are no
  example (`table` fails at build), the `check/fail` and `elab/fail` cases,
  and the `.core` and `.ast` snapshots of std and the examples. The full
  suite was not run here. A rewrite that is enough for them is
  `host: Host(_)` in and `host: Host(_)` out, and `Host(.Nil)` for `main`.
  It needs no step.
- `cargo clippy` was not run. `cargo fmt` was.

## Next

- The repack of a tail call (3), so a call in tail position needs no
  binding.
- A proof whose size is linear: one lemma that moves a whole stuck front at
  once, or `did` kept as a list of segments. Then the `assoc` row comes back
  near the `found` row.
- The sharing shortcut and the `zonk` reuse of H30, for the 9 times over
  bare.
- The rules in `lang.md` 4.2 (the index, `main`, the step), 2.6 (the merge,
  the field as what the branch did), 2.14 (`ran`) and 2.3 (a function
  writing its trace stands for `_`, not the reverse), and the reasons in
  `rationale.md`.

## Why the cost is quadratic

Profiled with `sample` on a build with line tables, and with every
`TooDeep` traced (in a copy of the tree under the job's tmp, not here).

- **LUS9002 at 1600 is no recursion depth.** It is
  `WORK_OF_A_DEFINITION = 10_000_000` (`lus_elab/src/ctx.rs:68`), the calls
  one definition may apply. It is spent in `call::match_with` →
  `note_class_checks` → `binder_type` → `force` → `apply_spine` →
  `eval_list` → `eval_at`. With `MAX_DEPTH` at 100,000 in both checkers, 1600
  is still LUS9002. It is the quadratic cost reaching the budget, and goes
  away when the cost is linear.
- **Every statement writes the whole trace again.** For three `step()`:

  ```
  step()'1: tracked (tok'1: Tok(Cons(Event, Spawned, Cons(Event, Spawned, done)))) = step(Cons(Event, Spawned, done), step().tok);
  ```

  The type of each binding and the `done` argument of each call quote the
  index from its root.
  - Written trace (`Nil` at the bottom): the term is closed. The
    hash-consed store keeps O(n) nodes, but every pass walks them as a
    tree: `children`, `ends`, `recursion`, `action`, and the kernel's
    `eval`, `class_of`, `conv`.
  - `done` at the bottom: `Var(done)` has another de Bruijn index under
    each binding. No node is shared, and the term itself is O(n²).
- **A solved meta is a lambda over every local in scope** (`meta_over`), and
  a defined local is never one of its arguments (`OUT_OF_SCOPE`,
  `ctx.rs:60`). So the solution of `done_k` holds the trace written out.
  Every `force` of it evaluates the whole list again. A cache keyed on the
  identity of a value does not survive this: the solution is a term
  evaluated anew each time.
- Smaller, linear: `let builtins = *signature.builtins();` copies the whole
  table on each call (`cells.rs:539`, `class.rs:805`): 18% of the kernel's
  samples at 1200.

What would make it linear (not done):

1. The elaborator names the trace. After a statement that leaves the
   `Host` at a new index, it binds an erased local `trace_k = .Cons(e,
   trace_{k-1})`. `quote` writes that name for that value, so each statement
   is O(1) in the core, in the passes and in the kernel. This changes
   `quote` (a table from values to the locals that name them) and the
   blocks.
2. A meta's solution may name such a local, by level. Today a defined local
   is never an argument of a meta. This is a change to `meta_over`, to the
   pattern unifier and to `zonk`, and the riskiest part.
3. With 1 and 2, the proof for a callee signed `_` names its tails:
   `append_assoc` once per callee, each tail a name. The kernel receives
   the names, so the DAG stays a DAG.

## Open items found on the way (not fixed)

- **Definitions of one file cost more together.** Four bodies of 800
  events in one file take 11.7 s to elaborate, against 1.04 s for one body
  alone; something accumulates per file. Repro: a file with the externs
  `Tok` and `step` of the cost table and four definitions
  `fK = function (tok: Tok(.Nil)) -> (tok: Tok(_)) { step(); ... }` of 800
  `step();` each, then `lus check --timings --root std=std FILE`.
- **The `depth` walk reaches its limit in `std` on every run.** The walk of
  `lus_core::depth` (`Mentions`, through `fields`, `judge` and `branches`),
  from `type_def` → `never_stored`, returns `TooDeep` once per run, and the
  caller goes on. It costs nothing measurable, and is the same without
  `Joined`. Repro: make `Err(CoreError::TooDeep)` in `lus_core` print a
  backtrace and run `lus check --root std=std` on any file.

## Making the cost linear: what was done and measured

Best of three `lus check --timings`, `checked` build, elaboration / kernel
in ms. The reference is the build with only the first change below (the
table of builtins borrowed). The bodies, under the job's tmp:
- `exact`: `f = function (host: Host(.Nil)) -> (host: Host(_)) { step(); ... }`,
  with `extern step: function (done, host: Host(done)) -> (host:
  Host(.Cons(.Spawned, done)))`;
- `count`: an extern `Count(n: Nat)` and `tick` to `Count(.Succ(n))`: an
  index of another type;
- `push`: N times `.Yes = vec.grow(...).room else { ... }; vec.push(...)` in
  `main`.

| body  | n    | reference elab / kernel | now elab / kernel |
| ----- | ---- | ----------------------- | ----------------- |
| exact | 200  | 145 / 61                | 128 / 3.9         |
| exact | 400  | 319 / 241               | 243 / 8.0         |
| exact | 800  | 1047 / 966              | 727 / 20.9        |
| exact | 1200 | 2361 / 2176             | 1582 / 40.2       |
| count | 200  | 673 / 30                | 111 / 3.0         |
| count | 400  | 5765 / 132              | 374 / 17.2        |
| count | 800  | 66147 / 1561            | 1844 / 22.3       |
| count | 1200 | LUS9002                 | 4615 / 38.4       |
| push  | 50   | not measured            | 848 / 58          |
| push  | 100  | not measured            | 1658 / 156        |
| push  | 200  | not measured            | 6430 / 585        |

The kernel is linear on `exact` and `count`. Elaboration is still
quadratic. `push` is not named, for the reason below.

What changed:
1. `lus_kernel`: the 46 copies `*kernel.signature.builtins()` borrow the
   table instead, through `Signature::builtins(kernel.signature)`.
2. `lus_elab/src/indices.rs`, called where a statement ends
   (`block.rs`, `statements_in_scope`):
   - For each token made since the last look whose root is held
     `tracked` and that is no `Access`: a part of its type that is a
     constructor with a field of its own type (`.Cons`, `.Succ`) is bound to
     an erased `index = part`.
   - The token is bound again at the type with the name in its place.
   - The walk reads the type as written and does not look past a name.
3. `lus_core::eval::Cx`: a table of names by level, apart from the stack of
   branch definitions, so that no cache stamped by that stack moves. `force`,
   `local_value`, the strict evaluator and `refining_env` of the holes read
   through a name. The table travels with `SavedDefs` behind an `Rc`, so a
   rewind and a scope that is entered again have their names back, and a
   waiting equation's copy costs nothing.
4. `lus_core::conv`: an unknown met against a name is solved by the name,
   not by its value. So each `done` is the name before, one node.
5. `lus_elab::unify::pattern_of`: a table of the levels met, in place of a
   search of the list for each argument. It was quadratic in the scope for
   each meta.
6. `tokens::unused_from`: the look for indices reads only the locals made
   since the last look.

What stopped the general form (any part of any token, calls included):
- With calls such as `snoc(items, item)` named too, and `Access`
  included, `std` and 9 examples fail:
  - LUS3001 and LUS3002: a hole reads a name where it needs the call,
    e.g. `next = index'4` against `first_or(...)`, and
    `Aligned(u64, index)`.
  - LUS4001 and LUS4020: binding an access again collides with the moves
    that cut and mend accesses.
  - LUS9003 in `heap.lus`, `lend.lus`, `slots.lus` and `arc_shared.lus`.
- The deciders of section 3 and the moves of memory read the structure of
  an index as it is written. To name those indices, each of them has to
  read through a name first.
- So the form kept names only constructors that grow (`.Cons`, `.Succ`),
  and no `Access`. The `Vec` body keeps writing `snoc(...)` out in its
  access and stays quadratic.

What keeps elaboration quadratic now (profile of `exact` at 1200): each
statement does O(scope) work in three places.
- Every meta abstracts over every local (`meta_over`, `closed_over`).
- The token search reads every local (`ask`, and `unspent_under` from
  `facts::pending`).
- Every checkpoint clones the `Vec` of locals (`Ctx::scope`).
None of these is about the trace; each is a structure of `Ctx`.

## The general naming, as it stands

The narrow form above was replaced. A name is now the identity of a value,
not a variable inside values.
- `indices.rs`, called from `block::statements` outside the moves of the
  statement, binds each new index as a defined, erased local. An index is a
  constructor with a field of its own type (`.Cons`, `.Succ`), or a call
  that gives a value of such a type (`snoc`, `append`).
- `Cx` keeps the value of each name by level and by identity (`named`).
- `quote` and the renaming of a meta's solution write the name where they
  meet that very value. Every other reader sees the value as it is.
- `conv` holds two values of one identity equal.
- `pattern_of` reads a named value as the name's variable.
- A meta is a function of the names in scope, and is applied to their
  values.
- Holes are decided with names off (`Cx::without_names`, `names_away`):
  a decider matches hypotheses against goals as they are written.

Still excluded:
- The content of an `Access`. Naming it gives LUS9003 in
  `examples/slots.lus`, through the memory moves (`cast_cells`,
  `at_its_index`, `around_cell`), even with the names bound outside the
  moves of the statement. Not resolved.
- Calls that give a value of a type with no growing constructor (ghost
  algebras, `owns(slot, value)`).

So the `Vec` body, whose items are in the content of its access, is not
named yet.

## Timings after fb3b49c1

`release` build, the least CPU time (user + sys) of five runs of `lus
check`, in s. The narrow column is the narrow naming of the section
before, built `release` too.

| body  | n    | narrow | now   |
| ----- | ---- | ------ | ----- |
| exact | 200  | 0.145  | 0.125 |
| exact | 400  | 0.230  | 0.176 |
| exact | 800  | 0.680  | 0.380 |
| exact | 1200 | 1.412  | 0.758 |
| count | 200  | 0.121  | 0.092 |
| count | 400  | 0.249  | 0.177 |
| count | 800  | 0.748  | 0.514 |
| count | 1200 | 1.632  | 1.073 |
| push  | 50   | 0.846  | 0.776 |
| push  | 100  | 1.615  | 1.474 |
| push  | 200  | 5.118  | 5.235 |

The kernel is linear on `exact` and `count`, at 23 ms for 1200 events.
Elaboration still grows faster than the body, by about 2 for 1.5 times the
events. The `Vec` body is unchanged: its index is in the content of an
access, which is not named.

What stops the general form: the content of an `Access`. Named, it gives
LUS9003 in `examples/slots.lus`. The memory moves (`cast_cells`,
`at_its_index`, `around_cell`, `mend_two`, `array_move`) write terms with a
name in them, and keep and use them where the name is not in scope. This
holds even with the names bound outside the moves of the statement. Two
ways out:
- the moves write their terms with names off, as the deciders do;
- or the moves keep no term past the scope it was written in.

## Measured by instructions, peak and counts (`release`, one run)

At fb3b49c1, which 78e887dd restores. The ratio is to the point before;
linear is 2.0 for twice the events and 1.5 for 1.5 times.

`exact` (the written trace):

| n    | instructions   | ratio | peak MB | ratio | statements | token requests | candidates | unfoldings |
| ---- | -------------- | ----- | ------- | ----- | ---------- | -------------- | ---------- | ---------- |
| 200  | 2,025,108,415  |       | 55      |       | 1908       | 246            | 455        | 38317      |
| 400  | 2,995,959,667  | 1.48  | 116     | 2.11  | 2108       | 446            | 855        | 39917      |
| 800  | 6,783,084,217  | 2.26  | 346     | 2.98  | 2508       | 846            | 1655       | 43117      |
| 1200 | 13,137,181,261 | 1.94  | 736     | 2.13  | 2908       | 1246           | 2455       | 46317      |

`count` (`Count(.Succ(n))`):

| n    | instructions   | ratio | peak MB | ratio | token requests | candidates | unfoldings |
| ---- | -------------- | ----- | ------- | ----- | -------------- | ---------- | ---------- |
| 200  | 1,493,220,430  |       | 44      |       | 208            | 401        | 25738      |
| 400  | 2,929,974,092  | 1.96  | 103     | 2.34  | 408            | 801        | 26138      |
| 800  | 8,589,338,668  | 2.93  | 335     | 3.25  | 808            | 1601       | 26938      |
| 1200 | 18,071,773,898 | 2.10  | 725     | 2.16  | 1208           | 2401       | 27738      |

`push` (N pushes onto a `Vec`): 200 is 93,513,850,049 instructions and
733 MB, with 2944 token requests, 6147 candidates, 479 goals and 418
scopes read. 400, 800 and 1200 stop at LUS9002.

Every count grows by a constant per event; goals and scopes read do not
grow on `exact` and `count`. So no routine is called more often than the
events. Each call costs more as the body grows: the token search reads
every local, every checkpoint copies the uses and the other tables, and
every meta abstracts over every local. Peak memory grows faster than the
events, so something keeps O(scope) per statement alive. The first
suspect is the shared table of names: a checkpoint shares it, and the next
`set_name` copies it.

The access content named (43c34424, reverted by 78e887dd): `exact` and
`count` the same; `push` 3 is 8.8e9 instructions, and `push` 50 is 5.45e12
instructions and 11.7 GB. A hole receives every name as the definition of
its binder, written out in full (`hypotheses::refinements`). Written with
the names before it, each would be one step, but a hole runs with names
off from outside (`Ctx::hole`, `ask_quietly`, `decide_holes_in`).
Undecided: hole decisions have to read names as definitions over the names
before them, and stop writing values out.

## Holes read names

A hole now reads every name, as every other reader does. A name binder
gives the refinements of a site its definition written over the names
before it (`hypotheses::refinements`, with `Cx::hide_name` keeping the
name off its own definition). `names_away`, `without_names` and the
`names_off` counter are gone. `std/`, every example and the five fixtures
check with this alone: no hole needed the decider to read through a name,
so no fixture failed and none was added.

The ask memo of `Ctx::ask_as` keyed a goal by its `Debug` text, which
writes a value as a tree. Once the content of an access is named, each push
of a `Vec` refers to the index before it more than once, so the key grew
x4 per push: push 9 took 449 MB, push 10 went past 1 GB. The key is now the
goal quoted with its names and printed verbose (`Ctx::goal_text`).

Measured with a guard that kills the run past 1 GB or 60 s
(`release`, one run each; base of the run, std included, about 9.5e9 for
push, 1.0e9 for count):

| body      | instructions | peak MB | statements | token requests | goals asked |
|-----------|-------------:|--------:|-----------:|---------------:|------------:|
| push 3    | 9.61e9 | 89  | 1813 | 383  | 282 |
| push 12   | 9.94e9 | 94  | 1876 | 500  | 291 |
| push 25   | 10.73e9 | 103 | 1967 | 669  | 304 |
| push 50   | 13.78e9 | 156 | 2142 | 994  | 329 |
| push 100  | 30.66e9 | 423 | 2492 | 1644 | 379 |
| push 200  | stopped: memory over 1 GB | | | | |
| exact 100 | 1.75e9 | 36 | 1808 | 146 | 61 |
| exact 200 | 2.02e9 | 55 | 1908 | 246 | 61 |
| count 100 | 1.10e9 | 28 | 1665 | 108 | 0 |
| count 200 | 1.48e9 | 44 | 1765 | 208 | 0 |

The counts are linear. Push above its base is 1.2e9, 4.2e9, 21.1e9 at 25,
50, 100: 3.5 then 5.0 per doubling. The profile of push 100 puts it in the
holes decided at the end of the definition (`Decide::arithmetic_hole` →
`translate_held` → `Translation::read_hypotheses` → `Translation::name` →
`converts_unsolved`): each hole reads every hypothesis of the scope
(`ScopeRead::for_goal` starts from all), and naming each atom scans every
atom before it with a conversion. One hole per push, so the cost is
cubic. Reading only the hypotheses whose atoms the goal reaches would make
it the goal plus what it reaches, but a goal would then no longer close
from a contradiction among hypotheses it does not reach: that is a rule of
`lang.md` 3.1, not a change of cost alone.

## The cube taken out of the holes

Three counts were added to `--timings`: holes decided at the end of a
definition (each try), hypotheses read into a problem of arithmetic, atoms
compared by conversion when one is named; and a fourth, goals read under
every hypothesis after the rings did not decide them.

Before, at push 25/50/100: holes at the end 136/161/211 (linear),
hypotheses read 9014/10994/18794 (quadratic), atoms compared
54147/134647/759772 (cubic). Each hole read every hypothesis of its scope,
and each atom new to the problem was compared with every unknown before it.

`Translation::name` now finds an atom by the identities of its arguments
first (`Translation::named_before`). In push it changes little: the atoms
there are new ones, two for each push, and a new atom is still compared with
every unknown before it.

`Decide::rings`: a hole is decided first under the facts its goal reaches,
then under all of them, which is the decision as it was. Two rings, each
tried only where it is bigger than the one before and smaller than the
scope: the facts that mention a variable of the goal, then every fact
reached through a chain of facts that share a variable. A definition in
force counts as an equation between its variable and those of its value.
A goal that mentions no variable, `Empty`, reads every fact at once. One
ring alone was too tight: in `std/prelude.lus` it missed `a < c` from
`a < b` and `b < c`, and the facts of a variable a branch defines; the
chained ring proves all of those.

For compiler.md: a hole reads the hypotheses its goal reaches first, and
all of them only if that fails.

How often the whole scope is read after the rings (each file with what it
imports): 427 times for goals that are not proved under the whole scope
either, which a failure reads by rule (most are the probes of `std/vec`,
80 in each file that imports it, and 5 shared by most files); 16 times
for goals proved there: 2 in `std/arc.lus` (and `examples/arc_shared.lus`),
which close by a contradiction among facts the goal does not reach, and
the rest (`binary_search` 2, `counter` 1, `tagged` 8, `widths` 1) where
one ring is too tight and the chain reaches the whole scope, so the second
ring is skipped.

| body       | instructions | peak MB | holes at end | hypotheses read | atoms compared | whole scope |
|------------|-------------:|--------:|-----:|------:|------:|---:|
| push 25    | 11.13e9 | 105 | 136 | 9563 | 42499 | 80 |
| push 50    | 13.27e9 | 161 | 161 | 9638 | 42724 | 80 |
| push 100   | 21.74e9 | 455 | 211 | 9788 | 43174 | 80 |
| push 200   | stopped: memory over 1 GB | | | | | |
| exact 200  | 2.03e9  | 54  | 68 | 599 | 1266 | 5 |
| exact 1200 | 13.17e9 | 734 | 68 | 599 | 1266 | 5 |
| count 200  | 1.48e9  | 44  | 24 | 79 | 226 | 0 |
| count 1200 | 18.06e9 | 724 | 24 | 79 | 226 | 0 |

Every count of the decisions is now linear in push and flat in exact and
count. What is left is not in the decisions: instructions and the peak
grow faster than any count (exact 200 to 1200, six times the statements:
peak 54 to 734 MB). That is the tables of `Ctx`: the names table copied
whole at each checkpoint, the token search over every local, the metas.

## The table of names, kept by state

A saved stack of definitions held the table of names by `Rc`, and the
first name given after a save copied the whole table: 40607 entries
copied at exact 200, 1443607 at exact 1200. The table is now kept by state:
each name given or taken back is one node over the state before it, never
changed, and a saved state is the number of its last node. The by-level and
by-identity tables are those of the current state; `swap_defs` goes to the
other state through the state both come from (the rerooting of persistent
arrays: Baker; Conchon and Filliâtre for union-find). Nothing is truncated
at a rewind: a scope entered again (`Ctx::enter_scope`, a waiting
equation) may give names in an older state while the newer one is saved,
so no state can be dropped then.

| body       | instructions | peak MB before | peak MB now |
|------------|-------------:|------:|------:|
| push 50    | 13.34e9 | 161 | 159 |
| push 100   | 21.80e9 | 455 | 451 |
| exact 200  | 2.02e9  | 54  | 50  |
| exact 1200 | 12.98e9 | 734 | 541 |
| count 200  | 1.47e9  | 44  | 38  |
| count 1200 | 17.88e9 | 724 | 529 |

What is left of the peak is the metas. Measured with a counter not kept:
metas made 6231 and 8231 at exact 200 and 1200 (two per statement), and
the binders summed over them 121172 and 2925172; push 50 and 100, 376465
and 1103590. A meta is a `Pi` over every binder in scope and is applied to
a spine of every local (`Ctx::fresh_meta`: "an unknown costs the number of
binders in scope in new nodes, at every use"). So the metas are the
quadratic part of the peak, and the next change.

## The metas by reference: the design, before the code

Where the peak of exact 1200 (541 MB) is, measured with counters not kept:
the term store holds 2944096 binders of telescopes, 4530518 entries of
argument lists and 1577147 terms (135096, 304518, 145147 at exact 200), all
quadratic, about 150 MB; most of the rest is the spines the values hold.
Each meta is a `Pi` over every binder in scope (`closed_over`) and every
use is `App(Meta, [Var ...])` with a spine of every local (`applied`).

The shape to reach (Lean 4's `LocalContext` by reference; Agda's shared
context):

1. A persistent telescope of the scope, the same structure as the table of
   names (`Names`: an arena of nodes, a state is a number, `go_to` by the
   state both come from): one node per binder, with its name, type and mark.
   A meta keeps the node of its scope and its type written in that scope,
   at levels: no `Pi` at birth.
2. The spine is implicit: `Term::Meta(m)` alone stands for `m` applied to
   the variables of its scope by level. `eval` gives `Flex(m, [])` where the
   environment is the identity on the first `k` levels, and a materialized
   spine otherwise. The test must be constant: an `Env` keeps how long its
   prefix is that holds only `var(j)` at level `j` or a definition the
   elaborator pushed (a solution never mentions the variable of a defined
   local, since the environment gives its value). Applying a local function
   to real arguments is the case that materializes.
3. A materialized spine must be told apart from an application of a meta of
   function type to arguments of the program: a new `Elim::Scope(Args)`.
   That is 74 sites that walk eliminations (53 of `Elim::Match`, 59 of
   `Elim::Proj`), which the compiler finds, plus about 110 of `Value::Flex`
   and 45 of `Term::Meta`.
4. Solving `Flex(m, [])`: the solution is the value itself, checked to
   mention no level at or past `k` (`checkAssignment`); an unsolved meta of
   a larger scope in it is pruned to a fresh one of scope `k`. No lambda and
   no renaming. A solved `Flex(m, [Scope(args)])` evaluates the solution
   written at depth `k` in the environment of `args`.
5. What reads a meta's type as a `Pi` (`holes::Decide::solve` and
   `parts_of_goal`, `unify::inner_telescope`, `solution_from_type`,
   `Ctx::solution_here`, the printers in `error.rs` and `matching.rs`,
   `lus_decide::closed`) gets it materialized from the telescope node, once
   per decided hole: the cost a hole already pays to read its site.
6. `closed_over`, `rename` and `weaken`: a term moved where levels change
   meets an unsolved meta with an implicit spine; it is materialized there
   (`[var(j) | j < k]`) and renamed as today.

Estimated reach: `lus_core` (meta.rs, eval.rs, quote.rs, zonk.rs, value.rs,
conv.rs), `lus_elab` (ctx.rs, unify.rs, unify/rename.rs, holes.rs, call.rs,
tokens.rs, measure_search.rs, matching.rs, error.rs), `lus_decide`
(closed.rs).

## The token search by an index

Counted with counters not kept, at exact 200 and 1200: 1261 and 5261 reads
of the scope, which went over 167061 and 5774061 locals and 81441 and
2883441 uses: every request read every local from the start of the body,
and rebuilt the table of uses by local (`Uses::noted`).

`tokens::scope::Index`, kept in `Ctx`: the places of the locals that hold
a token not used, by the former of each token, and apart the places of
the values a fact of a former may stand in; and the uses by local. A local
is read into it when a read first meets it (a kept read, as before); a
place whose tokens are all used leaves the part of the tokens; a
truncation cuts it; an edit in place reads the local again. A local whose
read stood on an unknown or a definition is in `volatile` and read at every
request. Where the scope goes back (a rewind, `enter_scope`, a new
definition) or a use is taken back (`take_token_uses`, the cut of uses in
`truncate_locals`), the index is made again on the next read: those are
constant in the length of a body (65 rewinds, 236 entries, 604 takes at
both sizes). Under `tried`, each indexed read is checked against a read of
every local. A read for an error still goes over every local.

After: places read 1350 at exact 200 and 5350 at 1200 (about one per
read). In push the token places grow with the pushes (16968 at 50, 43718 at
100): the tokens push leaves in scope, or read as volatile.

| body       | instructions | peak MB | before (instructions) |
|------------|-------------:|--------:|------:|
| push 25    | 11.14e9 | 104 | 11.13e9 |
| push 50    | 13.25e9 | 159 | 13.34e9 |
| push 100   | 21.75e9 | 451 | 21.80e9 |
| push 200   | stopped: memory over 1 GB | | |
| exact 200  | 1.96e9  | 50  | 2.02e9 |
| exact 1200 | 10.00e9 | 541 | 12.98e9 |
| count 200  | 1.43e9  | 39  | 1.47e9 |
| count 1200 | 15.89e9 | 529 | 17.88e9 |
## The metas by reference: what was built

A meta refers to its scope instead of copying it.

- `lus_core::meta`: the tree of scopes is an arena of nodes, one per binder
  the elaborator brings into scope (`Ctx::push`), each with its parent, level,
  name, type, mark, whether a solution may name it (`kept`: every binder but a
  transparent binding that is no name), how many transparent bindings are at
  or below it, and a skew-binary jump pointer (Myers) for the ancestor at a
  level in logarithmic steps. A meta keeps the node of its innermost binder,
  the depth, the environment as it stood (shared), and its type written in its
  scope. Nothing is copied at birth: `fresh_meta` is constant in the scope.
- `Term::Meta(m)` alone is `m` applied to the variables of its scope by level.
  `Term::MetaIn(m, args)` is `m` read in another scope: one value per level a
  solution may name. `Elim::Scope(args)` is the same on a value, only ever the
  first elimination of a `Flex`.
- The identity test is the lineage of an `Env`: each node says which scope it
  is (the elaborator's pushes carry their node, `Env::push_in_scope`), then a
  run of variables at their own level. A meta reads its own scope where its
  node is an ancestor of the lineage's top (`MetaStore::reads_own_scope`,
  logarithmic), or past it where the run of variables covers its scope and
  the scope has no transparent binding there. Elsewhere `eval` reads the value
  of each kept level and gives `Flex(m, [Scope(args)])`, or `Flex(m, [])`
  where each is what the scope gave it (the variable, or the very value of a
  name).
- A solution is a value of the scope and a term at its depth (rename's output,
  or the quote of a decided value). The value is that term evaluated in the
  environment the meta was made in; a reading in another scope evaluates the
  term under the values `Scope` gives (`eval::solved`, `substitute`).
- Readers that want a `Pi` get it from the tree: `meta::closed_type` (holes,
  `lus_decide::closed`), and a closed solution comes back through
  `meta::opened`. `Ctx::closed_over` stays for goals asked in place.
- Moving terms: `weaken`/`weaken::rename`, the binder taken out in
  `matching.rs`, and `lus_decide::closed` write a meta whose scope the move
  changes as `MetaIn` with the variables of its scope (`meta::scope_written`).
  `quote` writes `MetaIn` wherever the variables are not written as
  themselves. `strict::free_variables` counts the levels a meta reads.

### Where the design did not hold as written

1. **A definition is not always what the scope gave it.** The design kept a
   prefix "variable at its own level or a definition the elaborator pushed".
   The elaborator also pushes definitions *at the levels a meta read as
   bound*, as a substitution: the entry of a `loop` defines the state
   variables as the initial values and reads the loop's types there
   (`std/chain.lus` `drain`: expected `Acc(Lt, length(items'1))`, found
   `Acc(Lt, length(items))`). A count of such a prefix says yes there. The
   lineage replaces it: a definition keeps the identity only on the scope's
   own path.
2. **A meta that stands for a term of the source** (`fresh_term_meta`, the
   casts of 3.4) names transparent bindings by their variable, so that the
   solution keeps the binding the source wrote (`fit_exact(long)` in
   `std/bytes.lus`). Its variable is the binding's value wherever it is read,
   so such a meta is never read as its own scope: every reading gives the
   value of each level (`Scope`), and it is born with the variables of its
   scope written out, as before.
3. **The solution is the term evaluated, not the right-hand value.** Keeping
   the value itself (no evaluation) changed what later readers see: a
   projection of a meta solved since stays unreduced, a name written as a
   value, a variable a `match` defined left in. `std/dlist.lus` and holes of
   `std/ghost.lus` moved. The value is now the term evaluated where the meta
   was made, once per solution; a reading of the meta in its own scope costs
   nothing after that.
4. **Zonking reads as before.** A solved meta is evaluated under a fresh
   variable for each binder and quoted, so a name and a binding the source
   wrote come out as their variables.
5. **A type that names what the scope keeps out is no type of a meta.** The
   old `closed_over` failed on such a type, and callers rely on that failure
   (`equal_types::try_cast` takes it as "no cast"). `fresh_meta` checks the
   type over the levels a solution may name (`quote::quotable_over`, a walk
   of the type).
6. **No pruning.** A meta of a larger scope met in a solution is written as
   `MetaIn` over the solved meta's variables where its scope maps there, and
   the equation waits otherwise, as the old renaming did.

The one change seen in output: the type of an unknown in LUS2002 is its type
in its scope (`an_equation_that_only_waits`: `0 function (x: Nat) -> Nat`,
where the old code took the binder of that function for a local). Dumps print
an unknown as `?N` with no spine. In `std/vec.lus` `lend` a cell's type now
writes `index'1`, `index'2` where the old core wrote their values.

### Measured

`release`, one run each, `/usr/bin/time -l`, guarded at 1 GB and 60 s; the
counts are `lus check --timings` (the three counts of the store are at the
end of the run). Linear is 2.0 for twice the events and 1.5 for 1.5 times.
The bodies are those of the sections above (`count` here starts at
`Count(.Zero)`, so its base is a little lower than in the earlier table).

`exact`, before / after:

| n | instructions | ratio | peak MB | ratio | telescope binders | argument entries | terms in the store |
|---|---:|---:|---:|---:|---:|---:|---:|
| 200 | 2.04e9 / 1.83e9 |  | 50 / 41 |  | 135052 / 18351 | 304412 / 140485 | 145026 / 95204 |
| 400 | 3.01e9 / 2.38e9 | 1.48 / 1.30 | 94 / 63 | 1.88 / 1.54 | 376852 / 19151 | 669612 / 143085 | 271426 / 98604 |
| 800 | 6.80e9 / 4.52e9 | 2.26 / 1.90 | 261 / 142 | 2.78 / 2.25 | 1340452 / 20751 | 2120012 / 148285 | 764226 / 105404 |
| 1200 | 13.09e9 / 8.01e9 | 1.92 / 1.77 | 541 / 273 | 2.07 / 1.92 | 2944052 / 22351 | 4530412 / 153485 | 1577026 / 112204 |

`count`, before / after:

| n | instructions | ratio | peak MB | ratio | telescope binders | argument entries | terms in the store |
|---|---:|---:|---:|---:|---:|---:|---:|
| 200 | 1.14e9 / 1.02e9 |  | 35 / 30 |  | 69852 / 8399 | 123250 / 25276 | 70772 / 26730 |
| 400 | 1.60e9 / 1.29e9 | 1.40 / 1.27 | 67 / 51 | 1.91 / 1.70 | 190852 / 8599 | 305550 / 26276 | 135672 / 29330 |
| 800 | 3.34e9 / 2.29e9 | 2.09 / 1.77 | 186 / 127 | 2.78 / 2.49 | 672852 / 8999 | 1030150 / 28276 | 385472 / 34530 |
| 1200 | 6.23e9 / 3.88e9 | 1.87 / 1.70 | 380 / 252 | 2.04 / 1.98 | 1474852 / 9399 | 2234750 / 30276 | 795272 / 39730 |

`push`, before / after:

| n | instructions | ratio | peak MB | ratio | telescope binders | argument entries | terms in the store |
|---|---:|---:|---:|---:|---:|---:|---:|
| 25 | 11.16e9 / 11.18e9 |  | 104 / 113 |  | 287706 / 181882 | 1639183 / 1737069 | 639236 / 876200 |
| 50 | 13.32e9 / 13.65e9 | 1.19 / 1.22 | 160 / 163 | 1.54 / 1.44 | 510266 / 254667 | 2664342 / 2829228 | 862520 / 1312357 |
| 100 | 21.85e9 / 25.01e9 | 1.64 / 1.83 | 451 / 446 | 2.82 / 2.74 | 1340341 / 515192 | 7984008 / 10242269 | 2145738 / 4037050 |

`push 200` stops past 1 GB before and after.

- On `exact` and `count` the three counts of the store are flat: from 200 to
  1200 events the binders go 18351 to 22351, the entries 140485 to 153485
  (`exact`), about 4 binders and 13 entries per event, where they grew as
  the square of the events. The peak is halved at 1200 and instructions
  drop by 39%. Both still grow faster than the events (1.9 for 1.5 times):
  what is left is not the metas, but the token search over every local and
  the checkpoints, as the sections above say.
- `push` is no better: fewer binders, but more entries and terms (push 100:
  4.0M terms against 2.1M). A meta that stands for a term of the source
  (each literal `item = i` is one, `literal::deferred`) is read with the
  values of every level of its scope wherever it is read, since its
  solution names bindings by their variable; that writes the scope out at
  each reading, as the spine did, and quote writes it again as `MetaIn`.
  Reading such a meta as its own scope where the environment is the
  scope's own path was tried and broke holes of `std/ghost.lus` and
  `std/bytes.lus`: an unsolved one read so is then moved into the closed
  binders of a hole with a binding the hole leaves out. Not resolved; the
  next step is a meta that stands for a term carrying the bindings it may
  name apart from the others, so it is read as its own scope and only the
  bindings are given values.

## The push regression, found again

The cause was not the metas that stand for a term of the source: on push
50 no meta of that kind is read in another scope. It was `closed_type`,
which wrote the closed type of a hole again from the tree at every
decision, quoting the type of every binder each time (324077 of 1354192
terms on push 50). A hole now keeps its closed type, written where its
site is noted through the binder types `Ctx::closed_over` keeps once per
scope, as every meta did before (3f6e1505).

The binding-apart design was tried anyway: a meta that stands for a term
reads its scope as a plain meta does, and a reading in another scope
evaluates its solution with each binding written as its value. It broke
`exact_in` of `std/bytes.lus` (LUS9002 in the objective walk): such a
meta read as its own scope is a pattern, so `given_by` solved it with the
argument's value, and `fit_exact(long)` came out with `long` written out.
Reverted.

| body | n | instructions before / now | peak MB | binders | entries | terms |
|---|---|---|---|---|---|---|
| push | 25 | 11.16e9 / 10.66e9 | 104 / 101 | 287706 / 132541 | 1639183 / 1201808 | 639236 / 567304 |
| push | 50 | 13.32e9 / 12.42e9 | 160 / 139 | 510266 / 167176 | 2664342 / 1661817 | 862520 / 746136 |
| push | 100 | 21.85e9 / 19.50e9 | 451 / 355 | 1340341 / 283901 | 7984008 / 4829308 | 2145738 / 1878679 |

"now" includes the merge of the token index of `research/trace`.

## What a run keeps

`lus check --root std=std std examples`, one process, release, at
3f6e1505 with the counters of the commit after it:

| | count |
|---|---:|
| terms in the store | 1419074 |
| terms the signature reaches | 226163 (16%) |
| argument entries | 2982086 |
| argument entries the signature reaches | 341559 (11%) |
| telescope binders | 365935 |
| telescope binders the signature reaches | 41183 (11%) |
| metas | 30839 |
| scope nodes | 28405 |
| name nodes | 426 |
| peak, whole run | 296 MB |
| peak, the kernel off (elaboration and passes alone) | 250 MB |
| the store itself (capacities of its tables, measured once) | 84 MB |

Everything grows monotonically: after each definition the store, the
metas and the scope nodes are what they were plus what it made, and
85-90% of the store is reached by nothing a later reader reads. But the
store is 84 MB of the 250 the elaboration peaks at, so dropping all of
its dead part takes the whole run near 190 MB, not near the worst file.

Letting the metas of a finished definition drop their environments,
closed types and the types of their scope nodes (tried, not kept) moved
the peak by 2 MB: the metas are not what is retained.

The compaction the store needs, not done: at the end of a definition,
copy what its globals, static cells and new types reach of the nodes and
side tables made since the definition began (lets, matches, fixes,
telescopes, term lists, branch lists, forms, decided holes and their
evidence) into place from the definition's mark, and rewrite the
signature entries through the map. `map_children` rebuilds a node through
the store, but it reads side data from the store being cut, so the copy
has to read a snapshot of the tail (`TermStore::delta_since` takes one)
and write each kind of side data again itself. The pipeline is safe with
it: its mark is at or before the definition's. What else holds the ids
of a finished definition (`CheckInfo` by `LetId` and `FixId`, the table
of closed computations) has to be read again.

What the other 166 MB are is not measured: the allocator keeps what a
definition freed, the signature is cloned for each piece handed to the
kernel, and the ASTs of every module stay. A heap profile of the whole
run is the next step before the compaction.

## The heap of a whole run, profiled and cut

`cargo build --release -p lus_cli --features heap-profile` builds `lus`
over dhat instead of jemalloc; a run writes `dhat-heap.json`. Below, what
is live at the peak of `lus check --root std=std std examples`, by the
first part of the compiler on the stack (dhat's peak is live bytes):

| | at 3f6e1505 | after 239212a5 |
|---|---:|---:|
| live at the peak | 289.4 MiB | 201.9 MiB |
| the elaborator's store (`TermStore`) | 92.2 | 92.2 |
| values of evaluation | 66.7 | 51.9 |
| copies of the scope (`Ctx::scope`, `site_here`) | 41.1 | 4.5 |
| locals pushed (`Ctx::push`, the log of their changes) | 22.4 | 1.2 |
| the kernel | 15.9 | 15.9 |
| the kernel's copy of the store (`StoreCopy`) | 11.5 | 11.5 |
| metas (`MetaStore`) | 10.8 | 10.8 |
| ASTs, parser, session | 3.1 | 3.1 |
| signature | 0.5 | 0.5 |
| other | 25.1 | 10.2 |

- The signature is not cloned per piece in any way that costs (0.5 MiB),
  and the ASTs of every module are 3.1 MiB: neither is worth a change.
- The store's figure holds the moment it doubles a table, the old and the
  new buffer at once, which is where the peak falls.
- The allocator keeps little: the peak resident size under jemalloc
  (296 MiB, 198 MiB) is within a few MiB of dhat's live peak.

What a finished definition kept, and what was done:
1. The log of the changes of the locals (`locals_log`), which a checkpoint
   takes back by, was never cut: it held every local of every definition.
   A checkpoint never outlives its statement, so `begin_definition` drops
   it. The sites of holes each kept a copy of every local in scope; once
   their definition is done they keep where they are and which unknown
   (`HoleSite::forget_scope`). The metas let go of their environments and
   closed types, the scope nodes of their types (`MetaStore::release`).
   239212a5.
2. The store: each definition, once done, cuts the store back to its mark
   and writes again what the signature reaches of what it made
   (`TermStore::cut_back`, `Tail`, `Signature::relocate`); its metas lose
   their solutions. Only `elaborate_each`, the command line's run, turns it
   on: the tests that read metas and sites after a run keep the store
   whole. 59b41a0c.

| | whole run, peak | worst file (vec, lend, heap) | terms in the store | instructions |
|---|---:|---:|---:|---:|
| 3f6e1505 | 296 MiB | 89 / 91 / 90 | 1,419,074 | 29.07e9 |
| 239212a5 (the scopes let go of) | 198 MiB | 76 / 78 / 78 | 1,419,074 | 28.92e9 |
| 59b41a0c (the store cut back) | 111 MiB | 58 / 56 / 59 | 232,014 | 29.07e9 |

The signature reaches 225,982 of the 232,014 terms left. The whole run
now peaks under twice the worst file; what is left above it is the
kernel and its copy (about 27 MiB) and the definition being elaborated.

## Where paths meet, the trace is a field (for lang.md 2.6 and 2.8)

Proposed sentences, for whoever writes lang.md:

- 2.6: "Where the branches of a `match` leave the `Host` with different
  traces, what each branch did is a field of the branch's value, and the
  trace after the `match` is that field in front of the trace the `match`
  started with, whatever the scrutinee."
- 2.8 (loops): "A loop that carries the `Host` as a state and is not the end
  of its body gives the `Host` back beside its value at every exit: at the
  trace the loop started from, behind what the loop did, which is a field
  of its value. A loop whose value takes the `Host` gives nothing back
  beside it."

Two defects this settled, both of the trace leaning on a reduction the
kernel may not make (rule 6 of lang.md 1.3): the finder's step left a
`.Cons` in front, and the bottom, to conversion, which reduced `append`
over a trace resting on a value read at run time through a definition a
branch made; and the merge of a `match` on a variable wrote the trace as a
`match` of the variable over the traces. Each step is now a lemma of the
prelude (`append_nil_front`, `cons_same` with `append_cons_front`,
`append_same`, `append_assoc`), and the trace always leaves a `match` as a
field. The disagreement itself, that the elaborator reduces through a
branch's definition a call rule 6 says is no term, is #522's, with
`m10.lus` as its reproduction.
