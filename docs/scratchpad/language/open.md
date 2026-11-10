# Left open

What the language work leaves for the next round: defects still failing,
work deferred when the scope of wave 2 was frozen, findings of the reviews
not carried out, and what was learned about working. When this round closes,
this file moves to the next round's folder. The status of each defect is the
last full run of `wave2/final`, async programs included.

## Defects still failing

All are async; async was out of this round. Each keeps a failing case.

- **29 programs that await a group fail with LUS2006** (every `build/`
  program whose async body awaits `join_next`: `a_group_of_one_task`,
  `a_bounded_map_*`, `a_race_of_two_tasks_in_a_group*`, …). The cause is in
  the lowering, not in the derivation of levels:
  - `machine.rs` gives `name#plain` one parameter `child#` to await every
    future, so `std.driver.Machine` stands at one level for every `await`.
  - Awaiting `join_next`, whose arguments hold the group's machine as a
    value, needs a level above that one. The cycle is real under 1.4.
  - Fix: one `child#` per `await`, or per callee, each at its own level.
  - The old checker accepted these because it never recorded the
    constraint: one binder at two levels. It could not be exploited, since
    only the lowering writes `#plain` and `#plain` never runs.
- **`a_child_awaited_at_its_parents_family`**: LUS2006 on `child`, whose
  arguments hold a type family. `std/driver.lus` is one cycle of 251
  forward declarations sharing one set of levels. `Without` and `Seats`
  store a task cell with `F.Arguments` in memory, which pins every
  machine's `Arguments` to the lowest level. Fix: take `Machine`, and what
  the driver needs of it, out of the cycle with `Seats` and `Without`.
- **`a_task_stepped_through_its_mailbox`**: LUS4001 at main.lus:168, the
  token `one.access` used twice in `driver.take_request(…)`, which takes
  the result of the hand-written `step`. The fixture or the checker's token
  rule for that result is wrong; not triaged. Two LUS2020 warnings at line
  162 also stand.
- **Two awaits of `room()` in an async root** (`a_spawn_on_a_full_loop_*`,
  LUS2002 on a slot of the frame, 2.5 and 4.11). Not investigated.
- **`lus check` of `bench/async` runs away**: 10 GB after 7.5 minutes.
  Not triaged.

## Deferred when the scope was frozen

- **K9**, the kernel's check of the reading tree: an unfinished patch is
  Board file `f_f40hdobqds`. With it the kernel refuses 5 std definitions,
  because the arguments of a `Fact` node are quoted at the checker's scope
  depth and read in the kernel's opened scope. Quote them at the walk's
  depth on both sides.
- **The rest of K8**: the checker should write `At` when it writes a call's
  solved arguments. Then the bare-address matcher can go (`at_some_values`,
  `full_cell`, `full_address`, `bind_erased`, the `app_type` fallback).
- **1.1**: the facts of tokens as erased observations, one form for five
  facts (design in Board file `f_e1cx0izmgb`, notes of #810).
- **1.3**: fixed arguments compared by 3.2 and 3.1 after the moves: a second
  pass at the end of `ask_held`, a `by_proof` flag on `Fit`,
  `same_argument` through `memory::same_by_proof`; 4.6 rewritten.
- **Arithmetic**: 5c (`Not(P)` gives hypotheses of `P`; work in progress in
  Board file `f_f4s6jb44uf`, the kernel part does not work), 5e, exact
  vector arithmetic, R1 (hoisting by types), R4a (`numbers.rs` reads an
  operand more than once), R4b (`dependent_calls` tries every ordered pair).
  Research notes: Board file `f_qy65suoady`. With std, `a * b` of two signed
  variables bounded by ±100 still gives LUS3008 at i16 and i32.
- **Join points for or-patterns**: the backend lowers each copy of a shared
  arm where it stands, so the rule of 5 that no code is copied is decided
  and not done.
- **Levels**: lossless minimization; `LevelContext.edges`, `within` and
  `aliases` are the checker's own now and could move to a checker table;
  the store keeps the copies of decided holes a renaming leaves.
- **Narrow read**: a program needs `std.bytes` imported. Move its moves and
  laws next to `retype`.
- **Cache**: joins in block records; `statement_mode` in the block key;
  cycle orders; block records for a statement that gives a forward-declared
  global its body. Notes in Board file `f_k14t1cl7k0`.
- **Facts**: the site fallback of "checked once" (holes in `bits.tally`,
  `words.main`, `binary_search` need a local bound to a statement's value);
  the `runs = runs` fixtures (`HoleSolver::solve` reads the goal before
  `decide()` pushes `site.defs_at`).
- **Architecture**:
  - The kernel looks only at the head of a binding's value when it decides
    whether the binding stands in code; the backend walks lets, arms, tuples
    and fields itself. Confirm the kernel's class of such a binding, or give
    the kernel the same walk.
  - The kernel's `layouts` module may be dead now.
  - The LUS6002 text of `lower/shown.rs` differs from the old printer.
- **Kernel cost**: typing a hypothesis deep in a projection chain grows
  faster than its depth (0.5 s at 1,000 records, 55 s at 5,000);
  `eval_taken_apart` nests once per record.
- **The `work` test's limit** is now 650 calls a statement, where both sizes
  take 588. Decide whether it should assert the same count for both sizes
  instead.

## Speed

Measured at the end of wave 2 on the Mac, checked profile, `std/` and the
examples, `LUS_CACHE=off`, against the base `a7953e41b`:

| | base | `wave2/final` |
|---|---|---|
| user time | 19.4 s | 30.6 s (+58%) |
| instructions | 362 G | 562 G (+55%) |
| peak memory | 1.24 GB | 1.58 GB (+27%) |
| types and holes | 14.1 s | 20.5 s (+45%) |
| kernel, after elaboration | 0.3 s | 9.4 s |
| terms in the store | 1.34 M | 1.58 M |

The work counts barely move, so the cost is in work no count covers. Two
places to profile first:
- the kernel's derivation of levels, which keeps every block's constraints,
  the projections per context and the edges of each global for the whole
  run;
- the elaborator.

## Findings of the reviews not carried out

The reviews are in Board files `f_qguakz4i0q` (equality), `f_hq0qjbpcle`
(comparisons, table), `f_7gxi05xaih` (calls) and `f_e6vzb57ea2` (levels,
the rest).

- **Equality and conversion, no change of behaviour**: `convert` drops the
  types of the scope, so irrelevance and eta for variables work in
  unification and not where holes are decided. `Rows::functions` and
  `Rows::tuples`, and three cast loops in `eval.rs`; proof slots filled with
  values of another type.
- **Not a defect, by design**: the two call tails (`match_with` and
  `apply_binders`) differ on purpose; the library-wide holes of the float
  tests stay, since the core evaluator cannot add a hole per call.

## Questions for `lang.md`

- 1.5 and 2.3 state twice the rule that a `match` on a value of one
  constructor takes its branch where the indices convert. State it once.
- 3.1, 3.2 and conversion: must every comparison know the types of the
  variables of its scope?

## What worked, and what did not

- A review of new code by area, read only, each against an established
  project, then decisions by the owner, then one session per area with its
  own files.
- Write the unsound program before tightening a rule.
- A list of the failures of the base's last full run spares every session
  a run of the base.
- Leaving the async programs out of the sessions' runs hid regressions
  until the final run. Run the async programs once at each merge of a
  level, not only at the end.
- "A failure on the list is old, leave it" contradicted the owner each
  listed failure had. Track every owned failure to its end before a freeze.
- A count for each kind of work keeps a slowdown visible. Where time grows
  and no count moves, add the count first.
