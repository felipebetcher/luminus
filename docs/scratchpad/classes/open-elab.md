# elab (#393, before #239): items and their state

Group B lead: holes, decide, unifier. Feeds: layout (#240), messages (#289).

## Closed

- R1851a, goals print names behind their module, and its test texts: ae5e17a1.
- std.memory edge only where the run has the module; a string literal with
  no `Str` gives LUS1004, not LUS9003: b520ea0c, ae5e17a1.
- L578b, a field left out under `as` and used by itself is reported used
  twice (lang.md section 8, rationale entry): 6309fd2a.
- Reads of a constant grew exponentially with their number: lus_decide
  `contents.rs` `decided` closed a step over every local in scope. Now over
  the locals it names: ce6232a2.
- A `_` given by name inside the value of an erased binder was LUS2021
  (from model): 218b870c.
- A cast array given to an erased binder left its length proof undecided
  (from model): 26af3e56, made cheaper by 658259ea.
- L564b: no defect (data, model).
- Rule 6 in a result type: no defect, the function is erased (data).

- left.md:50, the LUS1005 message for a constructor its module does not
  export: 899e3890, on the trunk at 70622834.
- left.md:78, L456i, the limit of 64 moves in a statement: settled, no
  change. Measured with a counter on the trunk at 70622834: in std and the
  examples no statement takes more than 5 moves; in every `build` and
  `holes/ok` fixture none takes more than 9. A statement meets the limit
  only by asking more than 64 moves itself, such as one call taking more
  than 64 tokens that each need a cut. lang.md section 8 makes that
  LUS9002, a limit of the compiler, which stays. L547d is data's.

## Landed

Trunk `classes-atkt1t` at 41ce3211 (T4 green, check.sh 7869 passed), on
walk's 99039713. It carries B (layout 65de82bd and 52b84082 with messages
5dbfbce0, and the elab work below) and A's 2.15, LUS4026 and L471b (data
31c08062, kernel 05e3be99). clang 21 for the build tests: `apt.llvm.org`
noble `llvm-toolchain-noble-21`, then `LUS_CLANG=/usr/bin/clang-21`; build
with `CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
CARGO_INCREMENTAL=0` for the disk.

## In progress

- left.md:23, an address that is a `match` on a call or on a name with a
  value (lang.md 4.6). The `wip:` 10a04b7a passed T2 as it was (the
  `wip:` subject stays: pushed history is not rewritten). Then 6b90cfda:
  the scrutinee's terms are kept past the undo of the statement, so one
  that holds a function is bound. e4cb5978: a hole of the program in an
  address the search compares is decided there (lang.md 3.1 "When"), so a
  call that takes a proof found by a hole splits; the binding reads a
  local in scope whose value the scrutinee is; a call of a definition is
  read as written in the token types (`matching.rs` `keyed`). Left as
  LUS9001, written in lang.md 4.6: a scrutinee that names an unknown not
  solved yet, and one that holds a function whose body binds a value with
  no local holding it (re-quoting loses the body's `let`; the usage pass
  wants a path as scrutinee). The way through is a name bound before.
- From loops (#397): a cell written in each branch of a `match` on a call
  was LUS4005 at the read after. lang.md 2.6 changed: where every branch
  left the cell full and the scrutinee is no variable, the erased field is
  the value and the content stays `.Init` of it. d68f76ff (meets.rs
  `contents_by_branch`, `Open::init`), rationale 2.6, tests in
  `elab_full.rs`.
- From data (#390), left.md:40, L318d: LUS2028 named `x + 1` and not the
  block. 3f62d314: a block written as an expression is named whole
  (constant.rs `expression_block`); the braces of a body, a loop or a
  branch are stepped through. From messages (#395): a block of one
  expression keeps the span of its braces (lus_syntax `widen_expr`), and
  the suggested `const` braces any binary operator (`one_block`).
- From messages (#395): a literal in the first branch of a `match` with no
  type to go by was LUS2002. f3ebc7f6: a literal whose expected type is an
  unknown waits for the end of the definition, as one whose sign or width
  is an unknown did (literal.rs `deferred`).
- 2.15, settled with data: 9ab96493 (const result LUS2018 at the `const`,
  `own_functions`; local checker functions removed; lang.md and rationale
  2.15), merged with data's 31c08062 (core sides of 2.15, LUS4026 table,
  L471b core b0179143). 8f1424de: the elaborator's LUS4026 reads
  `lus_core::check::order::admitted`; a call that stands erased is not
  judged. T2 green on lus_core, lus_elab, lus_cli but for
  `elab_settled a_call_through_a_field_of_a_key_makes_an_action`, which
  waits for the kernel side of L471b (kernel #392).
- Trunk 7c8bb004 (walk's batch, L566) merged in (78d2cf31).
- From messages (#395): an operator spans the braces of its grouped
  operands, 4b9fecd4 (lus_syntax parser/expr.rs); the LUS2028 text leaves
  out the comments of a block on many lines.
- From model (#398): a forward name inside a labelled function given a
  fuel is its self name too, 4cb0ad3c (`SelfLoopData::forward`,
  `Head::self_names`); test holes/ok/a_forward_name_in_a_labelled_function_with_a_fuel.
- Open, the last LUS9001 of lang.md 4.6: a scrutinee holding a function
  whose body binds a value. `lus_core::weaken` (data's dec7e489) does not
  reach it: the value of a `match` a statement leaves is made again from
  its quoted term (block.rs `settled_match`), so the function's own body
  has lost its `let` before the split sees it. Closing it needs a pass that
  binds a scrutinee that is no path again, with its type. The way through
  (bind the call to a name first) works and is tested.
- 8f1424de must not be merged by sha: its history holds 6b6dd31b, the old
  revert of 4f14333e (L566), which undoes the fix on a branch that has it
  from the trunk. The trunk is right.

## Group B, given out

- layout: R1853a (a lang.md 2.6 rule, agreed), L1143a, L148b, L1123d, the
  LUS4005 of a split read, the layout walk of valid.rs.
- messages: L640, L657c, and L22/L79, a hole inside a `type` in a block
  (decided at the end of the `type`, agreed).

## Handed on

- L644e, constants folded in types: to data and kernel (#238's decision).
- L471a nested: to data, with the `array_form` change to see through `cast`.
- The constants, arrays, address and memory items: to data and backend.
- Loops and statements: to loops.

## Open

- L248a, L254a, L739b, moved to speed (left.md, "Moved"): statement and
  hole time grow with the scope. Reads of a constant are quadratic, no
  longer exponential: 54k, 203k and 904k calls at 5, 10 and 20 reads
  (work.rs). layout's hole-state prototype bought nothing and did not land
  (open-layout.md); messages' `fresh_env` and `closed_over` did (eb895ab).
