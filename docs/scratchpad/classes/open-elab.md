# elab (#239): items and their state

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

## Paused

Development paused by the owner. Branch `classes-atkt1t-g2hjyr`, last
commit 10a04b7a (`wip:`). The trunk is at 4483c6c2, merged in (54dba46c).
Nothing of group B is on the train.

## In progress

- left.md:41, L566: a field a pattern binds in a value held `tracked` is
  out of the program (lang.md 2.4). The elaborator side is 4f14333e and the
  kernel side 39d654a5 (`classes-k16wfw`). Walk's group D batch 2 carries
  both (candidate 5b923a4e, T4 running at the pause). My branch carries
  neither: 6b6dd31b reverts 4f14333e here. Next: check it reached the trunk.
- left.md:23: an address that is a `match` on a call or on a name with a
  value, answered under each constructor (lang.md 4.6). `wip:` 10a04b7a on
  this branch: cases.rs, matching.rs, memory.rs, the tests and snapshots of
  elab_tokens_cases, an elab/fail fixture renamed, and the lang.md 4.6 and
  rationale.md text. Next: read the diff and the new snapshots, run fmt,
  clippy and nextest of lus_elab and lus_cli, then fix what fails. Reword
  the commit (no `wip:`) before it goes into a candidate.
- data's rule of lang.md 2.15 (7c1af0a5, narrowed by ea0da7a8, on
  `classes-atkt1t-3vnbt3`): a result `const U` is written only on the type
  of a top-level definition or a declared function. Mine: (1) a function
  with a body other than a top-level definition's value (a lambda, a local
  function, a `Fix`, a fuelled one, a curried result) whose result is
  `const U` is LUS2018 at the `const`; today it runs in the checker
  (function.rs `SelfAs::Local`, `note_checker_function`). (2) A `const`
  result written on any other function type (a binder's type, a field, a
  tuple, a type argument, a result type, an annotation) is LUS2018 at the
  `const`; syntactic, no mark on values (#238 rejected a core flag). Then
  remove `note_checker_function` / `is_checker_function` and their uses in
  call.rs and block.rs. Nothing is written yet. The keys and `Type` binders
  are data's core check.
- data's L471b (6a6b14e1, lang.md 1.3 rule 6): one change in the core's
  `fill_actions`, which the elaborator uses (top.rs `actions_of`); call
  sites already read a callee by type (hoist.rs `calls_an_action`). Next:
  when data's commit lands, run `via` and a caller of it through the
  pipeline.
- left.md:78, the 64 moves: settled, under Closed.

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
