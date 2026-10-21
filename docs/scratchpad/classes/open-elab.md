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

## In progress

- left.md:41, L566: a field a pattern binds in a value held `tracked` is
  out of the program (lang.md 2.4). The elaborator side is dae9ac3f, not
  landed: it lands with the kernel side, which kernel (#287) builds, since
  alone it turns the right acceptance into a LUS7001.
- left.md:23: an address that is a `match` on a call or on a name with a
  value, answered under each constructor (lang.md 4.6). Being built.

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

- L248a, L254a, L739b: statement and hole time grow with the scope. Reads of
  a constant are now quadratic, not exponential: 54k, 203k and 904k calls
  at 5, 10 and 20 reads (work.rs). The incremental scope is shared out:
  layout keeps the closure prefix state in `Reads`, keyed by the
  definitions in force; messages caches `in_scope` and indexes `step_of`;
  I keep `Decide::scope` and `closing`.
