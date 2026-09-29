# Review of the core's lends pass

The WP is ML1 (commit `aeaafce`, `briefs/ml1.md`). Read the row ML1 of
`plan.md` section 7 (what it built and what is owed), the rows MK2,
MK2b, MK2c, `reviews/mk2.md` (the kernel's decisions, which hold for the
core too), `c5.md` 3.1 and 3.2, `lang.md` 2.7, 2.10 and 4.6.

No `.lus` program reaches the pass yet (the elaborator refuses every
lend), so write cases as core terms, as `lus_core/tests/lends.rs` does,
and run them. Look hardest at:

- the forward walk with the rest of the path as a stack: can a use that
  comes after a lend escape the set of later mentions (a branch, a loop
  body, a lambda, a `match` scrutinee, a default, a let value, a call
  argument, a body applied where it stands)?
- citing: every cell a live value's type can carry, transitively,
  through tuples, arrays, `Place::Term`, a lend variable's type; what is
  owed (constructors' field types) aside.
- overlap: prefix, fields, indices apart only by closed numbers or a
  proof, a pointer step; a move that frees behind `Ptr`s.
- LUS4013: a lend of a local, or of a by-value parameter, that leaves by
  the tail, a write into an outer cell, a loop's `self`, a record field.
- the pass runs only after a clean usage count: can a program with a
  lend error be accepted because of that?
- the codes and messages against `lang.md` 6 and 4.6.
