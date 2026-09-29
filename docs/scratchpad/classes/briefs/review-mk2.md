# Review of the kernel's lends

The WP is MK2 (commit `3c1460b`, `briefs/mk2.md`), with the fixes of
MK1c after it (commit `e591440`). Read the rows MK2, MK1a, MK1c of
`plan.md` section 7 (the decisions on MK2's questions are in its row),
`c5.md` 3.1 and 3.2 (the ML1 item is the rule), `lang.md` 2.7 and 4.6,
and `docs/scratchpad/compiler/m7.md` "Why a second checker".

The kernel is the trusted base: a program it accepts that `lang.md`
refuses is the worst defect there is. Look hardest at:

- the backward walk of `lus_kernel/src/lends.rs`: can a use that comes
  after a lend in the text escape the set of later mentions (a branch, a
  loop body, a tail call, a lambda, a `match` scrutinee, a default)?
- citing: is every cell a live value's type can carry cited, through
  the types of the variables it mentions, transitively, through a record
  or a tuple that holds a lend, through a `Place::Term`?
- overlap: prefix, indices apart only by a proof or two closed numbers,
  a pointer step (a move of a `Ptr` while its pointee is lent: moving
  the word does not move the cell, but freeing it does).
- the decisions of the row MK2: a lend of a by-value parameter in the
  result is LUS4013; a stuck `Ref match` cites every branch's place; a
  `Ptr` freed out of a record.
- a `mut` used twice whole, a reader written through, a writer's promise
  (`lang.md` 4.6 "`Mut e -> U`"): which of these the kernel checks today
  and which it lets through.

Write cases as hand-built core terms (the kernel's tests show how) and
run them.
