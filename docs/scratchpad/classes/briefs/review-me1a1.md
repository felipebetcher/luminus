# Review of places, twins and writes in the elaborator

The WPs are ME1a1 (commit `23847b1`, `briefs/me1a1.md`) and the first
item of ME1a1b (commit `e37ad5b`). Read their
rows in `plan.md` section 7 (what is built, what is owed, what was
decided), `c3.md` section 1, `c5.md` 3.1, `lang.md` 2.7 ("Writes"),
2.10 and 2.11.

The elaborator writes the core the two checkers read; a wrong twin or a
wrong place is a program checked against facts it does not have. Look
hardest at:

- twins of parameters (`twins.rs`): "full on entry" only when no binder
  type states the content; `fill_twins` at a call: can a callee receive
  the twin of another cell than its argument's, or a stale twin?
- the rebinding after a write, a `1` read, and a call: queued per
  statement and bound at the next boundary; can a read in the same
  statement, after the write, see the old twin? Can a rebind be lost
  (the tail of a block or a function, a nested block, a branch)?
- places from paths through pointers at any depth, and the LUS2011
  messages; a field step through a record in memory whose later fields
  depend on the written one (`lang.md` 2.10, LUS4007 is owed to ME1b:
  report only what the rebinding gets wrong).
- the `Content` coercions and list literals: a value wrapped twice, a
  `.Uninit` accepted where no content is expected, a `contents` inserted
  where the list is already of contents.
- the usage rule of a read of a twinned cell (`usage.rs`).

Write cases as `.lus` programs run with
`lus check --root case=DIR --root std=../std DIR/main.lus` from
`compiler/` (the kernel runs on a run with no other error), and paste
what happens.
