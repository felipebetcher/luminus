# Review of E3b and K5: branch hypotheses, `Empty`, and the kernel's `match`

The WPs are `c2.md` E3b and K5, landed together in commit `e21aabc`
(their brief was `briefs/e3b.md`; read it: it states the contract the
two built against). Commits `811d4bd` and `3afcac4` came after and
touched tests and messages only.

Read `c2.md` sections E3a, E3b and K5; `plan.md` 3.2 (the bullets on
`BranchData.hypotheses`, "A scrutinee that is not a path", the
certificate of an `Empty` goal) and the rows E3a, E3b, K5 and sweep of
section 7; `lang.md` 2.6 (the hypothesis of a branch, the stuck
unification), 2.7 (a binding with a pattern), 3.1 (`Empty`, what a hole
reads) and 3.2.

Look hardest at:

- the kernel: does it refuse a branch whose hypothesis is not the `Eq`
  of its constructor, a dropped hypothesis, an open equation not kept in
  order, a hypothesis counted at runtime? Does `Split::Open` accept only
  what `lang.md` 2.6 allows? Try to prove `Empty` with a hypothesis the
  kernel should not grant.
- `lus_decide`: the `Empty` goal and its certificate; the stand-in
  `Eq(Nat, 0, 1)` through `translate` (row E3b): can it make a refutation
  pass that should not?
- every reader of a branch body in `lus_core`, `lus_elab`, `lus_decide`
  and `lus_backend`: does each push the hypotheses, and does the backend
  count their levels when it indexes?
- `compiler/tests/holes/ok/an_equality_that_needs_a_lemma.expected`
  prints a `match` with `with (_: 0 Eq(items, Nil))` in `difference`:
  say whether that is what 2.6 says and what the printer should show.
