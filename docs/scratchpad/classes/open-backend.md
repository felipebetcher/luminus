# Open: backend, lead of group C

Group C: addresses, memory, statements and loops in `lus_elab`. Loops
(#288) feeds this group. Items are lines of `findings.md` at 12e2a18.

## Closed

- L456j2, the address of an element: does not reproduce on 09e7d2ce. A
  local `Array(u64, 3)` read through `memory.index(at = data.ref, i = 1)`
  and through `data[1].ref`, and `values[i].ref` with `values:
  Ref(Array(u64, n))` and `i` a runtime `u64`, each build and run (exit 2,
  2, 3); the kernel accepts them.
- L1059, the number of byte k of an address: closed by 9a016ecf.
  `value_piece` gives byte `k` of the number of an address as the number of
  `piece(of, k)`, and `freeze_bytes` says a cell that held a piece holds
  its `value` after. The model proves both (`std/bytes.v`).
- L514d (from model), a call that is no term left unbound when a member of
  a cycle is declared before the one that turns out an action: closed by
  0aaaef3c (every other definition whose body mentions it is in between).
- The address of an erased field (from model) was LUS9003: closed by
  4939a399 (LUS2038, through a local and through an address).
- The length of an erased array without `memory.lus` (from model): closed
  by 903f0ad7, `array_len` in the prelude with `Array`; lang.md 2.10 and
  rationale 2.10. The message that stated a length that holds is fixed in
  a7d934d0.
- An erased-function binder read by its mark (from model): an array there
  was no list (LUS2001), and a local array was made a cell (LUS4018).
  Closed by a7d934d0.
- L456k, `Not(Eq)` of two addresses: closed by 4c811417. A goal a call
  leaves out, such as a result field `apart: Not(Eq(a, b))`, was decided
  after the call had taken both tokens, so no pair was read; it now reads
  the pair before the tokens are taken (4.6).
- L663a, a write over bytes held as pieces: closed by 2e09446a. A write to
  a cell whose bytes are held, whole or as pieces, is a `write` (4.6); it
  picked `set` unless an access sat exactly at `bytes_of`.

- L1077a, a `Device` cut by range: closed by 4890d9bb and f25331e0, with
  the build case `register_cut` against C (1766ab5a). A cell, a range from
  `slice` and a field of a register block each build. A call at a field and
  a call at the whole block bound in one statement no longer write a cut
  and a mend in turn until the limit (lang.md 4.6). A half of a field and
  a half of the block in one call pass in both orders of the binders.
- L1077c, LUS4022 of a `Device`: closed by b07667b6. The message names
  "the `Device` of `p`", in a mend and in a cut; lang.md 8 says so.

## Paused

Development paused on 2026-10-21. To resume, read this section first.

**The branch.** `classes-atkt1t-hqa7ft` holds the trunk 4483c6c2, and on top
of it the merges of `fix-examples` (361a3b34, 3b8bb71b) and `fix-lowering`
(19b9156e to 607508b5). Each was tested by its author at T2: lus_cli for
the first, lus_backend and lus_cli for the second. The merged branch has
not had T3 or T4. So: merge the trunk, run T3 and T4, take the train.

**Closed on the branch, not yet on the trunk.**

- left.md:24, the four LUS9001 sites of the lowering (`fix-lowering`):
  - A declared value with a size whose type is not a `Ref`: unreachable,
    LUS2031 of the elaborator comes first; the line is gone (19b9156e).
  - An array value whose length is not closed: LUS6002, "`n` runs;
    allocate it", as lang.md 2.10 and 5 say (00affa57). No hidden
    allocation.
  - An array of empty cells outside a cell: unreachable, LUS2024 or
    LUS2019 come first, now with a fixture (63a47ef1).
  - A struct C takes or gives back that holds a held value: built, by its
    bytes, `byval` and `sret`; lang.md 5 and rationale 5 (607508b5).
- left.md:54, Dekker under a `.Sequential` invariant: closed by 361a3b34,
  the build case `dekker`. Two flags and a turn in one `.Sequential`
  invariant; ghost marks prove one thread inside; it guards a `SeqCell`.
  Plain data is not guarded by the flags: a sequential cell publishes no
  token (rationale 4.10, "A sequential cell is a token of its own"), so
  such data goes through a `Cell` at release and acquire.
- left.md:55, the examples that abort where `spawn` gives the state back:
  stale. On 70622834 all three use what the join gives back, and build and
  run with and without threads. The aborts at the cited lines are other
  checks: an add over a list with no bound (`halves`), `clone` at a full
  count (`arc_shared`, lang.md 4.10 bounds no count of handles), and a
  flag not known to be 0 after `cancel` (`mutex_counter`). The last needs
  `mutex.lus` to let a joined thread prove it holds no guard, a design of
  that library, not a defect of the join.
- left.md:80, the step-17 refusals: closed by 3b8bb71b. No fixture had
  them. "`drop` with no fence" is the fixture
  `a_last_handle_with_no_fence_ends_the_invariant_and_not_the_cell`
  (LUS4019 at `unshare`; with the fence it checks). "A `Stake` moved by a
  `.Relaxed` write" is no refusal now: lang.md 4.10 lets `.Relaxed` move
  what is objective, and the same fixture takes such a `Stake`.

**In progress, `wip` on its own branch, not merged.**

- left.md:26, open parts at a field and at the whole in one call (LUS4018
  for `Access` and `Device`), and a local `Access` split by such a call
  (LUS4019 at its `}`). Branch `fix-rivals`, wip 908947ad, on 70622834. The
  fix is written: a request at a step below another of its call shares the
  token above and waits for it; the end of a local's cell asks part 1,
  mending pieces and joining parts. lang.md 4.6 and rationale 4.6 are
  edited. Tests and three new snapshots are written. The final run of
  lus_elab and lus_cli was stopped before it ended. Next: run T2 on it,
  read the new snapshots and the changed `register_cut` ones, fix what
  fails, commit as a fix, merge.
- A `match` whose branches all end in an empty `match` miscounts their
  uses: LUS4001 "_.held is a token that has no name, and it is used 0
  times" (lang.md 2.6 and 2.14). Found writing Dekker; the smallest case
  is in the commit of `dekker`'s report: `match box { .Box(held = other) {
  match clash(left = other, right = mine).never { } } }`. Branch
  `fix-meets`, wip 8167377f, on 4483c6c2: a 7-line change in
  `meets.rs` `end_probe`, so that where no path falls through no token
  leaves. Not tested. Next: tests (the smallest accepted case, a branch
  that falls through beside an empty one, a refusal that stays), T2,
  merge.

**Next, not started.**

- On `fix-lowering`, found with the four sites:
  - two more LUS9001 sites of the lowering: a type of several
    constructors that needs no tag; one that holds a held array its
    constructor does not lay out in one piece (compiler.md lists both);
  - a `pub` function C calls with such a struct is silently not exported
    (`prototype` gives `None` in `lower/body.rs`): build it, the mirror of
    607508b5, or refuse it with a code;
  - a record held whole made of `[e; n]` fields is one store per leaf,
    against rationale 5 (`held_record.rir` on the trunk has 6,000 stores,
    `held_struct_to_c.rir` 6,000): fill the field by the loop of `[e; n]`
    at its offset;
  - a field of a struct C gave back cannot be read in place in the checker
    ("not known to be full", or too deep), so `held_struct_to_c` reads
    through helpers. Reduce it; it belongs with the read errors layout
    (#240) works on.
- L471b, a call through a function value not held at `0` is an action:
  rule written by data (#241), 6a6b14e1 on `classes-atkt1t-3vnbt3`; the
  core side is data's. The backend asks lus_core
  `check::action::binds_a_new_value`, so it needs no change once that
  reaches it. Then add a build case: `via` called twice through a key whose
  `take` counts, so a folded or shared call fails the run.
- Loops (#288) has a feed coming: block.rs, hoist.rs, loops.rs,
  matching.rs and a new lus_core `weaken.rs`.
