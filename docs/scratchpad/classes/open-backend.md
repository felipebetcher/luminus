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

## Open

Items of `left.md` (b2ff3e52), given on the trunk 70622834.

- left.md:24, the four LUS9001 sites of the lowering: closed, branch
  `fix-lowering`.
  - A declared value with a size whose type is not a `Ref`: unreachable,
    LUS2031 of the elaborator comes first; the line is gone (19b9156e).
  - An array value whose length is not closed: LUS6002, "`n` runs;
    allocate it", as lang.md 2.10 and 5 say (00affa57). No hidden
    allocation.
  - An array of empty cells outside a cell: unreachable, LUS2024 or
    LUS2019 come first, now with a fixture (63a47ef1).
  - A struct C takes or gives back that holds a held value: built, by its
    bytes, `byval` and `sret`; lang.md 5 and rationale 5 (607508b5).
- Found with them, being done on `fix-lowering`: two more LUS9001 sites of
  the lowering (a type of several constructors that needs no tag; one that
  holds a held array its constructor does not lay out in one piece); a
  `pub` function C calls with such a struct is silently not exported; a
  record held whole made of `[e; n]` fields is one store per leaf, against
  rationale 5 (`held_record.rir` has 6,000); a field of a struct C gave
  back cannot be read in place.
- left.md:26, open parts at a field and at the whole in one call are
  LUS4018 for `Access` and `Device`, and a local `Access` split by such a
  call is LUS4019 at its `}`. Being fixed, branch `fix-rivals`.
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
- A `match` whose branches all end in an empty `match` miscounts their
  uses (LUS4001 on a token the branch uses; lang.md 2.6 and 2.14): found
  writing Dekker. Being fixed, branch `fix-meets`.
- L471b, a call through a function value not held at `0` is an action
  (rule 6 of 1.3, a clause data writes): the backend has to lower it as an
  action. Waiting for the clause.
