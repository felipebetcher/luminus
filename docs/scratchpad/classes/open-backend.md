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

- left.md:24, the four LUS9001 sites of the lowering: a declared value
  with a size whose type is not a `Ref`; an array value whose length is not
  closed; an array of empty cells outside a cell; a C struct holding a
  value kept in memory. Being built, branch `fix-lowering`.
- left.md:26, open parts at a field and at the whole in one call are
  LUS4018 for `Access` and `Device`, and a local `Access` split by such a
  call is LUS4019 at its `}`. Being fixed, branch `fix-rivals`.
- left.md:54, Dekker under a `.Sequential` invariant: being written,
  branch `fix-examples`.
- left.md:55, `mutex_counter`, `arc_shared` and `halves` abort where
  `spawn` gives the state back: being fixed, branch `fix-examples`.
- left.md:80, tests of "`drop` with no fence" and "a `Stake` moved by a
  `.Relaxed` write": being settled, branch `fix-examples`.
- L471b, a call through a function value not held at `0` is an action
  (rule 6 of 1.3, a clause data writes): the backend has to lower it as an
  action. Waiting for the clause.
