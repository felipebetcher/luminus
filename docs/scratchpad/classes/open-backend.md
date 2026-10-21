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

## Open

- L456k, `Not(Eq)` of two addresses: reproduces. Two whole accesses do
  not give `Not(Eq(a, b))` at a hole whose goal names both addresses
  (LUS3002), against 4.6. Being fixed.
- L663a, a write over bytes held as pieces picks `set` and can fail
  `Valid`. Being checked and fixed.
- L1077a, a `Device` cut by range: being built.
- L1077c, LUS4022 of a `Device` says "the access to": being fixed.
