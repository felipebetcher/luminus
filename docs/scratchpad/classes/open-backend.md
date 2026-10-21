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

## Open

- L456k, `Not(Eq)` of two addresses: reproduces. Two whole accesses do
  not give `Not(Eq(a, b))` at a hole whose goal names both addresses
  (LUS3002), against 4.6. Being fixed.
- L663a, a write over bytes held as pieces picks `set` and can fail
  `Valid`. Being checked and fixed.
- L1077a, a `Device` cut by range: being built.
- L1077c, LUS4022 of a `Device` says "the access to": being fixed.
