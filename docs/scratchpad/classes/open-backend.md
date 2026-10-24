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

## Now

Resumed on 2026-10-24 by #396. Loops is #397; model is #398.

**Environment.** The build tests need LLVM 21: `LUS_CLANG=/usr/bin/clang-21`
(apt.llvm.org, `llvm-toolchain-noble-21`); the system clang is 18. The
disk allowance is about 39 GB, and full debug info makes the test binaries
24 GB: `~/.cargo/config.toml` sets `debug = "line-tables-only"` and no
incremental build for dev and test.

**On the branch, T3 green (7826 tests) at the candidate.** The trunk
7c8bb004, and on top:

- The merges of `fix-examples` and `fix-lowering` from the pause
  (left.md:24, :54, :80, and :55 found stale). T3 green on e4f02eca.
- left.md:26, `fix-rivals` 908947ad merged as it was: T2 green on lus_elab
  and lus_cli; the three new snapshots and `register_cut.rir` read (the
  new call `peek` and the numbers after it).
- The miscount of a `match` whose branches all end in an empty `match`:
  `fix-meets` 8167377f with its tests (ba1b33f1) and 06e44669. Such a
  `match` never returns, as an empty `match` does: no token leaves it,
  and none is in hand after it, as after a bare `match abort(..) { }`
  (lang.md 2.6). Two tests had asserted the old reading, that the tokens
  leave as found; they are rewritten, with a refusal test beside them.
  Found with it and fixed in 06e44669: a token of the scope around that
  one branch used and another left was asked by type at the end of the
  branch that left it, so a second token of its type in scope made it
  LUS4020 with nowhere to answer. It is asked at its own path first
  (lang.md 2.6, rationale 2.6).
- Loops's feed 996e296d (left.md:39 and three cases of :18).
- left.md:70 and model's FOUND (#398): `fix-seq-arm` 0506b95e. A read of a
  sequential cell has `dmb ishld` in front on arm64 (a plain load before
  `ldar` may pass it, the litmus model ran in herd7); a write keeps
  `dmb ish` after it; an instruction at `.Sequential` over a `Cell` has no
  barrier, which model proved sound at aff6050a on
  `classes-atkt1t-cf59qc` (`cell_orders_not_sequential`). The runtime IR
  marks the instructions over a sequential cell `seqcell`. lang.md 5 and
  rationale 5.

**Given to others.** left.md:27 (`.ref` of a key two levels deep) is
data's (#390), with its :28; data keeps clear of `memory.rs` `ends`.

**Running.** The tagless values (the first LUS9001 of the lowering below):
a value of a type of several constructors that needs no tag is held whole,
as a type that holds a held array is; branch `fix-tagless`, not pushed yet.

**Found, not fixed.** `match clash(left = other, right = mine) { };` as a
statement, with code after it, is LUS2002 "cannot infer ?2": an empty
`match` in a statement has no type to take.

**Next, not started.**

- On `fix-lowering`, found with the four sites:
  - the second LUS9001 site of the lowering: a type of several
    constructors that holds a held array its constructor does not lay
    out in one piece (compiler.md lists it);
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
- Loops's feed 495195d5 (supersedes 996e296d): left.md:17, :18, :54, D73
  (:34, :56, :64). Next candidate.
