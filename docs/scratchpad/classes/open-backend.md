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

**On the trunk since 8a16afba** (the first candidate, T4 green): the
merges of `fix-examples` and `fix-lowering` (left.md:24's four sites, :54,
:80; :55 found stale), `fix-rivals` (:26), the empty-`match` miscount with
the ask of a token at its own path (lang.md 2.6), loops 996e296d (:39 and
three cases of :18), and the arm64 barriers of a sequential cell (:70,
`fix-seq-arm`, on model's proof aff6050a; lang.md 5).

**On the branch, T3 green (7927 tests) at the second candidate**, on the
trunk cbda8dc4:

- 686bde00, layout's FOUND: a key given a top-level constant whose type
  holds an array was LUS9003. A constant's name unfolds to the list of its
  full cells (`named.rs`, lang.md 2.10), so the copy of the function read
  cells where elements were. A key given a constant now takes the value of
  its body, and a closed value is written back for the lowering with every
  array in it a literal, a list of full cells read as its elements. Build
  case `key_constant`.
- 38852398, model's FOUND: `lus build` was LUS9002 where the checker passed.
  The key table compared two record types whose erased facts compute with
  a large number, and conversion went past its depth. Two types conversion
  cannot compare in its limits are two keys. Build case `deep_fact_key`;
  model ran 200 seeds of its generator clean on it.
- `fix-tagless` (99a497d9, a03a48d9, written by an agent, read before the
  merge): a value of a type of several constructors that needs no tag is
  held whole, as its bytes (lang.md 5, rationale 5), the LUS9001 of the
  lowering gone; and a constructor in memory is laid out as a struct of its
  fields, as lang.md 5 says, so `Wide(pair: (a: u64, b: u8), flag: u8)`
  puts `flag` at 16 (it was LUS9003 the moment such a value was in a
  cell). Build cases `held_tagless`, `held_tagless_to_c`, `padded_variant`.
- Loops 495195d5, a734bd92 and 317975e7: left.md:17, :18, :54 (its Dekker
  is `dekker_flags`, beside the trunk's `dekker`), D73, the loop LUS9001
  sites, LUS4030; the trunk merged in by loops, who resolved its own
  conflicts.

**On the trunk since 978bff1e** (the second candidate, T4 green): all of
the list above.

**On the branch, T3 green (7977 tests) at the third candidate**, on the
trunk b559b1ff:

- Data's FOUND, both sides: 9c02f7f8 (core: `Array(T, 0)` has no size;
  lang.md 5: a field of no size keeps its alignment) and f9c2c6a9 (the
  lowering gives such a field an array of no element at its alignment, so
  `(a: u8, rest: Array(u64, 0))` is 8 bytes at alignment 8, as in C); build
  case `empty_array_field`. 2cd09e88 changes the unit test that said
  `Array(u64, 0)` alone has a layout.
- Loops 3de62c0b (left.md:55: `mutex.lus` with tickets, `mutex_counter`
  with no abort) and 1cff6fcc: the last site of left.md:24 (a held array a
  constructor does not lay out in one piece) is LUS9003, since a03a48d9 lays
  a constructor out as a struct of its fields, with the build case
  `held_array_in_a_constructor`; the revert of the fuel passed on whole,
  which took 8 GB on one fixture.

So no LUS9001 of the lowering is left. On the trunk since e27cfd82.

**At the fourth candidate**, on the trunk eeb7a0ea, T3 green (7986):

- 822c046b, loops's FOUND: one limit of nesting by value, `rir::MOST_NESTING`
  256 (LUS9002), held by the runtime IR, the verifier, the emitter and the
  lowering alike (an array 17 deep was LUS9003); a type of several
  constructors whose constructors hold more than 4096 scalars is held whole
  (lang.md 5). Build cases `deep_array`, `held_variant_of_scalars` (no
  `.rir` yet: 20,000 lines of stores, which `fix-fill` removes).
- Loops dc501054: `LowerError::NotBuilt` gone; compiler.md §3.6 to §3.9 and
  the backend rows of §6 and §7 as the code has them.

**Running.** `fix-fill` (an agent's, f1f7039e and on): a `[e; n]` field of
a value held whole filled where it lies by a loop or `memset`
(`held_record.rir` 24,038 lines to 58); a `match` on a value held whole
loading only the fields its arm names; a local array copied into a field
held whole by `memcpy`.

**Given to others.** The checker's LUS9002 on `w ^ p[0].y` over an array
of 700 records (45 s) is elab's (#393), fixed on B's train (6b105d9c).

**At the fifth candidate**, on walk's 74c77433: `fix-fill` (f1f7039e,
42228654): a `[e; n]` field of a value held whole is filled where it lies
(`held_record.rir` 24,038 lines to 58, `held_struct_to_c.rir` 24,296 to
324); a `match` on a value held whole reads only the fields its branch
names (lang.md 5, rationale 5). Build case `held_repeat_field`.

**Decided (#389), closed.** A run of loads followed by stores of one value
is not fused by the backend: it emits the loads and stores the term holds,
and recognising the idiom is LLVM's (MemCpyOpt). A whole value the term
copies as one is one `memcpy`. A local array given as a field held whole
(`xs: Array(u32, 2100) = [6; 2100]; (.., a = xs)`) is not one copy in the
term: the elaborator binds `read(Array(u32, 2100), xs.ref, ..)` first, a
value of 2100 leaves in registers (lang.md 5), and the tuple stores it, so
it stays 2100 loads and 2100 stores, as the term holds.

**Given to others.** left.md:27 (`.ref` of a key two levels deep) is
data's (#390), with its :28. The LUS7001 after a loop that exits by `else`
(r2) is the kernel's, fixed in 30e4c7f7 on `classes-k16wfw`; it reaches
this branch through the trunk.

**Found, by design.** `.ref` of a local of an indexed type is a `Ref` of
the some-type, `Ref(Piece)` for `cell: Piece(.Left)`: the cell of a local
has its erased value parameters left out (lang.md 2.10).

**Found, not fixed.** `match clash(left = other, right = mine) { };` as a
statement, with code after it, is LUS2002 "cannot infer ?2": an empty
`match` in a statement has no type to take.

**Done since.** A `pub` function C calls with a struct that holds a held
value is a symbol (bd76ca41, `fix-export`): an export marks a parameter
`at` (the function reads it in the block C handed over) and the result
`into` (written in the block C passes); the lowering makes an entry
`NAME_dexport`. Build case `held_struct_from_c`, lang.md 5 and rationale 5.
`[e; n]` fields of a value held whole are filled by their loop (fix-fill,
on the trunk). A held array copied into one field of a record cell, from a
block that does not change, is that block (9f5e9f41, `lower/elide.rs`
`unwritten_part`): `counted_last` reads the parameter, no slot copy; lang.md
5 and rationale 5.

On the trunk at 9d1ae3db: LUS6011 (0cb8f936), an `extern` that takes or
gives a code address, which was LUS9003 at the verifier; a `pub` function
with no C prototype stays no symbol (lang.md 5, rationale 5 beside the
generic one).

**Next, not started.**

- A field of a struct C gave back is read in place since layout's
  c61bf74a (lang.md 2.10, a call that is a term is a value in hand). The
  helpers of `held_struct_to_c` stay until two more are fixed, both given
  with repros: LUS9002 on a read of a cell after it went to an extern by
  value (layout #394), and LUS4023 naming a cell of the scope around at
  the end of a branch that reads a held array field (elab #393).
- A key that is a constant, read two arrays deep (layout's FOUND,
  `p.rows[0][1].ref` with `p: const Grid`): LUS9003. The key was the
  body's raw value, whose inner array is a plain list where the core
  reads a list of `Content`. On `fix-keys` (b412a1ed, wip): the key is the
  name's unfolding, and the arrays of a `.ref` data of a key are literals at
  any depth. Then `enter_branch_at` re-derives a branch's hypotheses under
  the known key, closes an equation the checker left open (the `Refl` on
  `at.deref.same`), and answers Malformed. Asked data (#390) for an entry
  that keeps the written hypotheses.
- L471b: done. Build case `via_key`: two calls of `via` through a key
  whose `take` gives a value used once both run (C's `flip` gives `.up`
  and `.down` in turn).

