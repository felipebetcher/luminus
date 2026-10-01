# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the reference was closed is fixed. Found since, by
the writer of `chain.lus` and of the examples, and by the agent that closed
it:

- **2.14, a captured token at an exit** is asked twice when the loop is the
  last expression of a function whose result names it. D35 now says the
  value of the loop takes it.
- **2.3, 4.6: a found binder filled by a constructor**, and a `tracked`
  value whose indices leave one constructor: D31 now says the search opens
  and builds it.
- **2.6: `as` in a plain binding** (D10).
- **Rule 5 of 1.3**: "from a test that runs and a lemma (`pop` in
  `chain.lus`)". No lemma is involved: the index leaves `.Cons`.
- **1.2, 2.4: `0` on a field of class `*` of a `tracked type`** (D5).
- **2.3: unification goes under `contents`** (D19).
- **4.7: `binary_search` is printed over a `Vec`**; the example is over an
  array behind an address. **2.3: `Node = type (id: Region = heap)`**; the
  `Node` of `chain.lus` has no parameter, and `Holds(id, head, items)`
  writes `id` by position.
- **4.8: the first thread** is `invariant.first`, a declared `ThreadId`
  (D69).
- **3.6, 4.9: `Trade` and its `bound`** are as D75 has them now. The model
  says the kept part need not count in the depth; the rule stays the
  stricter one until the model has a `Trade` whose function takes a mask.
- **`rationale.md`** has no entry for D63 and D76: `reasons.md` gives none.

## `docs/scratchpad/classes/lib/`, taken by the writer of `vec.lus`

- **`memory.lus`**: `take` and `take_at` become `move_out` and
  `move_out_at`, and `prelude.take` becomes `take` again; `freeze` gives a
  bare `Frozen(at, content)`; the three laws of addresses and `split_alloc`,
  `join_alloc` are added; `array_len` is a plain `function`; the externs
  over arrays take `T: 1 Type`. `externs.md` follows. And from the model:
  `Shell`; `Splits` in the prelude, asked by `split_part` and `thaw`;
  `sized` on `bounded`, `agree`, `below_frozen`; `spread` and `gather` at
  part 1; `apart_ranges`.

## `compiler/`, taken by the next agent of the kernel lane

- **A test that gives the kernel the certificates of the procedure**: a few
  hundred small random problems over rationals, each certificate accepted.
  `lus_decide` is one dev-dependency of `lus_kernel` away.

## `docs/lang.md`, waiting

- **2.10 "Bytes", 3.5, section 6.** 2.10 gives the bytes of a cell as
  "cells of `u8`", which cannot hold a piece of an address, and `Byte` with
  three constructors. It is written again from D51 to D53 once the owner
  settles what a cell of bytes is.
- **4.9, 4.10.** `Own`'s four moves, `Law`, `prophecy.new`, `AtomicUpdate`,
  the atomic instructions, `Pending`, `At`, `Seen` are rules and tables
  with no signature. The library files of those steps write them, and
  `lang.md` follows.
- **4.8, D67.** How `open` says that a `.Local(thread)` invariant takes the
  `Mask` of that thread is a rule with no type yet.
