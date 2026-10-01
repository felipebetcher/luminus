# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the agent that closes step 0

- **1.1, rule 6 of 1.3, 2.7: "a binding held at `0`".** Read to the letter
  they refuse `pinned = memory.freeze(at = table);`, since a fact is held
  at `0`. D8 means a binding written `0`: the call stands in code, and what
  it gives may be a fact. Found by the writer of 4 to 8.
- **2.7: what a statement keeps.** It keeps a fact only when it is a goal
  form of 3.1. D11 now keeps the facts the search reads too.
- **2.2, "The top level".** One sentence allows a definition of a value of
  class `1` or `*` as a value form or with `const`; the next says a
  definition of class `1` or `tracked` at the top level is LUS2031. 2.15
  allows a constant of class `1` with no token inside. Found by the writer
  of 2.10 to 3.
- **2.3, the `Vec` examples.** `Vec(items, mine)` and `Vec(items, id = r, A
  = mine)` take `Vec` to have `id: Region` with no default, while the
  some-type `Vec(T = u64)` needs every parameter left out to be erased or
  to have a default. And `get` takes `Ref(Vec(T = T))`, a `Vec` of `malloc`
  only, while 4.7 has such a function take `A: 0 Allocator(id)`. Found by
  the writers of 2.10 to 3 and of 4 to 8.
- **2.10, the cut of a record below part 1.** It names `Access`, `Alloc`
  and `Stake`; D20 has `Device` too.
- **2.10, `read`.** It has a named `part` binder though a read takes any
  part. 4.6 covers it with the rule of an open part; one sentence in 2.10
  should point there.
- **3.1, the certificate.** It does not state the rules of the rational
  sort: what a step may read, that a zero multiplier carries no strictness,
  that a fact over parts is cleared of its denominators, how `Not(Eq)` over
  parts is certified, that being above zero is a strict fact of the problem
  for each part and each product. "A tree of four steps" is out of date.
  The text to put there is the one the writer of the rational arithmetic
  gave, in `arith-3.1.md` of this folder. Found by
  the writer of the rational arithmetic.
- **3.6, `Trade`.** It says the depth reaches "its kept part"; 4.9 reads it
  through the `bound` of the `Trade`.
- **4.2, 4.8: the `RootMask` of `main`.** D60 and D69 now say it: in scope
  in `main` with no name, and `main` may leave it.
- **4.2: a `Device` is cut** by field, by range and by part (D59).
- **4.8, the signatures.** `create`, `open`, `close`, `cancel`,
  `make_permanent` are a table in prose. The model has proved them for
  `.Atomic` (`model/README.md`, "Invariants by level"): write each whole,
  from D64, D65 and D71, with `create` and `cancel` taking a `Mask`,
  `Opened(name, kind, thread, bound)`, and the content at the lowest level
  of 1.4. `rationale.md` 4.8 says PulseCore cannot hold an invariant of its
  own level; here the fact of any invariant may be held, and what is
  refused is a content that reaches a mask of its level or above.
- **4.9, `Trade`.** It is a `tracked type` with a `bound`; D75 now has it a
  declared type with `trade.make` and `trade.use`. 3.6 follows.
- **4.6, the table of the checker's moves.** `single` and `whole` are now
  `as_cell` and `as_array`, and each move and each fact has its signature
  in the README. The table names them and points to `memory.lus`.

- **1.2, rule 6 of 1.3: a class not known.** To the letter `sym`, with a
  binder `a: T`, runs, and `absurd` and `cast`, which give a bare `T`, are
  actions. D7 and D8 now say "a class known to be `1` or `tracked`". Found
  by the writer of the library.
- **1.2: a redundant `0 function`** is LUS2018 (D7). 2.10 writes `array_len`
  with one.
- **2.3: what makes a binder implicit.** An occurrence under a declared
  function that is no former, `nat(x)` or `at_cell(at, i)`, is in neither
  list. It does not count: nothing is found through it.
- **2.10: `at_offset` is called with three positional arguments.** `count`
  occurs in its result type, so it is implicit: `at_offset(at, from, count =
  k)`.
- **2.10: `take` is now `move_out`**, with `move_out_at`. All four `_at`
  functions get their signature printed, `write_at` with `empty`.
- **2.10, 3.2: the laws of addresses** are declared nowhere. The README has
  the three; 4.6 says the search states them where it cuts.
- **2.10: `size`** is given to `bytes.lus`; it is of `memory.lus`, and 3.1
  reads it as a closed number for a closed type and as an atom otherwise.
- **2.10: the externs over arrays take `T: Type`** while `Array` asks `T: 1
  Type`. They take `T: 1 Type`.
- **2.14: a loop with no exit** fits any type; say it fits any tokens too,
  as 2.6 says of a `match` with no branch. `abort` takes the `Host` and
  gives `Empty`.
- **4.6: `freeze`** gives a bare `Frozen(at, content)`. `split_alloc` and
  `join_alloc` are the moves of an `Alloc` by part.
- **Section 6**: `pow2_64` is gone for `pow2(64)`; `append_take_drop` is a
  lemma of the prelude.

- **0, 2.10, 4.6: what the model of memory refuted.** The cut of a record
  gives its `Shell`, and the mend takes it (D20); `spread` and `gather` take
  the whole access (D21); an access is split by part only under `Splits(T)`
  (D25); the first four facts are of a cell that is not empty (D26);
  `apart` of two ranges; a `Frozen` is not moved by a `.Relaxed` write
  (D78). `Splits` joins `Valid` and `depth` in section 0 and gets its rule
  in section 3.
- **3.1, after the kernel was written from the text**: a fact with no
  unknown is of the integer sort when it is not strict and of the rational
  sort when it is; a sort or a strict mark given to what the problem does
  not have refuses the problem; a split on an unknown the problem does not
  have refuses the certificate; an end reads any fact in scope, and the end
  at `0 < 0` a fact of the rational sort; the two facts of an end at a
  difference need not share a sort; the root is depth 0; the guard a *Use*
  reads is of the integer sort.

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
