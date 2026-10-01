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

From the writer of `vec.lus`:

- **2.10: a field whose type mentions another field** has no stated cell
  type; and "no write changes the type of a cell" refuses `mut vector.buf =
  to`. D20 now says it: a some-type.
- **2.10, 4.6: the mend.** It gives back the content of the shell where the
  fields hold what they were cut with, at any part (D20). `tracked` fields
  come out at the cut.
- **4.6: how the content of a piece is spelled** after cuts (D21); a
  request that fixes a content is compared by conversion, then by 3.2
  where the statement stands, and a failure is LUS3002 with the two
  contents.
- **4.6: a candidate proved at the address answers** (D28). **4.6, 3.1:
  `size` of an array** (D26). `apart` cannot be stated for `T: 1 Type`
  without it.
- **2.3: a lambda for a tracked function type** (D7). **2.13: `(name)` as a
  value** (D10). **2.10 "Forgetting"**: an array of a `*` type is forgotten
  as any `*` content is.
- **2.3, 4.7 write `append(items, ..)` in `Vec`** where the content is
  `contents(items)`; **4.9 writes `trade.apply()` and `-> Get`**: it is
  `trade.use`, and a tracked function gives a tuple, `-> (get: Get)`, since
  no expression names a token with no name; **2.10** still gives the move
  of the whole record as the way to rebuild a `Vec`; **4.9 `lend`** takes
  `id` and `A`, and states `same` with `at_cell`.

From the writer of the core:

- **Rule 6 of 1.3**: a function held at `0` is closed (D8). A tracked
  function calls no action that runs. A token given where a value has to
  exist is LUS4001.

From the writer of the syntax:

- **2.1**: the production `pattern ::= name step step*` is stale: a path is
  not a pattern. The table of messages says "write `{ e }`" and the parser
  "a list of one entry is not a value: write `{ x }`"; one of them. A row
  for `mut x.ref = e`. A negative literal has no white space between `-`
  and the digits; `x -1` is a difference. A list right after `->` is the
  result, and nothing continues it. A bare entry of a result that names no
  parameter is LUS2036. Only a bare name is a pattern of one entry.

## `docs/scratchpad/classes/lib/`, taken by the next agent that writes it

- **`trade.lus`**: `Trade(Give, Get, bound: Nat = 0)`, and `make` asks the
  depth of the kept part to be at most `bound` (D75).
- **`prelude.lus`**: `drop_at` and `drop_one` of `vec.lus` move here, with
  the lemmas of D21 for the content of a piece and of a mend. `vec.lus`
  `lend` then spells its ranges as D21 says.
- **`vec.lus`**: a body may give `(element)` (D10).
- **`hello.lus`** uses a `Vec` again, as the one of today does.

## `compiler/`, taken by the next agent of the core lane

- **`check/erased.rs`** still tries a function whose result is of a class
  not known as one that runs, and erases it when every error is of an
  erased kind. `lang.md` 1.2 says it runs. It goes when the library is
  switched.
- **The table of 2.4** is not followed for a field of a class not known in
  a `*` value: it is held at `*`, since `Dec(less(a, b))` of the old
  `ord.lus` needs it. The new library writes `-> 0 Type`.
- **The test for a tag in `class.rs`** is weaker than 3.3: it tells two
  constructors apart only by constructors or numbers at an index.
- **`strict.rs` knows no action.** **Quoting a value bound to a call that
  is no term** writes a new binding.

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
