# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the second pass is fixed. Found by it:

- **Section 8, LUS9006.** Its title, "a goal or a request split more than
  eight times", does not cover eight builds nested. The title becomes "a
  goal or a request taken apart or built more than eight times", in the
  commit that builds the search, with its constant.
- **Section 8, LUS4007.** Its row says to take `vector` apart, against
  2.10. It is retired with the nine others when the code that raises them
  goes.
- **2.10, 4.6** print `address`, `with_address`, `expose`, `from_exposed`,
  `placed`, `as_bytes`, `as_value` and `memory.static`, which no file of
  the library has yet; they are checked against it when it does.
- **2.10 "Bytes", 3.5, 4.6, section 6.** 2.10 gives the bytes of a cell as
  "cells of `u8`", which cannot hold a piece of an address, and `Byte` with
  three constructors. They are written again from D51 to D54: raw memory is
  cells of `Byte`, a `Byte` has two constructors, and `bytes_of` and
  `value_at` go between the two addresses. The reason, for `rationale.md`:
  the content of a `u8` cell is a number or `.Uninit`, so a copy of a
  record that holds an address could not say what its bytes are. Rejected:
  a second token, `Bytes(at, bytes, part)`, for which the cut by range, the
  parts, the facts and the search would be stated a second time.
- **`rationale.md`** has no entry for D63, D76, for what follows `->`, and
  for forgetting an array: no reason was given.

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

- **4.9, 4.10.** `Own`'s four moves, `Law`, `prophecy.new`, `AtomicUpdate`,
  the atomic instructions, `Pending`, `At`, `Seen` are rules and tables
  with no signature. The library files of those steps write them, and
  `lang.md` follows.
- **4.8, D67.** How `open` says that a `.Local(thread)` invariant takes the
  `Mask` of that thread is a rule with no type yet.
