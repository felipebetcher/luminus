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
- **2.10, which mend applies** (D20): the fields are compared with the
  content of the shell, a `tracked` field as a request by conversion and
  then 3.2; the content asked says which mend is tried. **3.7**: an
  `Access` to a cell of `U` splits when `U` does (D25). **2.15**: a call
  that is no term is no closed computation, so `chain.empty()` is written
  bare (D8). **4.6, forgetting** is cell by cell (D18).
- **4.9**: `bound` of `trade.make` has the default 0, and `Lt(depth(Kept),
  .Succ(bound))` is how "at most `bound`" is written. **3.6, section 6**:
  `depth` is declared in the prelude. **2.10**: the laws of addresses have
  no condition. **2.3, 4.6** print `nodes = .Cons(p, item, next)`; the
  constructor of `Holds` is written bare, its fields found.
- **5, LUS6008**: it is for an instance of class `0`; a mention of a token
  is nothing.
- **`rationale.md`** has no entry for D63, D76, for what follows `->`, and
  for forgetting an array: no reason was given.

## `docs/scratchpad/classes/lib/`, taken by the next agent that writes it

- **`vec.lus`, `lend`** ends in `(element = cell)`; it gives `(element)`
  once the parser reads a bare name in parentheses as a value.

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
- **The result of a call of a tracked function** is held at the class of
  its type, with no look at the callee (`check/usage.rs`, `binding`). 1.2
  holds its fields as in a value held `tracked`: `(n: u64, heap: Heap) =
  tracked_fn(..)` has `n` erased. The backend erases it by the callee, so a
  use of `n` in the program would be its error and not the checker's.
  Found by the writer of the backend.
- **A branch on a scrutinee out of the program** gives each field its
  declared class (`enter_branch_at`); the table of 2.4 holds them lower.
  The backend applies the table itself.
- **A tracked definition is known only from `CheckInfo`**; with none, the
  backend would lower it as code. **`Cx::in_program`** is set by no caller
  of the backend.
- **`strict.rs` knows no action.** **Quoting a value bound to a call that
  is no term** writes a new binding.

## `compiler/`, taken by the next agent of the backend lane

- **LUS6008 and a `tracked` instance.** Section 5 refuses a body that reads
  a binder erased at an instance of class `0` or `tracked`. A mention of a
  token is nothing, so it fires for class `0` only.
- **A `match` on an erased value of a sized type with one constructor** is
  still `ERASED_MATCH`; rule 5 of 1.3 allows it.
- **No source test of the backend runs**: most wait for lends, so the arm
  of the differential test for a call that is no term is not exercised.
- **The niche of `Option((at: Ref(T), access, alloc))`**, one word, has no
  test over `tracked` fields.

## `docs/lang.md`, waiting

- **4.9, 4.10.** `Own`'s four moves, `Law`, `prophecy.new`, `AtomicUpdate`,
  the atomic instructions, `Pending`, `At`, `Seen` are rules and tables
  with no signature. The library files of those steps write them, and
  `lang.md` follows.
- **4.8, D67.** How `open` says that a `.Local(thread)` invariant takes the
  `Mask` of that thread is a rule with no type yet.
