# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the third pass is fixed. Found by it:

- **2.10 "Bytes", 3.3, 3.5, 4.6, 5, section 6, `rationale.md` 2.10**:
  `Byte` is a plain `* Type` of one byte, in the program, with
  `bytes.number`, `bytes.piece` and `bytes.value` (D51). The rules written
  for it as a type of class `0` with a size go: that it fits `T: 1 Type`
  only as the cells of an array, that a read of one is LUS2019, that its
  content is forgotten by a rule of its own. Reason: every system that has
  a raw byte makes it a value (Rust, C++, LLVM 23); the first design kept
  it out of the program for fear of what a `load i8` does to a piece of an
  address, and paid four exceptions for it. Bytes all `.Uninit`, the
  alignment and `freeze_bytes` are as D53 and D54 say.
- **2.10, 2.3**: what "mentions" is, and that the cut of a cell of a
  some-type goes through to the fields of its value (D20). **0, 2.10**: the
  frame mark has the built-in type `Frame(at)`. **2.10**: the mend at part
  1 takes any content whose fields are what the cells hold, not only a
  constructor that is written. Found by the writer of the forms.
- **Section 8, LUS2031**: its title says "class `1`" and it is raised for
  `tracked` too. The title changes in the elaborator's lane, with its
  constant.
- **2.15**: a constant of class `1` is "a constructor with no token
  inside", and `.Nil` of `Holds` is a token; say whether `const` over an
  empty `Stack` is ever allowed.
- **2.11, 4.7, section 6** describe eight integer types and `Int`; the
  library has `u64` only until its file is written.
- **`rationale.md`** has no entry for D63 and D76: no reason was given.

## `docs/scratchpad/classes/lib/`, taken by the next agent that writes it

- **`vec.lus`, `lend`** ends in `(element = cell)`; the parser now reads
  `(element)`.
- **`memory.lus`, the comment of `Shell`** says "holds what it was cut
  with"; it is "what the content of the shell has".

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
- **"Known to be used once"** (D7) is not what `class.rs` and the kernel's
  `class.rs` test: both ask the class to be known. An `extern` that gives
  `(x: T, token: Tok)` is a term in both today.
- **`check/usage.rs`, `result_position`**: a function that runs with a
  result of class `0` counts its body at `1`, so `{ pinned = freeze(token =
  t); pinned }` is LUS4001. **`branch`**: the types of hypotheses are read
  under too many binders. **`action.rs`, `eval.rs`**: with the switch off a
  call through a local function that is an action is a term. No core test
  covers the four fixes the elaborator's writer made in `usage.rs` and
  `closed.rs`.
- **`CheckInfo.action`** is read by nobody; the table of the signature is
  the one. **`0 function` redundant** is refused by the kernel under the
  switch and by the core always.
- **The elaborator**: `as` on a tuple pattern read by a path gives LUS9003;
  `fix::infer_fix` ignores the mark before `function`; a call that is no
  term for another reason than its callee, and is not the value its
  statement binds, is LUS9001 (`call.rs`, `in_code`); in a cycle of forward
  declarations an action known only by a later member is not known while
  the earlier bodies are elaborated; `0` on a type of class `0` is still
  accepted.
- **The forms of memory** (`check/tokens.rs`): the core does not type the
  arguments of the content of a mend, so its erased fields are checked by
  the kernel alone; only a direct `Splits(X)` in scope is read, not a
  family; `Shell` does not split, and the model has `shell_split`; `Stake`
  and `Device` are not known, so below part 1 only `Access` and `Alloc`
  come out; the old pass of lends still runs on a body that holds forms;
  an error path prints `cell._`. The `Frozen` of a string literal has no
  lemma in the model.
- **Goals decided in place** (`holes.rs`, `Ctx::ask`): a local with an
  unknown in its type makes every goal there wait; a budget fault inside
  the arithmetic leaves of a goal of 3.2 is read as "not equal";
  `cast_before` decides with the scope's `match` definitions in force. A
  `const T` binding whose value is closed and no value form is LUS9001;
  LUS2029 and LUS2030 are not built for it.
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
