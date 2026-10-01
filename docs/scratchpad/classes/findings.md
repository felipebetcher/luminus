# Findings

What an agent found wrong and did not fix, under the file it is in. The
next agent that works on the file takes its entries. An entry says what is
wrong, where, and who found it. It goes when it is fixed.

## `docs/lang.md`, taken by the next agent that writes it

Everything found before the second pass is fixed. Found by it:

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
- **Rule 2 of 1.3, 1.2: "known"** is "known to be used once" (D7): a tuple
  with a token and a field of a class not known is one. **2.4**: a `0
  type` inside a value held `tracked` is read by its fields at any depth.
  **2.5**: a lambda for a tracked function type counts its tokens wherever
  it stands, and what is outside it is erased there. **1.2**: every binding
  inside a tracked function is held as its binders are; it calls nothing
  that runs. A value held `1` given to a binder held `tracked` is one use.
- **2.13** says the one mark before a tuple type is `0`; `tracked` stands
  there too. **2.3**: `_` in a result that is no tuple (D14). **2.6
  against 2.13**: `(token)` binds a `tracked` field by its name. **Section
  8**: the title of LUS2031 says "class `1`" and it is raised for `tracked`
  too; the grouping error for `(name)` is the elaborator's, under LUS0001.
- **`rationale.md`** has no entry for D63, D76, for what follows `->`, and
  for forgetting an array: no reason was given.

Found by the writer of the search:

- **4.6, an unknown and an open argument.** "A request that mentions an
  unknown waits for the end of its statement" and "the arguments that the
  request leaves open are found by unification with the candidate" name
  the same thing twice: nothing tells the two apart. The search reads an
  unknown of a binder that the same call leaves out as open, and any other
  unknown as one the statement fixes.
- **4.6 against section 8, a build outside its module.** "Building" says a
  request is built where the constructor is visible, and is LUS4018 where
  its type does not allow a build. The row of LUS4022 says a build outside
  the module is LUS4022. The search follows the row.
- **4.6, the fields of a record.** "The `tracked` fields of a local that
  holds a record" states no condition, and "opening" asks a visible
  constructor of a `tracked` value. A path reaches a field only where the
  constructor is visible (2.10), so the search asks it of both; a tuple is
  always open.
- **2.7, 4.6, a call bound in front.** The end of its statement is not
  said. The search takes the binding in front as a statement of its own:
  its requests are asked for the last time right after it.
- **4.6, a fact that the search reads.** Two facts of one type in scope
  both answer. The search takes the first: a fact is copied and both say
  the same. `lang.md` does not say so.
- **4.6, which token is opened.** A token is opened when a field of its
  one constructor has the type former that is asked, read off the
  declaration; the arguments are compared after it is open.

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
- **`strict.rs` knows no action.** **Quoting a value bound to a call that
  is no term** writes a new binding.
- **A field that a pattern binds** is told to evaluation as a variable of
  the program by its declared class alone (`ctx.rs`, `holding`): a `*`
  field of a value held `tracked` is held at `0`. The search has the class
  right (`set_held`); `in_program` does not.
- **A request that waits for the end of its statement** is answered at a
  depth that may differ from where its node stands. Its node then keeps
  the unknown, and the token is written from its value: one bound to a
  constructor by name, `b = .Box(..);`, is written as that constructor
  and not as `b`.
- **A token that the search opens for a request that waits** comes into
  scope after the request was made, so the request does not see its
  fields and is LUS4018.
- **A branch that never returns** adds its uses to the tokens used after
  the `match` (`leave_branches`), so a token only it used is no candidate
  after it. `as` on a pattern keeps a `tracked` field that is left out in
  the value; the field is still a candidate.
- **The binding of a call bound in front** is named by the core term of
  the call, and by the text of the source when the call asks a token:
  two forms for one thing. The core term of a call that found a token
  names the call before it, so a name grew with the body.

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
