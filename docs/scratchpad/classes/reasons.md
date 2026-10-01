# Reasons

Why each entry of `README.md` was decided, and what was rejected. This is
the source of the entries of `rationale.md`, with the list of rejected ideas
at the end of `proposal.md`. An entry of `rationale.md` gives a reason that
is here, in the proposal, or that follows from the rule itself. It never
makes up an idea that was rejected, a number, or a source.

A number below is as it was read. Where it says "secondhand" or "from an
abstract", `rationale.md` says so too, or leaves the number out.

## The move as a whole

- **An address apart from the right to use it.** A copyable address is the
  pointer of C. It writes a doubly linked list, a pointer to a parent and a
  pointer with a tag in its low bits. A linear `Ptr` writes none of them.
- **The checkers get smaller.** A linear token is the counting the theory
  already does, and the search only proposes, as the search of 3.1 does.
  The rule of "alive" and of what a lend cites goes: about 2,700 lines in
  each checker.
- **Rejected**, from the proposal: the lends `ref` and `mut` with the types
  `Ref e` and `Mut e -> U`; `Owned`, `from`/`in` and `keep`; the arrow on a
  parameter; `Ref(T, q)`, an address and a permission in one value, with the
  rule that `ref` takes a part; `address(...)` as the way to copy only the
  address; `Or(a, b)` and `Ref(T, at = e)`; implicit binders with no mark.

## Classes (D1 to D9)

- **D1, four classes.** A class answers two questions: is the value in the
  program, and is it used once. Each of the four answers needs a spelling.
  The three multiplicities of QTT have one axis and cannot say "counted, and
  not in the program".
  - Rejected: a second mark, `ghost`, written beside `1` and `*` (`1 ghost`,
    `* ghost`). `* ghost` and `0` are one class with two spellings. And
    `ghost` is no function on a type: `Entry` holds `at: Ref(Node)`, which
    is in the program, and inside a `List(Entry)` of a header it is not. The
    position decides.
  - Rejected: no fourth class, with "has bytes" read off the backend's
    table. `Thread` and `Access` would both be `1 Type`, and their
    difference would be outside the source. A list of tokens would need a
    twin type of the library. The generic content of an invariant or of a
    `Trade` would need a `NoSize` proof. `freeze` and `nth` would both be
    `0 function`, though one counts its token and the other counts nothing.
  - Rejected: only digits, the fourth class as `0 1`. It reads as a number.
  - One word and not two combined: every system that has this class gives
    it one word. Verus has `tracked`, ATS `view`, Linear Dafny `glinear`.
- **The word `tracked`.** It is the word of Verus for exactly this class:
  erased as a specification is, counted as a value of the program is. It is
  an adjective, so it fits the four positions. It was free in the library
  and in `lang.md`.
  - Rejected: `ghost`. In Dafny, Why3, SPARK and Verus, `ghost` is erased
    and copyable, which is `0` here. A writer, a person or a model, reads
    `ghost` as copyable. A study with keywords swapped reports a loss of 19
    to 32 points of accuracy for a model when a word goes against what it
    knows (read from an abstract).
  - Rejected: `token` (also a token of the lexer, and a common noun of this
    reference); `proof` (a field name of the library, and a proof is
    copyable in Coq and Lean); `view` (only ATS uses it so); `resource` (in
    Move and Rust a resource has bytes); `phantom` (`PhantomData` of Rust is
    copyable); `linear` (what everybody calls `1`).
- **D2, an opaque C type is a `0 Type` behind `Ref`.** The program never
  touches its bytes. The right to close it is a token apart.
- **D2, `Option` of a token has a tag when it is in the program.** The
  program has to test which case it got: `alloc` may fail. Held `tracked`
  there is no test that runs, so no tag. Rejected: no tag ever, as
  `Option(Lt(a, b))` has none.
- **D4, `P: tracked Type`** says what a `NoSize(P)` hypothesis said, with no
  proof to pass.
- **D5, a mark that changes nothing is an error.** One spelling for each
  thing.
- **D7, a token in a function that counts nothing is written `0`.** The bug
  of Verus (below, D8 and D26) was a permission taken where nothing is
  counted.
- **D8, an action is not a term.** In a type or in a `0` binding nothing is
  counted. So a lemma that takes two accesses could be called there with one
  token twice: `apart(a = t, b = t)` proves that an address differs from
  itself. And if a call of `alloc` were a term, two calls with equal
  arguments would be one term, with two whole accesses of one address.
  - ATS, and the theory of Krishnaswami, Pradic and Benton, avoid both by
    construction: a type mentions specification terms only.
  - Rejected: every call through a code address is opaque. The rule is
    exact instead, so `twice(succ, 1)` still reduces in a type.
  - An `extern` that runs and takes no token is a function of its
    arguments. So what is not one takes a token: `expose`, `device.read`.
- **D9.** Follows from D1.

## Calls (D10 to D14)

- **D10, a `tracked` binder is found.** The address is already written at
  the call. Naming the token again says nothing the address did not.
- **D10, `(got) = f(..)`.** A call most often gives one value in the
  program beside tokens and facts that are found. So the pattern of one
  field is the common one, and `(got = found)` makes the writer invent a
  second name. Nothing groups in a pattern, so `(name)` there is not
  ambiguous. Rejected: keeping it an error in a pattern because `(e)` is
  one in a value.
- **D13, a result names what comes back.** "Parameters are taken, results
  are given back" is one rule for every value.
  - Rejected: a token comes back unless said otherwise, as in Mezzo. It
    makes two regimes, a value is taken and a token comes back. A signature
    is then read only by knowing which types are tokens, and consuming
    needs a new mark. The gain of Mezzo was measured on people. A token not
    given back is a clean error that names it.
  - The old entry of 4.4 rejected a tuple written at the call. With a token
    found, the call writes nothing.
- **D14, `_` is a binder with no name.** A binder used more than once is
  declared, and a name in a type always refers to something declared.
  Rejected: implicit binders with no mark.

## Memory (D15 to D22)

- **D15, `Ref`.** Above, "the move as a whole". A `Ref` is an allocation
  and an offset, and the allocation never shows in the source.
- **D16, no `+` on a `Ref`.** An address is made by `.ref`, a field, an
  index and `slice` only, so each stays in its allocation. One past the end
  is allowed, as in C.
- **D17, a `Ref` may outlive its cell.** Nobody holds the access, so
  nothing reads or writes through it. The clang in use takes the address of
  a dead slot through `musttail` and `ret`, at `-O0` and `-O2` on arm64.
- **D20, a field is written while the others stand.** A record is checked
  where the whole is asked.
- **D23, D24, `Part` is the positive rationals.** Rejected: a tree of
  halves. It cannot say a third, and it cannot scale a token held inside a
  shared value, which is a product. The cost is a second sort in the
  trusted arithmetic of 3.1, and it is taken.
- **D26, the five facts are stated by the checker, by a call.** The call is
  of an `extern` that takes the tokens and gives them back with the fact.
  The kernel counts it as any call, so a token already used gives no fact.
  - Never from a `0` binder: in Verus (pull request 1516) `is_disjoint`
    took a permission as `ghost`, which is copyable, and proved `false`.
  - Rejected: the facts as lemmas the writer calls.

## The search (D27 to D33)

- **D27, D28, by address.** CN started with tokens found by the syntax of
  the path, found it brittle, and moved to a lookup by address with no
  backtracking. VeriFast needs a predicate to be precise before it merges
  fractions: so the address is the input, and content and part are outputs.
- **D28, the search proves "the same address".** Rejected: comparing by
  conversion only, with a fact used by taking it apart by hand. It is why
  the checker decides a goal where the statement stands.
- **D29, the requests one candidate answers go first.** Steel does this:
  unique candidates first, the ambiguous ones delayed.
- **D30, D31, cutting, mending, opening and closing are the checker's.** In
  VeriFast programs written by models, 46% of the errors are `open` and
  `close`. Rejected: a cut by range written by hand.
- **D31, only where the constructor is visible.** The module that sees the
  constructor owes the proof when the value is whole again. So a client
  cannot write through an address into the buffer of a `Vec`; it asks
  `lend`, which gives a `Trade`.
- **D33, `Frozen`** is the discarded fraction of Iris: nobody joins the
  part 1 again, so nobody writes or frees. Rejected: `Frozen` built on an
  invariant.

## Blocks, `match`, `loop` (D34, D35)

- **D35, a loop captures what it leaves as it found it.** VeriFast, Pulse
  and Viper frame by themselves what the loop invariant does not cite. CN
  and Verus have the writer repeat it, and CN documents the confusing errors
  that follow. A loop invariant is the rule that weighs most on a writer.

## Types with parameters left out (D36 to D38)

- **D36.** A `Ref` names a layout, and the erased parameters of a type are
  no part of it: `Ref(Vec(T = u64))`. An element of a container needs the
  same type: without it every `Vec` inside a `Vec` of `Vec` would have the
  same `items`.
  - Rejected: `T` by position, `Vec(T)`. It is an exception to 2.3, the
    reader has to know which formers fall under it, and the full form then
    repeats what `items` says.
  - Rejected: two `Ref` types being equal when their layouts are, with the
    relation a write through a lend used. The full type is in the access.

## `const`, `Host`, literals (D39 to D42)

- **D39, `const T` is the type.** A type is never computed, so `const`
  before a type and `const` before any other expression never meet. The old
  reason against one spelling was written for `ref p` and `Ref p`, which
  took the same operand. It never held for `const`.
- **D40, `Host` is taken and given back.** One rule for every token, and
  the order of effects is in the types.

## Numbers and addresses (D43 to D46)

- **D43.** Two `Ref` of two allocations are never equal, whatever their
  numbers, so `==` cannot give `Eq(a, b)`.
- **D44.** `ptrtoaddr` is in LLVM 22. The clang in use has not got it.
- **D45.** `with_address(p, 0)` would make a null `Ref`.
- **D46.** From the proposal: `from_exposed` is the only way from a number
  to an address.

## Integers (D47 to D50)

- Bytes need `u8`. The design is the one `rationale.md` 2.12 describes.

## Bytes, unions, casts (D51 to D56)

- From the proposal, section 14. The clang in use has no byte type, so
  bytes move by `memcpy`, and an integer over the bytes of an address is a
  plain load.

## Globals and hardware (D57 to D60)

- **D57, `memory.static`.** A name stays a value, the cell is behind a
  `Ref` as every other cell is, and the top level stays the checker's. It is
  the design of `Device`.
  - Rejected: `mut counter: u64 = 0;` at the top level, written by name.
    `mut` would mark a binder; the top level would gain a variable of the
    program; and `counter = 5;` in a body would make a local in silence,
    since a local may take the name of a global.
- **D58.** Nothing needs a variable of a thread yet. What a thread owns
  goes in the state it is spawned with.
- **D59, a `Device` is a token.** A volatile read is no function of its
  arguments, so it takes a token (D8).

## Threads (D61 to D63)

- **D62.** The result type is a family over the state. Otherwise an access
  that comes back does not speak of the address that went in.

## Invariants (D64 to D71)

- **D68, D71, levels and no later modality.** PulseCore has this scheme,
  mechanized. What it gives up is an invariant that holds one of its own
  level; PulseCore later left the scheme for that, for task pools. Verus
  avoids the paradox by having no ghost closure. A `Trade` is one, so it
  counts in the depth.
  - Rejected: a level written by hand with the rule of one more for each
    nesting.
- **What the model found** (`model/README.md`, "Invariants by level").
  The content is a code, not any proposition: that is how two owners agree
  on it with no later. `create` and `cancel` take a mask, because the
  content goes into and comes out of the world the mask owns. Without the
  premise on depth the rules prove `False`: the model has that proof. Tried
  and set aside: a tower of signatures, which cannot sit beside the
  invariants of Iris that the logic of weak memory needs; later credits,
  since the library opens and closes any number of times between two
  instructions. Reported by the writer of the model and not checked against
  the sources: the stratified scheme is of the first PulseCore paper, and
  the one of PLDI 2025 has a later; Nola (Matsushita and Tsukada, PLDI
  2025) keeps propositions with no later by storing syntax.
- **D66, checked at every statement while the invariant is open.** Verus
  checked this where the invariant is closed, and that was wrong
  (VerusBelt): code that never closes it is never checked.

## Ghost state, prophecies, `Trade` (D72 to D76)

- **D72, an algebra.** What is trusted is four externs over any algebra.
  `Law` is a record of the library over them, so a new kind of ghost state
  adds nothing to trust. It is the ghost state of Iris, which is what the
  model proves.
- **D75, `Trade` keeps its resource, and names how it is used.** The
  automation of magic wands in Viper was unsound. Rejected: a `tracked
  type` of the library with the kept type as a field. A field that is a
  type puts it one level up, and it could not be kept in an invariant.

## Atomics and memory orders (D77 to D82)

- No production verifier supports weak memory orders. The rules are those
  of iRC11 and Compass, which are proved over Iris.
- **D78.** Rejected: `.Relaxed` moving a `Stake`.
- **D82, the branch.** Load buffering was seen on the Apple M1, and in the
  code LLVM and GCC emit for Arm, RISC-V and POWER. The logic needs a
  relaxed load never to pass a later store, and a branch on the value loaded
  makes it so. The cost is reported as about 2.5 to 2.9% (secondhand).
  - It is written in assembly: LLVM follows C11, so it may move the load,
    or drop a branch it sees as useless.
  - Rejected: `ldapr` in the place of the branch.
  - This is a cost at runtime paid for a proof, and code nobody wrote. It
    goes against the first rule of the language, and the owner took it:
    without it no rule of `.Relaxed` is true of the machine.

## What LLVM is told (D83 to D85)

- **D83.** A right follows the token. `noalias` of LLVM follows where a
  pointer came from. With an address that is copied the two come apart:

  ```
  f = function (p: Ref(u64), old: 0 u64, w: Access(p, old),
                b: Ref(Box), rb: Access(b, .Box(p = p), part = _))
      -> (x: u64, w: Access(p, 7), rb) {
      mut p.deref = 1;
      g(b);              // g writes 7 through b.p; the access found is w
      (x = p.deref)      // 7; with noalias on p, LLVM folds it to 1
  };
  ```

  The history of Rust with `noalias` says the same.
- **D84.** Rejected: `noalias` from an access in a signature. Rejected:
  scoped `noalias` metadata on each load and store, which has an open bug
  in loops in LLVM.

## The model (step 16)

- Each `extern` of memory and of concurrency is a sentence the checker
  believes. If two of them disagree, the checker proves anything. In Verus
  a rule of invariants stayed wrong for years.
- Rocq with Iris: fractions, ghost state, prophecies and the weak orders
  are proved there. Invariants by level are not, and are built in the
  model after PulseCore.
- Rejected: Lean, where almost none of it exists; F\*, which has the
  invariants by level and not the weak orders; no model.

## What the writer writes more

- Research did not measure length. The errors of models are in proofs, in
  invariants and in what is particular to a verifier. On the benchmark of
  vericoding, Dafny passes 82%, Verus 44%, Lean 27%.
- So what is worth doing for the writer is opening, closing and the frame
  of a loop. A shorter signature gains little.
