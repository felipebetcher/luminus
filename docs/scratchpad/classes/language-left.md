# What of the language is left

What `lang.md` states and the compiler does not do yet, by group, and
what is deleted or made general before it is built. An item goes from
this file when it is closed.

Measured on `6c1d1587`. `compiler/check.sh` passes: 5422 tests, none
fails, 23 are ignored. `lus check` on `std` and `examples` reports
nothing, in 11 s in release. Every claim of `findings.md` on the compiler,
the text and the library was tried again on this tree, with the release
binary or by reading the code; the model was not. About half were fixed
already. An item below was reproduced unless it says "read".

A repro leaves its imports out. They are
`(Host, puts, abort, exit) = std.effects;`,
`(Access, Ref, Frozen, Heap) = std.memory;` and `memory = std.memory;`.

## The order

What is removed is code that is of no use, or that repeats what the
general code already does. What works is not removed to be added again
later: a feature, a rule of comfort and an optimization that is in all
stay as they are. Nothing new that is special to a case, for time or for
a limit, is written before every feature works. Nothing is written on
code that a decided design replaces: what replaces it comes first.

So the work is in three parts: simplify, complete, optimize. This section
says what each piece of work is, where it is, and what it comes after. It
does not say who does a piece, how many pieces go at once, or how a piece
is cut: that is to be worked out from this list.

A piece is done when its items are gone from this file, each repro that
was refused or accepted wrongly is a test that passes, and
`compiler/check.sh` passes on the tree with the piece in.

### 1. Simplify

"Structure, first" below has each piece in full.

| Piece | Where | After |
|---|---|---|
| S1a. The old names of the operators stop being read, and the tests that pin them move to the real library | `lus_kernel`; `lus_elab`; `lus_backend`, each by itself | nothing |
| S1b. What nothing builds or reads goes | each crate by itself | nothing |
| S1c. The old names go from `Builtins` and from the fixture libraries | `lus_core`, and tests of every crate | S1a in the three crates |
| S1d. `check_named` goes | `lus_kernel`, and tests of `lus_elab` | S1a in `lus_elab` |
| S1e. `Term::U64` goes | the four crates | S1c |
| S1f. Stale text | `compiler.md`, comments | nothing |
| S4, the backend: one pass; then the rows; then one walk over a type | `lus_backend`, `lus_cli` | S1 there |
| S4, the kernel | `lus_kernel` | S1 there |
| S4, the core: the children of a term; then the closure and the kind of a function type; then the two lists | `lus_core`, read by `lus_elab` | S1 there |
| S4, the search | `lus_elab` (`moves`, `memory`, `tokens`, `facts`) | S1 there |
| S4, the front | `lus_elab` (the other files), `lus_core` for Tarjan | S1 there |
| S3. One walk over the formation of a type | `lus_kernel`; `lus_core`, each written apart | S4 there |
| S2, step 0: six changes that do not depend on each other | `std/`, `lus_core`, `lus_kernel`, `lus_backend` | S1 |
| S2, step 1: `layout` | `std/`, `lus_core`, `lus_kernel`, `lus_backend`, `lang.md` | the one walk of S4 in the backend |
| S2, steps 2 to 6, in their order | `std/`, `lus_core`, `lus_decide`, `lus_kernel`, `lang.md` | step 1; each after the one before |
| M7. One table of the names of the library | `lus_core`, read by the other three | S1c |

### 2. Complete

| Piece | Where | After |
|---|---|---|
| The text: "The text" and "Decided here" | `lang.md`, `rationale.md` | nothing; every group reads it |
| E1 | `lus_elab` | S1 there, the text |
| M3, then M1: with them, E2 | `lus_elab` | S4 of the search (one channel for a move), the text |
| M5, then E3. M4 with "a `Device` cut by range" | `lus_elab` | S4 of the search; M4 after step 0 of S2 |
| E4 | `lus_elab` | the text |
| C | `lus_core` | S1 there; the items that name S2 or S3 after them |
| K | `lus_kernel` | S2 and S3 |
| B | `lus_backend` | the one pass of S4 |
| X | `lus_elab`, `lus_kernel` | step 0f of S2 |
| L | `std/` | `NoMask` in C; the law of a piece after its lemma in the model |
| "Not settled" | by crate | with the group of the same crate |

Pieces in `lus_elab` change the same files, so two of them are not
written at once.

### 3. Optimize

"Optimization, last" below, after every piece of 1 and 2.

### Where it stands

On `classes` at the commit of this file: the gate passes, with 5433
tests, none failing and 23 ignored. Nothing of the three parts is begun
but S1a of the kernel: the worktree of `lane/kernel` holds
`lus_kernel/src/eval.rs` changed and not committed (the path of the old
operators deleted, not built and not tested).

## Decided here, not written yet

Ten questions the findings left open, each settled from the text, the
code and the model. The owner may change any of them; none waits.

1. **3.1: `magnitude` stays an atom, and the library proves its law.**
   `magnitude_same: function (x: Int, least: IntLe(0, x)) ->
   Eq(.NonNeg(magnitude(x)), x)`, proved by a `match` on `x`. A program
   that reasons about the count of a signed shift calls it, and 3.1
   decides the rest: tried on this tree, `Lt(magnitude(int(b)), 32)` from
   `Counts` and `Shifts` passes with the lemma in scope and fails without.
   Why: the general code covers the case, so a rule of 3.1 for it is an
   optimization. No code in either checker. Item: L.
2. **3.1: `Not(P)` is a goal of function type.** `P` is a hypothesis, read
   if 3.1 reads its form and left unread if not, as any hypothesis in
   scope is, and the goal is `Empty`. The opening of 3.1 is changed to say
   so. Why: "Numbering" already states it, the kernel is written so
   (`lus_kernel/src/arith.rs:1373`), and it is the rule of every goal of
   function type, so the list of the opening is a second rule for the
   same thing. Code: C, the checker stops refusing `Not` of a `P` that is
   no goal form as "not read as arithmetic".
3. **2.15: an operation under `const` that does not meet what it owes is
   LUS2029, alone.** "stuck at `add_exact`, whose result does not fit" is
   the fourth way a `const` is stuck. Why: the operands are closed, so the
   hole of the operation would say the same fault with the same numbers;
   one fault is one error. No code.
4. **4.8: "mentions" reads no function type and no `Give` or `Get` of a
   `Trade`.** A function over a `Mask` holds no `Mask`: 4.8 already says
   they are "binders and results of functions". The code does this
   (`lus_core/src/depth.rs:21`).
   **A type variable given to what stores is held by a judgment,
   `NoMask(S)`**, a goal form decided by looking at the type, as `Splits`
   and `Objective` are, with the walk of "mentions". `spawn` owes it of
   its state, `invariant.create` of its content, `trade.make` of its kept
   part. On a type variable it is not decided, and generic code takes
   `plain: NoMask(S)`. Why: today `go(S, state: S)` that spawns passes at
   `S = Mask(..)`, and a `Mask` in another thread is what the rule is
   there to refuse. Rejected: a check at each instance, which reads the
   body of a generic function again for each call and gives the kernel
   nothing to check at the definition; `Lt(depth(S), 1)`, which holds of
   `Mask(t, 0)` and does not read `RootMask`, `Above` or `Opened`. It is
   no walk of its own: it is one more table over the one walk of S3, and
   waits for it. Then `std/`, and a lemma of the model for each of the
   three externs.
5. **4.9: `AtomicUpdate` is a definition of `trade.lus`, not a rule.** It
   is a `tracked type` over what the language has: a kept part and a step
   that takes either "give up", and gives the update back, or "confirm",
   and gives the result. 4.9 keeps its paragraph and gains the signature
   when the library has it. Why: the proposal names it in one sentence
   and no rule of the language is special to it; `lang.md` states rules,
   and section 6 lists what the library has. If the definition is refused
   (positivity, the level of the kept part), the refusal is the finding.
   Item: L.
6. **5 and 3.3: a type of several constructors that needs no tag is laid
   out as a tagged one, less the tag.** Each constructor's fields in the
   program are a struct at offset 0; the size is the largest, rounded up
   to the largest alignment. So `size` of it is a closed number at every
   index. Why: an index is erased, and what is erased changes no code, so
   the layout cannot follow it; a function over `Pick(which)` with
   `which` not known is compiled once. Rejected: a layout for each index,
   which makes `size(Pick(n))` an atom and the type unsized where `n` is
   not closed. Today the backend gives `Pick` a tag (`i1`) and both
   fields, since its test for a tag is weaker than 3.3. It is written
   once, in the primitive `layout` of S2, which the core, the kernel and
   the backend then read; it is not patched into the three layouts of
   today.
7. **2.15: no rule for an address of a constant loaded from a table.**
   The `Frozen` is made where `.ref` is made and is carried as any fact:
   the program keeps, beside the table, an erased function from an index
   to the `Frozen` of its entry. 2.15 gains the sentence and an example
   that the checker accepts. Why: the explicit language comes first, and
   nothing here needs a rule; a table type that carries its facts is
   under discussion.
8. **3.5: the number of a piece.** `nat(value(piece(of, k)))` is
   `rem(div(nat(address(of)), pow2(mul(8, k))), 256)` for `k` below 8,
   and `freeze_bytes` leaves that number. Why: 3.5 says it in prose, both
   targets are little-endian (section 0 trusts the order of bytes), and
   `address` exposes nothing. The text now; the `extern` of `bytes.lus`
   after its lemma in the model, which has `joins_bytes_of` over the
   pieces already.
9. **2.6: a `match` whose every branch never returns agrees with any
   tokens**, as a `match` with no branches does. Why: 2.6 says it "never
   returns itself", control never gets past it, and the tokens its
   branches took are owed to no one. Code: E2.
10. **2.11 stands: no integer type is the default.** The examples of 2.2
    and 2.15 become `limit: u64 = const { 4000 + 96 };`. The expected
    type of `+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`, `>>` is the type
    of its operands, so it reaches two literals; `<` and `==` of two
    literals stay LUS2002. Why: what you read is what runs, and a width
    nobody wrote is not read. Code: E1.

## The text

Decided, and not in `lang.md` or `rationale.md`. The decision is in
`findings.md` under the section named, or in the code cited.

- **1.3, rule 6.** `x: tracked T` with `T: Type` makes its function an
  action by type. A call of a tracked function is no term, whatever its
  type.
- **2.10.** The cell of a local stands only as a binding, which gives its
  frame mark an end, and a cut taken apart is bound first. What a cut
  gives of a `tracked` field of an `.Uninit` content.
- **2.11, 2.12, 8.** The code of a negative literal at an unsigned type
  (LUS2015 today) and at `Nat` (LUS2001 today). `==` on the addresses of
  two live cells decides whether they are one cell.
- **2.15 and the row of LUS2029.** A fourth way a `const` is stuck: an
  operation whose operands do not meet what it owes ("stuck at
  `div_exact`, whose divisor is zero").
- **3.1.** The two guarded facts of `size(Array(T, n))`, as
  `arith/translate.rs` has them. A call of closed arguments that does not
  compute to a number falls to the other rules. An atom that names a
  parameter of a goal of function type stands in no made hypothesis, and
  a `Not(Eq(a, b))` that is itself a parameter makes no difference.
- **3.5.** A value with a proof is built by its constructor from the
  plain tuple of its fields.
- **3.6.** A `type` reaches only its fields, a declared former its type
  parameters. A call of a definition that does not reduce is an atom.
- **3.8, 2.5 and the row of LUS4028.** No class is objective by itself. A
  declared type of class `*` or `0` that the list does not name is
  objective. A sort is objective. A variable of any sort is not decided.
  The sentence on a call that does not reduce goes. `rationale.md` 3.8
  follows.
- **4.2.** `main` is called by nothing, itself included, and it is the
  one of the root module. (Its code is E4.)
- **4.8.** A machine operation in an argument of the instruction is
  computed before `open`. A list literal, a lend and the address of a
  field are named among what is admitted while an `Opened` is held.
- **5.** The C type of an integer, of `Byte` and of `Unaligned(T)`. A
  `.Sequential` store on arm64 is `stlr` and a full barrier (the backend
  writes it). A read of a record is one load for each leaf, and so is
  `device.read`. The alignment of an integer, a `Ref` and a `Byte`. The
  size of a record with no field left, of `Thread`, of a function value.
  The convention of a call through a function type for a binder given
  back in place. A tail call in a cycle whose functions do not give the
  same fields back is no jump. A `pub` constant is no data symbol. The C
  prototype of a `pub` definition.
- **`rationale.md`.** 3.2: hints, rejected for now.

Decided, not written and not built, so the text goes with the code of
its group: `Guarded(P = Q)` as a some-type (E4), a literal under open
keys (E1), rule 3 of the search (E3).

## E1. `lus_elab`: constants and operators

- **2.15.** `.ref` of a key is LUS2038 or LUS9001:
  `f = function (n: const u64) -> u64 { p = n.ref; p.deref };`
- **2.15.** An array literal for a local of type `const T` is LUS9001:
  `t: const Array(u32, 3) = [4, 5, 6];` in a body.
- **2.15.** A `const T` binding whose value is closed and no value form is
  LUS9001 (`function.rs:959`), so LUS2029 and LUS2030 never fire:
  `k: const u64 = ff(a = 3);`. It is a guard of twelve lines in front of
  a path that computes any closed term.
- **2.15.** An operator in `value` of `memory.static` is LUS2016:
  `k: u64 = 4000; pub a = memory.static(value = const { k + 96 }, T = u64);`
- **2.12, 2.15.** An operator in a lambda given to a key at a call is
  LUS2016, where at the top level it passes:
  `max(a = x, b = y, ord = .Ord(lt = function (a, b) { a < b }, eq = function (a, b) { a == b }))`.
  The ignored test `elab_const.rs:123` waits for it.
- **2.2, 2.15.** An operator on two literals is LUS2002, with an expected
  type too: `limit: u64 = const { 4000 + 96 };`. Without `const` it is
  LUS2002 where LUS2028 is due. The expected type goes down to the
  operands (decision 10).
- **2.11.** A literal under keys that are not closed is LUS2002, where it
  owes its range as a goal of 3.1:
  `zero = function (sign: const Sign, width: const Width) -> (x: Integer(sign, width)) { (x = 0) };`
- **2.15.** LUS2034 is not raised for a write to a constant in a branch on
  a value of the program:
  `k: const u64 = 7; match a == 1 { .Yes { mut k = 3; } .No { } };` passes.
- **8.** Two wrong programs get LUS9001 where a rule's code is due: a
  write through an index of what is no cell (`mut items[0] = a;` with
  `items: List(u64)`, `block.rs:1859`), and a write to a top-level name
  (`mut limit = a;`, `block.rs:2037`).

## E2. `lus_elab`: tokens through blocks, `match` and `loop`

The items on nesting below are one defect, and M1 and M3 of S5 are its
cure. None is built by itself.

- **2.7, 4.6.** A plain block statement that uses a token loses it:
  `{ puts(text = "a"); }; puts(text = "b");` is LUS4018.
- **2.6, 4.6.** A `match` inside an expression is not threaded:
  `exit(status = match inputs[0] == 1 { .Yes { puts(text = "a"); one } .No { two } });`
  is LUS4018.
- **2.14, 4.6.** A loop inside an expression that gives a token back is
  LUS9001 (`loops.rs:702`):
  `exit(status = loop (i: u64 = 0) { .Yes = i < 3 else { .No { i } }; puts(text = "x"); self(i = i + 1) });`
- **2.14.** A loop inside an expression that writes a local read beside it
  is LUS9001 (`ctx.rs:1574`), and so is a block:
  `y: u64 = { mut x = a; x } + x;`
- **2.6.** Branches that each fill a cell. After `alloc` of `buf`:
  `match p { .Some { mut buf.deref = 1; } .None { mut buf.deref = 3; } }; x = buf.deref;`
  is LUS4005. Nested in a second `match` it is LUS4023, "its type names
  what only the branch has", and the content names only the scrutinee.
- **2.6.** A `match` whose every branch never returns, then a use of the
  token the branches took, is LUS4018 (decision 9):
  `match c { .Yes { match abort(status = 1) { } } .No { match abort(status = 2) { } } }; puts(text = "b");`
- **2.7.** A write in a branch reaches the block after the `match`. The
  ignored test `elab_rebind.rs:237` states the old rule and is written
  again.
- **2.8.** The search for a measure does not see a write to a state
  (`elab_measure_search.rs:230`, ignored).
- **1.2, 2.14.** A loop state used once and dropped on a path: LUS4001
  names the start value, not the path (`lus_cli/tests/check.rs:300`,
  ignored).

## E3. `lus_elab`: the search and the moves

"A `Device` cut by range" waits for M4 of S5.

- **4.6.** A token given by name is not cast along a proved "same
  address", where a found one is (M5 of S5): with `left` proved to be
  `at_offset(..)`, `take4(p = left, a = a)` is LUS2001.

- **4.2, 4.6.** A `Device` cut by range is not built. With
  `pub extern REGS: Ref(Array(u64, 4));`,
  `device.write(at = REGS[2].ref, value = 7);` is LUS4018.
- **4.6.** A read of a field and a request for the whole in one statement
  writes 64 moves and is LUS4018:
  `both = function (whole: Device(BLOCK)) -> (whole, got: u64) { (got = device.read(at = BLOCK.status.ref).got) };`
  An `Access` does the same.
- **4.6, rule 3.** A request compares every fixed argument by 3.2, not
  only an address and numbers (`tokens.rs:2018`). A first try broke
  `arc.lus` and `chain.lus`: a candidate that was "no" becomes "not
  known" when 3.2 waits. Closed, it deletes `.Refl = same` and
  `.Refl = is_last` in `arc.lus`, `mutex.lus` and `flag.lus`. The text of
  4.6 is changed with it.
- **4.6.** An address that is a `match` whose scrutinee is a call or a
  name with a value is LUS9001. The text states it as a limit, so the
  item is to lift the limit or to leave the text as it is.
- **2.10.** The address of an element of a local array, then a read
  through it, is LUS9002:
  `cells: Array(u64, 2) = [5, 32]; p = cells[1].ref; x = p.deref;`
- **2.10.** A write of a repeat whose count is not closed is LUS3002, with
  two sides that print the same: `mut at.deref = [0; nat(n)];` against
  `Access(at, [0; nat(n)])`.
- **2.10, 4.2.** A cell freed while it holds a value used once is LUS3002,
  not LUS4006: `mut cell.deref = .Rec(item = 1, t = t); memory.free(at = cell);`

## E4. `lus_elab`: declarations and patterns

- **2.3.** `Guarded(P = Q)`, a type parameter written by name and the
  rest left out, is LUS2020 where it is a some-type:
  `some = function (Q: tracked Type, g: Guarded(P = Q)) -> (g) { };`
- **2.4.** A `type` in a block is not built as the value of its binding
  (three ignored tests of `elab_inductive.rs`), and one that mentions an
  outer name is LUS9001 (`inductive.rs:787`):
  `f = function (T: Type) -> Type { Color = type { Red(x: T) }; Color };`
- **8.** A constructor of a `type` that failed has no LUS2024
  (`elab_inductive.rs:679`, ignored).
- **2.6.** `as` on a tuple pattern read by a path is LUS9003:
  `(a = x, b = y) as whole = p; whole.a`
- **2.8.** A fuel is not inferred across a cycle of forward declarations
  (LUS5001); the same recursion with `self` passes. Two functions `up`
  and `down` that call each other with `n - 1` after `n == 0` show it.
- **2.3.** LUS2002 lists one waiting equation where an `Eq` has two
  (`elab.rs:1139`, ignored).
- **1.3, 2.2.** A top-level value that nests a call that is no term is
  LUS4001, "used more than once":
  `pub top: u64 = close(h = open(x = 1));`
- **4.2.** A call of `main` is accepted:
  `again = function (host: Host) -> (host) { main(); };`
- **8.** No failing case expects LUS9002 (`elab_fail.rs:155`, ignored).

## C. `lus_core`

- **3.8.** `Objective` of a type that holds itself at other parameters is
  accepted where it is false (S3): with `Pick(.Yes) = Host`, `Pick(.No) =
  Unit` and `Loop = tracked type (b) { Here(x: Pick(b)), Next(rest:
  Self(Flip(b))) }`, `ok: Objective(Loop(.No)) = _;` passes the checker,
  and the kernel refuses it.

- **1.2.** A function whose result is a bare `T` is tried and erased in
  silence, where it runs (`check/erased.rs:250`). The error shows only at
  a caller, on the wrong function.
- **1.2.** A `*` field of the result of a tracked function is not held at
  `0`: `(n) = tf(k); (out = n)` passes, and `n` is in the program.
- **1.2.** A function that runs with a result of class `0` counts its
  result at `1`: `pinned = memory.freeze(at, access = t); pinned` is
  LUS4001.
- **3.3, 2.6.** The test for a tag tells two constructors apart only by
  constructors or closed numbers at an index, where 3.3 asks unification
  (`class.rs:1058`, read). It errs towards a tag.
- **2.10, 2.3.** Three cases where the core accepts and the kernel
  refuses, each an ignored test of `lus_kernel/tests/agree_forms.rs`,
  each with `lang.md` on the kernel's side: a read with a `Full` proof of
  another content; a mend whose content is ill typed in an erased field;
  a some-type told by its marks and not by `self`.
- **3.1.** A function of the program whose body is an interpreted call is
  an atom, where the text computes it:
  `double = function (n: Nat) -> Nat { add(n, n) }; f = function (a: Nat, b: Nat, h: Eq(b, double(a))) -> Le(a, b) { _ };`
  is LUS3001.
- **3.1.** `length(take(k, c))` is read as `sub(k, sub(k, length(c)))`,
  and the text writes `sub(length(c), sub(length(c), k))`
  (`check/typing.rs:702`, read). The same number, another term.
- **2.15.** A closed computation as the scrutinee of a `match` statement
  has no LUS2028; in tail position it has:
  `match id(x = 7) == 0 { .Yes { } .No { puts(text = "wrong"); } };`
  passes. `compared` of `lus_cli/tests/work.rs` is built on it.
- **2.15.** LUS2028 names `0`, the start of a loop state, and not the
  loop.
- **2.15.** `memory.checker_heap` does not run in the checker (LUS2029,
  "an extern with no equation"), so nothing tests that a `const` that
  leaks is refused. The checker's memory reads no address inside a cell
  (`strict/memory.rs:17`, read).
- **4.8.** After S3, `NoMask` (decision 4): the goal form, its decision,
  and the premise read at `spawn`, `invariant.create` and `trade.make`. Today
  `go = function (S: Type, state: S, run: ..) { spawn(state, run, ..) }`
  passes at `S = Mask(t, 3)`.
- **3.1.** `Not(P)` with a `P` that is no goal form is read as a goal of
  function type (decision 2): `Not(Not(Le(a, 3)))` is "not read as
  arithmetic" today.
- **5, 3.3.** After S2, step 1: `size` of a type of several constructors
  with no tag is a closed number (decision 6); `size(Pick(1))` is an atom
  today.

## K. `lus_kernel`

- **4.6.** The kernel refuses a read of a cell whose content is a
  `match`. The example of 4.6 itself is LUS7001:
  `(larger) = pick(first = a, second = b, is_second); value = larger.deref;`
  `lus_elab/tests/elab_tokens_cases.rs:98` and `:142` expect the refusal.
- **4.8, 5.** After S3 and S2: `NoMask` and the layout of a type with no
  tag, each written from `lang.md` (decisions 4 and 6).
- **2.15.** The strict evaluator: what of `Field`, `Cut`, `Mend`, `slice`,
  the allocators, `checker_heap`, `alloca` and `static` it reads is not
  settled (see "Not settled"); `marks.rs:1035` still counts only the
  value form of a `const`.

## B. `lus_backend`

- **5.** The tables of the library are keyed by file and name under any
  root (`lower/names.rs:56`): a program's own `memory.lus` with
  `pub extern free: function (x: u64) -> u64;` is taken for the
  library's, and `lus build` is LUS9003.
- **5.** A returned `Ref` has no `nonnull`:
  `pub same = function (p: Ref(u64)) -> Ref(u64) { p };` gives
  `noundef ptr`, and the parameter has it.
- **5, 3.3.** After S2, step 1: a type of several constructors that needs
  no tag has one: `Pick` above is passed as `(i1, i64, i64)` (decision 6).
- **5.** Whether a re-export is an alias is not settled: every export is
  a wrapper that calls the function.

## X. Where the checker accepts and the kernel refuses

Each is LUS7001 on a program the checker passes. The first step of each
is to say from `lang.md` which of the two is right. The first four are
about the length or the content of an array given as a list, which S2,
step 0f, moves out of the kernel: they are taken after it, and may be gone
by it.

- **2.15.** A top-level array constant copied into a local:
  `table: Array(u64, 3) = [1, 2, 3];` then
  `copy: Array(u64, 3) = table; copy[i]`.
- **2.15.** A cell of static memory whose value is an array literal:
  `pub cells = memory.static(value = [1, 2, 3], T = Array(u32, 3));`
- **2.15.** A key given an array literal: `pick(i, table = [1, 2, 3])`
  with `table: const Array(u32, 3)`.
- **2.10, 3.1.** A list literal whose length only a hypothesis decides:
  `g = function (n: Nat, same: Eq(n, 2), a: u64) -> u64 { cells: Array(u64, n) = [a, a]; a };`
- **2.7.** A block that writes a local from outside it with a value that
  owes a hole:
  `g = function (a: u64, b: u64, ok: Lt(add(nat(a), nat(b)), pow2(64))) -> u64 { x: u64 = 0; { mut x = a + b; }; x };`
- **2.15.** A closed `loop` bound to a local, then a `match` on it: "a
  call that is no term stands where no code is".

## L. `std/`

- **3.1.** `magnitude_same` in the prelude (decision 1).
- **4.9.** `AtomicUpdate` in `trade.lus`, as a `tracked type` over the
  rules the language has (decision 5).
- **4.8.** `spawn`, `invariant.create` and `trade.make` take `NoMask` of
  what they store (decision 4), after C.
- **3.5.** The law of the number of a piece (decision 8), after its lemma
  in the model.

## Not settled

Claims of `findings.md` that this pass could not try in a few minutes
each. Most speak of the inside of a pass and have no source repro. Each
is tried with the group of its crate, and becomes an item above, a test,
or nothing. Lines are of `findings.md` at `6c1d1587`.

- `lus_elab`: 450-464 (the mend after `as_array`, `forget_at` at a length
  not closed, `split_alloc`, a content that is a variable of a some-type,
  three requests of one access); 467-470; 491-496 (marks and defaults);
  509-513; 523-533 (goals decided in place, a product of two parts);
  543-579 (requests that wait, branches that never return, the order of
  branches, a loop in tail position of a branch); 602-605; 615; 643-646;
  657-659.
- `lus_core`: 229-237; 414 (a field of a class not known in a `*`
  value); 477-480; 500-505; 517-522 (`Splits` as a family, `Shell`,
  `Stake`); 626-630; 651-653.
- `lus_kernel`: 729-732; 751-753; 768-769 (a `RootMask` left in a loop of
  `main`); 772-773 and 779-788 (LUS4025, and what is admitted while an
  `Opened` is held); 796-797 (LUS4028); 803-805; 812-814; 831-838.
- `lus_backend`: 428-430; 693-697; 706-707 and 714-715 (the interpreter).
- README, "Reported, not confirmed": a type whose arguments grow at each
  nesting; an array with `update`s of stuck contents; the five entries of
  "Smaller" on printing, tuples and `abort`.

## Works today, and is left as it is

Nothing below is removed, and nothing is built to replace it now. Each
works. Some of it is special to a case or is there for time; it stays as
it is until every feature works, and is looked at again then.

- The machine integers computed natively in both checkers.
- What LLVM is told: `check/alias.rs` and the facts of the backend.
- The branchless move of a variant, the shared slots of a variant, the
  results of a cycle given through an address.
- The caches: the scope of the search (`tokens/scope.rs`), the memo of
  `whnf` and the order of work of conversion in the kernel,
  `erased_by_head` of the strict evaluator.
- The search under each case of an address that is a `match` (4.6).
- The measure of a loop found by the checker (2.8, 2.14).
- The facts of a token stated where it comes into scope (4.6).
- The text of an error special to a goal form.
- The steps of the contents and the spelling of a content, by the names
  of the lemmas of the prelude.
- The search of the kernel for the parameter that decreases.
- What a body writes found by elaborating it and taking it back, though
  a `match` nested fourteen deep takes 19 to 24 s.
- `half` with a rule of its own.
- The text form of the backend's IR, with its reader and its interpreter.
- The C calling convention written by hand.
- Every limit.

## Structure, first

What is deleted because it is of no use or repeats the general code, and
what a missing feature is built on. None of it changes what a program
means, and none of it takes away something that works. Five audits read the compiler for it,
one for each of the kernel, the core, the search, the front of the
elaborator and the backend; none ran `cargo`, so a deletion below is read
and not yet tried. Sizes are counted lines unless they say "about".

### S1. What is left of the old language, and what is dead

No dependency. Each is a deletion and a change of tests.

- **The operators as builtins**: `add_u64`, `sub_u64`, `half_u64`,
  `lt_u64`, `eq_u64`, `succ_u64`, `add_u64_checked`, `u64_type`, and the
  library with `u64` alone. No file of `std/` or `examples/` declares one.
  The kernel: `Machine::{Add, Sub, Half, Succ, Lt, Eq, AddChecked}` and
  what serves them in `eval.rs`, about 140 lines. The core: the tail of
  `machine_call` and `checked_sum` in `eval.rs`, arms in `strict.rs`,
  `closed.rs`, `integer.rs`, `typing.rs`, `nosize.rs`, about 140 lines,
  and the fixture libraries of `testing.rs`. The elaborator: the tail of
  `one_operator`, `literal_half`, `extern_of`, `only_two` and the rows of
  `top.rs`, about 200 lines.
- **The tests that pin them.** 17 test files of `lus_elab` run over
  `tests/memory_lib/`, a second copy of the library (811 lines) that lacks
  `placed`, `address`, `align` and more, so they do not test what `std/`
  runs. `lus_kernel/tests/strict.rs` builds its library on the old names
  (96 mentions). They move to `std/`.
- **`Term::U64` and `Value::U64` beside `Term::Integer(U64, _)`**: one
  literal, two forms. About 97 mentions in the core, 60 lines in the
  kernel, 16 arms in the elaborator, 15 lines in the backend.
  `lus_elab/src/literal.rs:98` is the one maker. After the builtins above.
- **Built by nothing, or read by nothing**: `PiClass::Runs` and
  `Stuck::Cell` ("a function type with a `mut` parameter"),
  `CheckCode::NotBuiltYet`, `Why::NotBuilt`, `Builtins::ptr`; the fields
  `leak`, `offset_whole`, `array_eq` and `wf_lex` of `Builtins`;
  `opened_record_mut`, `unifier_mut`, `resolve_head` in the elaborator;
  `level::node_count`, `lib::former_mentions` and three methods of the
  cache in the kernel.
- **Only tests call it**: `check_named`, with `naming`, `with_mains` and
  `mains: Option` (25 callers, all tests); the reading mode of the kernel
  (`Kernel.readings`, `arith::read`, about 90 lines).
- **The backend**: `Declared::Integer` and the eight rows `machine.u8` to
  `machine.i64`, which never match since the library defines those types
  (the patch on `lane/memory` has it unfinished); `IntegerRow::{Widen,
  Narrow, NarrowChecked}`, externs the library does not have; `lower` and
  `lower_roots`, wrappers only tests call.
- **Stale text**: `compiler.md` 3.6 ("one walk and no IR in between",
  `widen`, `narrow`); the doc of `Stmt::Let` in `ast.rs`; "a function type
  with a `mut` parameter" in four files of the core; the header of
  `rir_programs.rs`; the doubled prefix of the LUS9001 message.
- **The documents.** No `Ptr`, twin, `Place` or lend of the old language
  is left in `lang.md`, `rationale.md`, `std/` or `examples/` but as
  history: the retired rows of `lang.md` section 8 and two entries of
  `rationale.md` (124, 1264).

### S2. The judgments of the kernel as definitions

`reflection.md`, decided there. Its table of the kernel holds on this
tree (28,640 lines outside tests against 28,648 stated).

- Step 0: `Part`, `View`, `Write`, `Region` and `Heap` are data; `retype`;
  `Lex` is a term; the length of a list given for an array is a hole the
  checker writes (0f, free to start now that the two readings of an array
  are in). After 0f the kernel calls no decision procedure: `decides` is
  its one call into `lus_decide`.
- Step 1: the primitive `layout`, one layout read by the core, the kernel
  and the backend; the patch on `lane/backend` has it unfinished. With it
  go the three layouts of the core (`arith/layout.rs`, `size_align` of
  `valid.rs`, `in_table` of `nosize.rs`) and `table.rs` of the kernel
  against `size::lay`.
- Steps 2 to 6: `Filled`, `NoSize`, `to_bytes`, `Valid`, `Kept`. They
  delete `valid.rs` and `filled.rs` from the kernel and 41 externs. To
  try in the pilot: one walker that gives the proof term or the reason it
  fails, so that the deciders of the core (3,044 lines) go too, in the
  place of a decider kept beside a builder.
- Every item on bytes, on `Valid`, on `size` or on a layout is written
  after its step, once.

### S3. One walk over the formation of a type

Feasible in both checkers, each written apart. In the kernel: `Splits`,
`Objective`, `depth` and `holds_code` are one skeleton with four tables
(877 lines today, about 350 fewer). In the core: `depth`, `Objective`,
`Splits` and `NoSize` (about 400 to 500 fewer). What differs is a table:
which fields count, how answers combine, the leaves by name, the fact in
scope. `NoMask` is then one more table. `class` stays apart in both: it
is a formula over the parameters of a former, and needs no limit.

The walks disagree today on the rule for a type that holds itself, and it
is a fault: the core's `Objective` does not compare the parameters, so it
accepts `Objective(Loop(.No))` where `Next(rest: Self(Flip(b)))` reaches a
`Host` (the kernel refuses it, LUS7001). The kernel's `holds_code`
compares only the former too; no case was built. One walk has one rule.

### S4. One mechanism where copies stand

No change of the language. In each crate, in this order.

- **The backend.**
  1. Lower in one pass. Every body is walked twice today: a plan that
     records a tape of facts, then an emission that replays it, because
     the builder of a function holds the program. About 700 to 1,000
     lines of `body.rs` and 400 of `externs.rs`. First: every construct
     written on the body of today is written twice.
  2. A row finds its operands as "the n-th binder in the program", as
     the rows of the integers do; `arity` and about 100 written positions
     go. `Free`, `FreeArray` and `FreeLibc` are then one row.
  3. One walk over a type for its leaves and its layout
     (`lower/leaves.rs` has two, about 150 to 200 lines), before step 1
     of S2, so that one walk is compared.
  4. `ERASED_MATCH` and `ERASED_READ` are a variant, not a message
     compared by text. `run` and `build_with` of the driver share their
     steps.
- **The kernel.**
  1. `root.rs`, `statics.rs` and `devices.rs` are three copies of one
     rule, what `main` holds and may leave (about 200 lines).
  2. `nat_op`, `int_op` and `int_sub` have arms of their own in
     `arith.rs`; each is a `match` on a closed `op` that the general path
     unfolds (about 45 lines; the same 30 in the core).
  3. `marks.rs` and `atomic.rs` each open a branch and read a type their
     own way; three helpers shared (about 250 lines). `marks` is what
     linearity rests on: its mutants stay green.
  4. The cut and the mend of a `Device` copy those of an `Access` (about
     95 lines). The terms of a former are walked in four places. The
     depth guard is written three times.
- **The core.**
  1. The children of a term, with the binders under each: about 14 files
     match every form of a term by hand, and `strict.rs` has the function
     as a private one. Exported, it is read by the elaborator too (about
     300 to 600 lines).
  2. Then one closure over "the body mentions" for the four tables that
     compute one (`ends`, `action`, `closed`, the kinds of `erased`), and
     one reading of the kind of a function type for the three that walk
     it (about 150 lines each).
  3. "The externs that compute" is one list, not three.
  4. A name of the library that is missing is an error when the library
     is read, not a rule that does not fire (about 40 sites).
- **The search of the elaborator.**
  1. The cut, the mend and the pieces of a `Device` are those of an
     `Access` with one parameter (about 300 to 400 lines).
  2. `Access` enters the table that serves `Alloc`, `Stake`, `Device` and
     `Seen` for a split and a join; `Halve` is a `Split` (about 150 to
     200 lines).
  3. "Forget" and "open" are kinds of a move: one channel that stops a
     statement and writes something, not three (about 120 to 180 lines).
  4. `facts::Declared` repeats six names of `Builtins`.
- **The front of the elaborator.**
  1. The names a pattern binds are computed in six places, Tarjan's
     components in three, a walk of the syntax tree by hand in ten, `as`
     in three branches of `matching.rs` (about 430 lines together).
  2. A statement whose value is one `+`, `-` or `/` has a path of its
     own, and `*`, `%` and the others do not, by a comment the old
     language left (about 60 lines).
  3. Three tables say "this expression is bound already"; `loop_pass`
     builds its states in three loops that differ by a tag.

### S5. The mechanisms that are missing

Each is how a feature that is missing gets built: once, and not as one
more copy. M3 and M7 remove copies that stand today.

- **M1. A `match`, a `loop` or a block inside an expression is bound in
  front of its statement**, by the signal a call that is no term already
  raises, with the expected type carried to it. Today three mechanisms
  stand side by side (`hoist.rs` for calls; `in_front` for a construct
  that is the whole value of a statement; `nested_in_front`, which
  recovers from a LUS9001 it tells by the end of its message), with a
  side channel of six tables. About 750 lines go and 100 to 150 come. It
  is every item of E2 on nesting: none is built before it. A plain block
  goes through it as a `match` of one branch, which is what 2.7 says a
  block is, and that closes "a plain block loses its token". No pass that
  rewrites the syntax first: a literal has no default type (decision 10),
  so the construct is bound where its type is known.
- **M2.** Not taken. What a body writes is found by elaborating it and
  taking it back, and that works; reading it off the syntax is for time.
  It is written with M1 only if M1 cannot be written without it.
- **M3. One retry at the statement.** A statement is wrapped by seven
  layers, each with a signal of its own to undo and write (`Bind`, the
  end of a message, `Move`, `Open`, `Forget`). One kind of retry, one
  handler. It is the shape M1 needs.
- **M4. One path of an address**: a root and steps (a field, a cell, a
  range, bytes), over which a request is answered by the token above it,
  cut down, or by the tokens below, mended. Today four pieces of code
  share nothing: `Access` by field, `Device` by field, `Access` by range
  and cell, `Frozen` by field and cell (about 1,800 lines). "A `Device`
  cut by range" of E3 would be a fifth, of about 700. It is written when
  that item is built, not before, and after step 0 of S2.
- **M5. A token given by name is cast as a found one is.** The search
  casts a token along a proof that two addresses are the same; a token
  the program names goes through unification only and is LUS2001. So the
  explicit language is weaker than the search today, against "the search
  writes what the program could write". The unifier asks the same
  question at an address and at a part (about 40 lines, and the arm of
  the search for it goes).
- **M6.** With the limits, last: `[e; n]` as a loop of `n` stores, `memset` where the bytes are
  one, and an array value above a size held in a slot and moved by
  `memcpy`.** Only the unrolled form is built, to 4,096 leaves. It stays
  for a small array in a state that a tail call carries. After the one
  pass of S4.
- **M7. One table of the names of the library.** Today `note_builtin` of
  `top.rs` (218 arms), the constructors of `inductive.rs` (50), three
  more lists by name in the elaborator, the rows of the backend by file
  and name (72 strings, with no root) and the kernel's table say the same
  names. One table in the core, which the others read by id.

## Optimization, last

After every feature works. Each adds code special to a case, for time or
for comfort.

- **Time.** The check of the library: 12 s against 1 s, almost all in
  "types and holes". The cost of a statement grows with the scope (160
  statements 1.5 s, 320 statements 5.7 s). `const count_down(n = 100000)`
  takes seconds. No memo of compared pairs in the kernel's `conv.rs`. The
  patch on `lane/core` (a profile and two speedups) waits here.
- **The limits of the compiler.** A limit that only a
  large program meets is no missing feature. The 24 atoms compared in a
  hole, which drop hypotheses with a note (`holes.rs:2857`). N reads of a
  local array, one a statement: LUS9002 at 160, since the goal of a hole
  binds every local of its site. `mul` of large closed numbers under
  `const`: LUS9002 (`const { big * 4294967295 }`). A local
  `Array(u64, 100000)` bound to a repeat: LUS7001, a limit of the kernel.
  The 64 moves of a statement and the eight builds of a request. In the
  backend: `[e; n]` above 4,096 leaves bound to a local is LUS9001, and
  an `Array(u64, 5000)` by value is LUS9002 (M6).
- **What is in already**: "Works today, and is left as it is" above.
- **What 3.1 reads natively.** A function the library can state by a
  lemma is not added to 3.1 before this point.
- **What LLVM is told** beyond what is built: `nonnull` on a returned
  `Ref` (in B above, last of its group).

## Not language, not structure

- **Tests.** Four `#[ignore]` that pass and go:
  `agree_forms::a_tuple_of_erased_fields_and_then_a_record..`,
  `source::the_address_of_a_dependent_field..`,
  `strict::max_through_a_key_of_an_order_is_accepted`, and
  `lus_cli/tests/check.rs:1100`. Two of `lus_cli/tests/kernel.rs` fail on
  a `--root` with no `NAME=`. Two of `lus_kernel/tests/source.rs` need
  terms built by hand. `elab_holes.rs:1198` fails on a count only, 23
  against 8. `mutants::every_mutant..` waits for the corpus.
- **Messages.** The LUS3001 of a division by a variable prints `Empty`
  and not `NotZero(b)`. A closed goal over `size` that fails has no
  counterexample. LUS4022 on a `Device` says "the access to". The LUS9001
  of a large array says "cannot check". `lus check --root case=. .`
  prints "lus: : not found". A side of a split by case that fails is
  LUS4005.
- **The backend.** A plain `load` or `store` carries no `align`. An exact
  divide is a plain `udiv`. The reader refuses a line over 65,536 bytes.
  No generator of programs for a differential test.
- **The library.** `lend` of `vec.lus` takes `flat`. No example uses
  `device.lus`, `eq_ref` or the `seq_*` instructions. `Int` has no lemma,
  and `int_inj` is over a signed type only. `Fits` is two names. Three
  examples abort where `spawn` gives the state back. `ghost.lus` has only
  `Variable`.
- **Others.** The CLI locks stderr before `run`. `objective_facts` reads
  a field with no look at visibility.
- **The model.** It follows the definitions: its bytes wait for S2, steps
  4 to 6, so that it proves `Valid`, `Kept` and `Filled` as the one
  definition the checker and the kernel read.
