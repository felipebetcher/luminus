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
| S2, step 0: six changes that do not depend on each other | `std/`, `lus_core`, `lus_kernel`, `lus_backend` | S1 |
| S2, step 1: `layout` | `std/`, `lus_core`, `lus_kernel`, `lus_backend`, `lang.md` | nothing |
| S2, steps 2 to 6, in their order | `std/`, `lus_core`, `lus_decide`, `lus_kernel`, `lang.md` | step 1; each after the one before |

### 2. Complete

| Piece | Where | After |
|---|---|---|
| E1 | `lus_elab` | S1 there, the text |
| M3, then M1: with them, E2 | `lus_elab` | S4 of the search (one channel for a move), the text |
| M5, then E3. M4 with "a `Device` cut by range" | `lus_elab` | S4 of the search; M4 after step 0 of S2 |
| E4 | `lus_elab` | the text |
| C | `lus_core` | S1 there; the items that name S2 or S3 after them |
| K | `lus_kernel` | S2 and S3 |
| B | `lus_backend` | nothing |
| X | `lus_elab`, `lus_kernel` | step 0f of S2 |
| L | `std/` | `NoMask` in C; the law of a piece after its lemma in the model |
| "Not settled" | by crate | with the group of the same crate |

Pieces in `lus_elab` change the same files, so two of them are not
written at once.

### 3. Optimize

"Optimization, last" below, after every piece of 1 and 2.

### Where it stands

Since befd4b4: merged and green (check.sh, clang 21) are the elaborator's
E1, M1, M3, M5, E4, most of E2 and E3; S2 step 0 but 0d and 0f (`Part`,
`View`, `Write`, `Region`, `Heap` are data, `Lex` is a term); `NoMask` and
part of C, K and L; the backend's M6 for `[e; n]` written into a cell and
the library items of "Not language"; the model at 168 of 170 assumed
externs with a lemma of the same statement, `prophecy.new` and
`freeze_bytes` among them. Since d534847 also S2 step 0 whole: `retype`
(0d) with `Le(size(U), size(T))`; a list given for an array carries its
length proof, the erased form `Sized` (0f), and the kernel reads no length;
a decided hole is checked once over its own binders (lang.md 3); about 970
kernel lines and 31 externs went; `start` of `threads.lus` owes `NoMask`.
Open, each with its session: S2 steps 1 to 6 (steps 1 to 4 are written and
wait for their merge; the pilot on `Filled` said go: kernel +1.1%, all
+1.4%, kernel -675/+319 lines), M4, the rest of C, K, X, E, and `as_value` and
`as_uninit` in the model. Each group's own list below is older than this
paragraph where they disagree.

Since 60fd45b: S3, the batch of the backend (B but for the layout with
no tag, the backend's lines of S4 and of "Not settled", the generator
and the differential test over it) and 170 of 174 assumed externs proved
in the model are in, and `check.sh` passes (17 ignored). The tests that
build need clang 21: on another, set `LUS_CLANG`. The hot loop of
`binary_search.lus` is 11 or 12 instructions a turn on x86-64 and 9 on
arm64. `lus check` on `std` and `examples` reports nothing, in 42 s on a
machine of four cores, 36 s of it in "types and holes".


On `classes` at 42242dcd, with clang 21: S1 is done but for what its
section lists, and the text is written. The full gate passed at d8b6ce71
(5425 tests, 23 ignored, 24 minutes). One agent at a time works in the
main worktree: the machine runs one build, and a worktree of its own costs
a cold build and its disk. Each piece runs the tests of what it changed;
the full gate runs when a part of the order closes. A new test is short.

## Decided here, and written

Ten questions the findings left open were settled from the text, the code
and the model, and are in `lang.md` and `rationale.md` with every item that
was decided and not stated (2a793ce5 and the two commits before it). What
of them is code is in the groups below: decision 10 in E1, 9 in E2, 2 and
4 in C, 4 and 6 in K and B, 1, 4, 5 and 8 in L. The owner may change any
of them; none waits.

Found while writing them, each now an item of its group: nothing has a
code for a call of `main` (E4); the kernel lets only an `Access` and an
`Alloc` out of a cut below part 1, where 2.10 and 3.7 name five (K); the
core's layout reads neither `Thread` nor a function type, which the
backend gives one word each (C); `rir.rs` says `CType::ConstPtr` is the C
prototype of a `Ref T`, where `lang.md` 5 says `T *` (B).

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
- **2.15, 4.6.** The example of 2.15 for an address loaded from a table
  is LUS4018 at `at.deref`: the address read from `entry[index]` is not
  found to be `found.at`, whose `Frozen` is in scope, though `found.same`
  and the content of `bounds` say so. `bound_frozen` itself passes.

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

- **4.6, the table of facts.** The checker states `offset_of_offset` and
  `cell_of_offset` where it cuts, and never `offset_whole`, which the
  table of `lang.md` names (`moves.rs`). Read.

## E4. `lus_elab`: declarations and patterns

- **2.9.** `passes::in_scope` walks core terms by hand and does not enter
  an array, a list, a `const` or a form, so a name inside one is not
  found there. Read.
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
  No code of section 8 says it: a row and a constant of `codes.rs` come
  with it.
- **8.** No failing case expects LUS9002 (`elab_fail.rs:155`, ignored).

## C. `lus_core`

- **1.2, 2.8.** "May not end" reads the default of a binder in
  `closed.rs` and not in `ends.rs`, so the two answer differently on a
  default that mentions a function that may not end. One rule, from the
  text. Read.
- **3.3.** The types whose layout is known by name differ: the kernel's
  `table::table` has `array`, `str_type` and `unaligned`, the core's
  `nosize::in_table` has none of them (it reads `Unaligned(T)` by a rule
  of its own). Read. With S3 or S2, step 1.
- **5, 3.1.** The layout of the core reads neither `Thread` nor a function
  type, which are atoms of 3.1, where `lang.md` 5 and the backend give each
  one word. Read. With S2, step 1.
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

- **4.2.** `check_former_root` refuses only a `RootMask` in the types of
  a former; a static access or a `Device` mentioned there is not refused,
  where 4.2 refuses any mention outside the start of `main`. Read.
- **4.2.** The `RootMask` has to be the first binding of `main`; 4.2
  gives the three kinds of token no order. The text or the kernel.
- **2.10, 3.7.** A cut below part 1 lets out only an `Access` and an
  `Alloc` (`forms.rs`, `cutting`), where the text names an `Access`, an
  `Alloc`, a `Device`, a `Stake` and a `Seen`. Read, not tried.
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

- **5, 3.3.** After S2, step 1: a type of several constructors that needs
  no tag has one: `Pick` above is passed as `(i1, i64, i64)` (decision 6).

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
  Section 6 of `lang.md` lists it already.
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

Done but for what is listed here: the old operators, `Term::U64` and
`u64_type`, the dead code of every crate and `check_named` are gone
(8ab4188a to 42242dcd), and `nat` is read only as `std/` declares it. Kept on purpose: the reading mode of the kernel
(`Kernel.readings`, `arith::read`), through which about 57 sites of its
tests read their evidence, looked at again with S2; `lib::former_mentions`
and two methods of the kernel's cache, read by tests that measure;
`array_eq`, which `cast_cells` reads; `offset_whole` comes back with its
mechanism (E3).

- The field `nat_of_u64` of `Builtins` is the `nat` of every unsigned
  width now; its name is the old one.
- `a_const_in_runtime_code.holes` still names `lt_u64`: its case is
  refused at `const { 4000 + 96 }` until E1 gives the operands of `+` the
  expected type.
- A `u64` literal's type prints as `Integer(Unsigned, W64)` in the dumps,
  as other widths do; a name for a type where one is in scope is for the
  printer.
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

Done (e46d79b): one walk in each checker, written apart, and one rule
for a type that holds itself, compared by its parameters.

### S4. One mechanism where copies stand

No change of the language. In each crate, in this order.

- **The backend** is done (b45aa4fc to 76fda623): one walk of a body, the
  operands of a row as the binders in the program (rows that lower alike
  share one), one walk over a type for its leaves, layout and facts, and
  an erased binder as a variant. The IR did not change. The plan and the
  emission of a call of an extern stay two: the plan declares what the
  call needs before its arguments are lowered. No source program reaches
  LUS6008, so it has no test end to end.
- **The kernel** is done (8202514f to 5246de31): what `main` holds is one
  rule over three kinds of token (`held.rs`); `nat_op`, `int_op` and
  `int_sub` are read through their bodies; `marks` and `atomic` share how
  they open a branch and read a type; the cut and the mend of a `Device`
  are those of an `Access`; one walk over the terms of a former, one depth
  guard. Nothing it accepts or refuses changed on the tests. Left: the
  type of the name a `Fix` calls itself by is still built by hand in
  `typing.rs` and `class.rs`.
- **The core** is done (9cb80c4c to 4970c5a3): `children.rs` gives the
  children of a term with their binders, and 14 walks read it; one
  closure over a group for the four tables a body grows; one reading of a
  function type (`check/function_type.rs`); the externs that compute are
  `Builtins::computed`; `nat_op`, `int_op` and `int_sub` are read through
  their bodies. A name of the library that is missing is found by a test
  that reads `std/` (d8b6ce71); a run with a part of the library, as the
  fixtures have, stays legal.
- **The search of the elaborator** is done (99d32048 to f636d278): the
  cut, the mend and the pieces of a `Device` are those of an `Access`;
  one table splits and joins every token by part, `Halve` a `Split`;
  "open" and "forget" are kinds of a move. Left: the names of the facts
  for messages (`Fact::name`, `PairFact::name`) and `memory::gives_back`
  are written as strings the table of the library has; the access mend
  has now the limit of 64 nested mends the `Device` mend had.
- **The front of the elaborator** is done (43c882ce to 3baacae0): the
  names a pattern binds and one walk over the syntax with its scopes
  (`lus_syntax/src/scope.rs`), one Tarjan (`lus_core/src/components.rs`),
  `as` bound in one place, one table of what is bound in front of a
  statement, the states of a loop in one loop. Every operator but `<` and
  `==` that is the whole value of a binding takes its name (2.12). Left:
  whether
  `matching.rs` `as_on_as` is reachable; a label now hides only the body
  in `function.rs` `mentions`, as 2.2 says.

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
- **M7. One table of the names of the library** is in (d8b6ce71):
  `lus_core/src/library.rs`, 270 names under the root `std`, which the
  elaborator fills `Builtins` from and the backend reads by id. Left: the
  200 fields of `Builtins` could be a lookup by `Known`.

## Optimization, last

By the owner's decision (2026-10-19): the check is made fast in this
round by the right algorithms, data structures and patterns, the ones
established projects and papers use (constant-cost checkpoints as rustc's
undo logs, a context translated once for many queries, the quick check
before reduction of Lean's and Coq's conversion). A fast path for chosen
cases is never written. The items below that are of that second kind wait.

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

## Found by the differential generator

Each repro is a whole file, checked with `lus check --root std=std`; each
is due to pass. Sent to the group of its crate.

- E: a guarded `+` on a local bound to a `match` whose branch holds an
  exact operator gets the fact of the test where the proof of `+` is due
  (LUS2001); the measure of a loop with `mul_wrap` and an exit on `==`
  (LUS9003, "pinned its unknown to too many values"); a loop bound to a
  local and used after it (LUS7001); `Filled(items)` after the loop of
  `table.lus` gives no `Full` of a cell (LUS4005); `move_out` of a heap
  cell after a write cannot infer `full` (LUS2002).
- C, K: a signed wrapping operation by a literal above about 5,000, or
  any signed `mul_wrap`, then any hole, is LUS9002; a signed operation on
  the value of `convert_wrap`, or a signed `mul_wrap` then a read at an
  index, is LUS7001, the two readings of the hole differing; a `match` on
  the result of a call with arguments the checker half knows runs the
  callee (LUS9002); a `*` field of the result of a tracked function is
  accepted and refused only by the backend (LUS9003).

## Not language, not structure

- **Tests.** `mutants::every_mutant..` and the corpus test of
  `lus_cli/tests/kernel.rs` wait for the corpus: `const { 4000 + 96 }` in
  `holes/ok` (E1) and the ladder writing a literal where a `Nat` is due.
  Two of `lus_kernel/tests/source.rs` need terms built by hand.
- **Messages.** LUS4001 on a tracked binder that is never used points at
  the `{` of the body, not at its type, where the type is `Access(at,
  value)` of `std/` (its `part` has a default):
  `elab_static/a_function_that_is_not_main_does_not_leave_the_access`.
  The LUS3001 of a division by a variable prints `Empty`
  and not `NotZero(b)`. A closed goal over `size` that fails has no
  counterexample. LUS4022 on a `Device` says "the access to". The LUS9001
  of a large array says "cannot check". A side of a split by case that fails is
  LUS4005.
- **The library.** `lend` of `vec.lus` takes `flat`. No example uses
  `device.lus`, `eq_ref` or the `seq_*` instructions. `Int` has no lemma,
  and `int_inj` is over a signed type only. `Fits` is two names. Three
  examples abort where `spawn` gives the state back. `ghost.lus` has only
  `Variable`.
- **Others.** `objective_facts` reads
  a field with no look at visibility.
- **The model.** It follows the definitions: its bytes wait for S2, steps
  4 to 6, so that it proves `Valid`, `Kept` and `Filled` as the one
  definition the checker and the kernel read.
