# What of the language is left

What `lang.md` states and the compiler does not do yet, by group. Each
group is one agent, which closes its items one by one with a green commit
each. An item goes from this file when it is closed.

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

The checker and the kernel are kept as simple as they can be: the least
code special to a case that still covers every case. Code special to a
case that the general code already covers is an optimization, and it comes
after every feature works. So nothing is written on code that is to be
replaced: what replaces it comes first.

1. **Simplify.** "Structure, first" below: what is deleted or made
   general before a feature is written on it.
2. **Complete.** "The text", then the groups. An item that stands on code
   of step 1 waits for it and says so; the others start at once. At most
   two agents at once, on two crates. E1, E2 and E4 stand on nothing of
   step 1 and run one after the other in `lus_elab` while step 1 runs in
   the kernel and the core. E3, X, K, B and L come after the part of step
   1 each names.
3. **Optimize.** "Optimization, last" below.

"Not settled" is tried by the agent of its crate, with its group.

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
  `k: const u64 = ff(a = 3);`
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
- **3.1.** The limit of 24 atoms compared drops hypotheses with a note,
  so a goal that holds can be refused with a counterexample. It is
  LUS9006, or no limit (`holes.rs:2857`, read).
- **3.1.** The goal of a hole binds every local of its site: N reads of a
  local array, one a statement, take 0.3 s at 20, 1.3 s at 40, 11.6 s at
  80, and are LUS9002 at 160. It is here and not under speed because it
  ends in a refusal.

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
- **2.15.** `mul` of large closed numbers under `const` is LUS9002:
  `big: u64 = 4294967295; p: u64 = const { big * 4294967295 };`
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
- **2.10.** A local `Array(u64, 100000)` bound to a repeat is LUS7001,
  "the kernel reached one of its limits", on a program the checker
  accepts.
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
- **5.** `[e; n]` of more than 4096 leaves bound to a local is LUS9001
  (`lower/body/memory.rs:396`), where it is a loop of `n` stores:
  `big: Array(u64, 5000) = [3; 5000];`
- **5.** An `Array(u64, 5000)` taken by value is LUS9002, reported twice.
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
each. Most speak of the inside of a pass and have no source repro. The
agent of the crate tries them with its group, and each becomes an item
above, a test, or nothing. Lines are of `findings.md` at `6c1d1587`.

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

## Structure, first

What is deleted or made general before a feature is written on it. None
of it changes what a program means.

- **S1. What is left of the old language goes.** `add_u64` and its kin in
  `hoist.rs` and `top.rs`; `Term::U64` beside `Term::Integer`, and the two
  families of operations at 64 bits in the backend; `Builtins::ptr`, set
  by backend tests; `lus_elab/tests/memory_lib/` with its own `memory.lus`
  and `machine.lus`; `PiClass::Runs`, `Stuck::Cell` and
  `CheckCode::NotBuiltYet`, made by nothing; `Ref`, `Mut`, `Const` in the
  lexer; `check_named` in the kernel; `cell_ty`, `full_cell`, `FreeArray`,
  `ERASED_*`. The patch on `lane/memory` (the integer names out of the
  backend's table, unfinished) is part of it.
- **S2. The judgments of the kernel as definitions** (`reflection.md`,
  decided there). Step 0: `Part`, `View`, `Write`, `Region` and `Heap` are
  data; `retype`; `Lex` is a term; the length of a list given for an array
  is a hole the checker writes (0f, free to start now that the two
  readings of an array are in). Step 1: the primitive `layout`, one layout
  read by the core, the kernel and the backend; the patch on
  `lane/backend` has it unfinished. Steps 2 to 6: `Filled`, `NoSize`,
  `to_bytes`, `Valid`, `Kept`. It deletes `valid.rs` and `filled.rs` from
  the kernel, 41 externs, and the kernel's reading of the prelude's laws
  by name. Every item above on bytes, on `Valid`, on `size` or on a layout
  is written after its step, once.
- **S3. One walk over the formation of a type**, for `class`, `Splits`,
  `Objective`, `depth` and "mentions", with a table for each judgment.
  `reflection.md` 4.1 names it as the work worth doing on them. `NoMask`
  is then a table and no walk.
- **S4. The general path where only a special one is built.** `[e; n]` as
  a loop of `n` stores at any `n`, and an array of any size by value: the
  form unrolled below 4096 leaves is the optimization. The tables of the
  library keyed by root, as the checker names it.
- **S5. What the checker knows by name.** `Builtins` of `lus_core` has
  219 names of the library, about forty of them lemmas of the prelude. Not
  tried yet: which a rule of `lang.md` asks for, and which stand for a
  shortcut that a general rule covers. The same question is open for
  `lus_elab` (60,000 lines; `holes.rs`, `moves.rs` and `memory.rs` are
  15,000 of them). An audit of the two is the first task of this step,
  and its result is a list here.

## Optimization, last

After every feature works. Each adds code special to a case, for time or
for comfort.

- **Time.** The check of the library: 12 s against 1 s, almost all in
  "types and holes". The cost of a statement grows with the scope (160
  statements 1.5 s, 320 statements 5.7 s), and N reads of a local array,
  one a statement, are LUS9002 at 160. `const count_down(n = 100000)`
  takes seconds. No memo of compared pairs in the kernel's `conv.rs`. The
  patch on `lane/core` (a profile and two speedups) waits here.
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
