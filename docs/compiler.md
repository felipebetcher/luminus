# The Luminus compiler

This file says what the compiler is: the decisions behind it, its pipeline,
its core, its checker, its kernel and its backend. `lang.md` is the source of
truth for the language. When the two disagree, `lang.md` wins and this file
is fixed.

The compiler is written in Rust, in `compiler/`. The command is `lus`.

## 1. Decisions

| Decision | Reason |
|---|---|
| The backend prints LLVM IR as text and calls `clang` to optimize, assemble and link | No build dependency on LLVM. The `.ll` file can be read, which serves "what you read is what runs". Parity with C is a diff against what `clang` makes of the C file. Inlining, SROA and vectorization are bought, not rebuilt. Rejected: C, which has no guaranteed tail call, and `lang.md` 5 needs one for every recursion cycle; Cranelift, which has no place for `nuw` or `inbounds` and no vectorizer, so the proofs would buy nothing. |
| The elaborator emits a fully explicit core, and a second checker, the kernel, reads it again | Every implicit argument, cast, written class, hypothesis of a branch and twin is in the core term. Usage, positivity, termination, lends and contents are checked on the core, not on the surface. So a checker that infers nothing can check the same terms (section 6). |
| Explicit phases, no query engine | No macros and no instance search, and an import is a path: a file is parsed alone, and a definition is elaborated once, in order. A query engine pays off for an editor, not for a batch compiler. |
| No SMT solver | `lang.md` 3.1 promises a proof or a counterexample. Z3 is unstable on 2.6% to 5% of queries (Mariposa). A writer cannot tell a wrong proof from a solver that blinked. |
| A search is not trusted; what it finds is checked | The arithmetic search gives a certificate, the equality search a term, the steps on contents a chain of lemmas of the prelude. The search is thousands of lines and the checker of certificates is a page. The searches are a crate of their own, `lus_decide`. |
| The arithmetic search is the Omega test with both shadows | `lang.md` 3.1 promises two outcomes, with atoms that have no upper bound, such as `length(items)`. Omega is complete there. Rejected: branch and bound over simplex, which needs a bound on every atom to end; Lean's `omega`, which leaves the shadows out and may fail on a true goal. The certificate does not name the search, so the search can be replaced. |
| The checker knows the library by name | `Nat`, `Eq`, `Ptr`, `Content` and the rest are definitions of `std/`. The signature notes each one when the library defines it, and a rule whose name is not set does not fire. |
| Same input, same output | A hash map is for lookup only and is never iterated. Every limit is a count of steps, never a time. Diagnostics are ordered by module and position. |
| Targets: macOS arm64 and Linux x86-64 | One of each instruction set and of each C ABI. `musttail` works on both. A build for the other target stops at the object file. |
| Crates from outside: `num-bigint`, and `serde_json` in tests | The snapshot helper, the two outputs of a diagnostic and the argument parser are each a page, which is less than the cost of a dependency whose interface moves. No parser generator, no SMT binding, no e-graph library. |

## 2. Pipeline

```
source files
  -> lex + parse           per file, never fails: a tree and its errors
  -> module graph          roots, the paths that reach a file, no cycle,
                           an order
  -> top-level names       items, names bound from modules, pub
  -> elaborate             surface -> core, one definition at a time, in
                           order. At the end of each one: const, the
                           equations that wait, casts (3.4), measures (2.14),
                           holes (3.1 to 3.3), classes, keys, closed
                           computations (2.15), then the structural check of
                           recursion, which may send the definition back
                           for a fuel. Universe levels once, at the end
  -> passes over the core  positivity, recursion, what may not end, usage
                           with erasure and lends, contents
  -> kernel                on a run with no error (section 6)
  ----------------------------------------------------- `lus check` stops here
  -> lower                 one walk from `main`. Erasure, instances and
                           layout are judgments the walk asks, not passes
  -> runtime IR            facts settled over the whole program, verified
  -> LLVM IR text -> clang optimize, assemble, link
```

A program has three forms and no more: the AST, which is flat, with 32-bit
ids and spans; the core (section 3); the runtime IR (section 7).

A module is a value the resolver knows. A name bound to a module binds
nothing in the core, so the core and the backend see no module.

A definition that fails keeps its declared type and no body, so what
mentions it is still checked. The work of a command runs on one thread with
a stack of 1 GiB, since evaluation recurses to the depth limit.

## 3. The core

**Terms** live in a store and name each other by id. A `Term` is 16 bytes,
which a test asserts; larger nodes keep their parts aside. Terms are not
hash-consed. Functions, calls and tuples are n-ary, and a call carries
every argument. Each term has an origin number. `lus_core` knows no span and
no file: the elaborator maps an origin to a place.

**Values.** Evaluation is normalization by evaluation: de Bruijn indices in
terms, levels and closures in values. A call of a definition is glued: the
value keeps the call as written and its unfolding. Errors print the first,
conversion uses the second.

**Conversion** is one traversal, and it is unification too: the elaborator
passes a handler that solves unknowns. Two calls of one definition are
compared by their arguments first and unfolded only when that fails, so
there is at most one speculative attempt on a path (smalltt). Level
equalities found on the way reach the level graph only when the whole
comparison says equal. Two binders convert when their types, their written
marks, `implicit` and `key` agree; names, roles, defaults and twins are not
compared. Two sorts convert by level alone: `X: c Type` is membership by
class.

**Classes.** A binder carries what is written, `0 T` or `1 T`, and no
computed mark. Every pass that counts asks the class of the type where the
binder is used. The class of a type former is a formula over the classes of
its arguments, kept in the signature, and not kept when it read something
that may still change.

**The hypotheses of a branch** are erased binders after its fields: the
`Eq` between the scrutinee and the constructor, and, where index
unification stopped at an open equation, that equation and every later one.
Rejected: passing them as arguments of a lambda, which turns a branch that
runs into a function that captures.

**Recursion.** A local function and a `loop` are one term, a `Fix`. An
`unbounded` loop is opaque to conversion. A fuel the checker makes for a
`loop` is one more state. For a `function` it is an inner `Fix` that takes
the fuel, entered with `wf_nat`, so a caller sees the declared parameters
only.

**A decided hole** is a term with a closed goal, the hypotheses it read and
its evidence. A hole that stood under locals has the function type over
them as its goal and is applied to them. An unknown is such a closed
function too.

**`const e`** keeps the term written and its value form. Evaluation,
conversion and the backend read the value form; the term is kept so that
the kernel computes it again. A strict evaluator runs it: an argument is a
value before the call, a tail call is an iteration, what is erased is not
run.

## 4. Memory in the core

**Twins.** The content of a cell that memory can change is an erased twin
in the core. The cell behind a `Ptr` parameter, the cell of a lend and every
array have one. A cell further in, behind a pointer held in a cell or in a
field, has one only where a fact states its content. A cell no twin speaks
of is full, of a value no fact knows. Static memory has no twin: its content
is never known. A lend of a token has one, and so has a lend of a content of
unknown size, so that a generic writer keeps its facts and an instance fits
its generic type. A twin is a hidden erased binder or binding of type
`Content(T)`, or `List(Content(T))` for an array, that records which place
it is the content of. The program cannot name it: `p.deref` in an erased
position is the twin. A local record or scalar has no twin.

**Full on entry.** When no fact of the parameters states the content of a
parameter's cell, a hidden `v` and `Eq(twin, .Init(v))` follow its twin, or
`vs` and `Eq(twin, contents(vs))` for an array. A value stands as `.Init(v)`
where a content is asked, and a list as `contents(items)`: the elaborator
inserts both, and there is no subtyping.

**Every operation binds the twin again**, by an erased binding right after
the statement that runs it. A write leaves `.Init(e)`. A write to `x[j]`
leaves the array's twin with `update` at `j`. A write to a field leaves the
record with that field replaced. A read of a content of class `1` leaves
`.Uninit`. The content pass and the kernel check each binding against the
operation beside it.

**The forget.** Where a callee asks `.Uninit` of a cell whose content is of
class `*`, the elaborator binds the twin to `.Uninit` before the call, and
the fact holds by `.Refl`. It is a change of the content and not an
equation: deciding `Eq(.Init(v), .Uninit)` would prove `Empty`.

**Places.** A place names a cell. It is a small structure, not a term: a
local that is a cell, a variable of type `Place`, the cell a pointer or a
lend in a place points to, a field, an index, static data, or a term of
type `Place`, which is a `match` whose branches are places. A variable that
holds a lend is a cell like any other, and `.deref` of a lend is the place
its type names. The core finds that place by the value of the lend, and the
kernel by its type.

**Lends.** `Ref e` and `Mut e` are the element type and a place. When `e`
is a type, the place is a hidden erased binder of type `Place` in front of
the parameter, one for each occurrence, found at the call by unification;
in a binding it is an unknown the value solves. `Ref Const T` is a reader
of the static place.

**Allocations.** Where a `Ptr` type carries a fourth argument, of type
`Place`, the lend pass and the kernel read it as the allocation the pointer
came from: the cell behind the pointer is rooted there, whatever path
reaches the pointer.

**Writers.** A parameter `m: Mut e -> U` has an out twin, `m_out`, a hidden
erased field at the head of the result. The result of a function with
writers is the tuple of the out twins and of its value, the value last, and
`m.deref` in the result type is `m_out`. When no fact of the result states
it, the cell is full on exit: a hidden `v: 0 U` and `Eq(m_out, .Init(v))`
follow the out twin. A result that states the content needs no rule of its
own. A call with writers is bound in front of its statement, and the
caller's twin of each cell it lent is bound again from the out twin.

**A write to a local** is a rebinding: `mut x = e;` binds a new core
variable, and the name stands for it from there on. A local record written
by field is kept as its fields, one variable for each written path, until
it is used whole: the constructor is then built from the fields as they
are. Only a path that goes through a pointer or a lend, or into an array,
is a write to memory.

**How a change leaves a block, a `match` or a loop.** The core has no term
for a value with no fact, and none is added. A block that changes locals or
twins from outside it has as its value the tuple of its own value and of
each of those as it leaves them, the twins as erased fields. The statement
binds the tuple once and each name from its fields. A `match` is the same,
with one tuple for each branch. A loop carries each outer local and twin
its body changes as a hidden state, a runtime one for a local and an erased
one for a twin, and its exits give them beside its value. The tuple of a
loop is bound opaque, so no fact reaches past a loop that a state does not
carry.

**A cell full at every turn** is carried through a loop as the value it
holds: an erased state of type `T` that is the twin of the cell stands for
the content `.Init` of itself. An array keeps its twin, since its cells are
full one by one.

**Twins by index.** A twin keyed by `x[i]` stands beside a twin keyed by
`x[j]` only where the two indices are decided apart: two closed numbers
that differ, or a proof of `Not(Eq(Nat, nat(i), nat(j)))` in scope.
Otherwise the two may be one cell, and the elaborator first binds the twin
of the whole array again, which ends every twin under it. The kernel
refuses a twin by index made any other way.

## 5. The checker

**Elaboration** is bidirectional. Equations that pattern unification cannot
solve wait and are tried again after every solution.

**The end of a definition** runs in the order of section 2. The equations
that wait and the extra step of `lang.md` 2.3 come before the casts, since
they tell a cast whether its two types are known. Measures come before the
other holes, since a candidate is judged by the decrease holes of its
recursion alone.

**Termination.** The structural check runs on what elaboration made. Each
recursion it refuses is given a fuel, and the definition is elaborated
again from a checkpoint of the whole state: terms, unknowns, levels, holes.
The measure is an unknown of the definition. Each candidate of `lang.md`
2.14 is given to it in turn and taken back when a decrease fails.

**A hole** reads its hypotheses where the `_` is written and is decided at
the end of the definition, when that scope is gone. So the hypotheses are
kept with the hole, written under the binders of its unknown.

**Arithmetic (3.1).** The translation from a goal and its hypotheses to a
problem is trusted and lives in `lus_core`. Every step of it is exact or
weaker than the truth: a term it does not interpret is an unknown number,
and a hypothesis it cannot read is dropped. That can lose a proof and never
makes one up. The search is in `lus_decide`. An equality with no
coefficient of one goes by Pugh's `mod hat` step; without it the search has
a third answer. The search has a budget of work, and past it the answer is
a fault of the compiler, never a verdict. Every certificate is run through
the checker before it leaves the search, and every counterexample is
evaluated against the problem.

**The certificate** is the tree of steps of `lang.md` 3.1. A step names a
fact of the problem, the `x >= 0` of an unknown, or a fact derived above it
on its branch, each by number. So the order in which the translation
numbers facts and unknowns is part of the format, and the kernel's own
translation numbers them the same way.

**Equality (3.2).** The closure works over a table of its own, with a proof
forest (Nieuwenhuis and Oliveras). Each call is curried into one-argument
steps, and each step says whether congruence may be taken there. Leaves are
told apart by conversion. What comes out is a term the core types like any
other.

**Contents (3.1).** The steps on `content_at` and `length` are a rewriting
layer between 3.1 and 3.2, in `lus_decide`. A split on an index that 3.1
does not decide is an erased `match` on `eq_nat` of the prelude.

**`NoSize` (3.3)** leaves no evidence: the judgment is a walk over the
type, and whoever checks the hole walks it again.

**The passes** read core terms, change none, and answer with data. They
run a module at a time, over groups: a group is a cycle of forward
declarations, and groups run callees first. Positivity runs over the groups
of type formers. Then, for each group of definitions: recursion, the table
of what may not end, usage with erasure, which walks the lends of each body
too, and contents. Typing in the passes finds the type of a position and
compares none: the elaborator compared, and the kernel compares again. The
passes leave three tables for the kernel and the backend: which definitions
are erased, which may not end, and which parameters of each type former are
positive.

**Limits.** A limit is an answer of the compiler, not a verdict on the
program.

| Limit | Value |
|---|---|
| depth of evaluation, conversion and a certificate | 10,000 |
| steps of one `const` | 10,000,000 |
| splits on an undecided index in one content | 8 |
| instances of one recursion cycle in a chain | 256 |
| nesting in the parser | 256 |

## 6. The kernel

The kernel, `lus_kernel`, is a second checker over the core. It is given
the terms, the signature, the three tables of the passes and the
definitions in the order they were elaborated. It infers nothing and adds
no term. It answers yes, or at most one refusal for each definition: the
term it stopped at, the definition, and which rule. A limit of depth or
steps is a refusal too: a program the kernel cannot finish is not one it
said yes to.

What it checks, in this order for each definition:

1. Typing, one rule for each kind of term. With it: the branches of every
   `match` are exactly the constructors that fit, with exactly the
   hypotheses they owe; the evidence of every decided hole proves its goal
   where the hole stands; every `const` computes to its value form; every
   written class fits its type.
2. Positivity, and the table of positive parameters.
3. Recursion, and the table of what may not end.
4. The uses of every binder against the class of its type, and the table
   of what is erased.
5. Lends.
6. Contents: every twin is what the operation beside it prescribes, and
   every read, write and death of a cell finds the content it needs.

Typing runs over every definition before the rest, since the rules of
recursion of a cycle read what typing learned in the branches of each
member. Universe levels are checked once, at the end, on a graph the
kernel builds itself.

**Why a second checker and not a proof.** A proof of the checker is out of
reach. A second implementation that shares no code with the first catches
the bugs that matter: a wrong inference rule, a cache that lies, a stored
fact that went stale. nanoda is such a second kernel for Lean.

**It shares no code.** The kernel reads `lus_core` as data: ids, terms,
the store, the signature, the tables, the certificate format. It has its
own values, evaluation, conversion, strict evaluator, levels, classes,
index unification, translation of arithmetic, checker of certificates and
size judgment. Its values are simpler than the checker's: no glued forms,
no unknowns, and a stuck `match` is an elimination in a spine.

**It is written without reading the passes of `lus_core` it mirrors.** The
kernel is written from `lang.md`. Two implementations of one rule agree by
accident only when both are right, and that holds only while the second is
not a copy of the first.

**Caches are inference rules.** The kernel has two: the weak head normal
form of a term in an environment, for the check of one definition, and the
class formula of a type former, which reads the signature only. It has no
cache of conversion, which could close a relation that is not transitive.
One outermost evaluation or conversion takes at most 1,000,000 steps.

**Where it runs.** `lus check` runs it after the passes, only on a run
with no other error (`lang.md` 8), and then on every definition.
`lus build` and `lus run` compile only what it accepted. No flag skips it.
A refusal is LUS7001, and its message says the compiler is wrong, not the
program.

**What it does not check.** The translation from the source to the core:
parsing, names, and what the elaborator makes of a form. The backend. And
an `unbounded` loop is taken as such.

## 7. The backend

`lus_backend` reads the core through the checker's own evaluation and
conversion.

**Lowering** is one walk from `main` outwards, with no IR in between. An
instance of a definition is lowered once. It is keyed by its `Type`
arguments, its families and its keys, with every variable of the caller
folded into one placeholder, and every place too. A call closed over the
keys is computed at the instance by the strict evaluator.

**The runtime IR** is what is left when everything erased is gone: first
order, monomorphic, SSA with block parameters. A record is its leaves, and
a leaf is a word, an address, a code address or a variant, so a field
path, taking a record apart and putting it back are nothing. Struct
layouts exist for memory alone. A `loop` is a block with parameters. A
lambda is a function of its own, and a function value is one code address.
The IR has a text form that reads back as itself, so a test writes a
program with no checker. A verifier runs on every program before it is
emitted, and an interpreter runs one in tests.

**Proven facts** become flags of the runtime IR and then LLVM flags and
attributes. Each is only as true as the checker, so `--no-attributes`
turns every one off at once, and the tests build and run each program both
ways. A difference in behaviour is a bug of the checker.

| Fact | Source | LLVM |
|---|---|---|
| `a + b` fits | the proof `add_u64` and `succ_u64` take | `add nuw` |
| `b <= a` | the proof `sub_u64` takes | `sub nuw` |
| an index is in bounds | the proof a path owes (2.10) | `getelementptr inbounds`, no check |
| a field path through an address | 2.10 | `getelementptr inbounds` |
| a constructor a proof ruled out | 2.6 | no arm in the `switch`; `unreachable` |
| a `Ptr`, a `Ref` or a `Mut` in a parameter, at any depth of a record | section 4 | `nonnull` |
| a `Ref` parameter whose cells the body reaches through it alone | section 5 | `noalias` |
| the same, and nothing writes through it | section 5 | `readonly` |
| the same, with an access at the parameter itself and a cell of a closed layout | section 5 | `dereferenceable(n)` |
| the cell of a binder given back in place | section 5 | `dereferenceable(n)` |
| a definition that ends, and calls only functions that end | 2.8 and the calls of the runtime IR | `mustprogress willreturn` |
| no uninitialized value exists | the language | `noundef` on every parameter and result |
| no unwinding | 2.1 | `nounwind` |
| a tail call in a recursion cycle | section 5 | `musttail`, between `tailcc` functions |

Under `--no-attributes` the first four rows are dropped, the fifth traps,
and the next six are not written. The last three are not facts of a proof
and stay.

- **`noalias`, `readonly` and `dereferenceable` come from the body.**
  `lus_core::check::alias` walks the core of a function once for each
  `Ref` binder and follows the accesses of that binder (`lang.md` 5). The
  backend asks it when it declares the function of an instance, and writes
  nothing where it is silent. Nothing is read off the signature: LLVM's
  `noalias` follows where a pointer came from, and the right to a cell
  follows the token.
- **`willreturn` needs the whole program.** `lang.md` 2.8 counts a loop
  that may not end against the caller that mentions it. So a function
  stays total only when everything it calls is total, and it calls nothing
  through a code address and never `exit`.
- **Facts are written on the definition of a function**, never at a call:
  every function but `main` is `internal`, so LLVM reads the callee.

Rules of the emitter:

- **An address is a byte `getelementptr`** over offsets the compiler
  computes, and never a `ptrtoint`. The layout is checked against `clang`.
  With typed structs LLVM's own layout would be a second source that has
  to agree with it.
- **A variant with fields is a list of SSA scalars**, its tag and then its
  slots, and never an `alloca`: the address of one's own `alloca` must not
  reach a `musttail` callee, and a variant is what a loop state in a cycle
  carries.
- **A variant moves to and from memory with no branch** when no
  constructor holds a variant with fields and no payload offset holds two
  LLVM types. Every payload load is frozen, since the bytes of a
  constructor that is not live may never have been written. LLVM may not
  speculate a load or a store, so only the emitter can drop the branch.
  A tag that is read is frozen too.
- **A function of a cycle with more than three result scalars** writes
  its results through an address it is given and passes it along:
  `musttail` refuses a call whose result LLVM returns through memory of
  its own, and three is what holds on both targets.
- **The C ABI** of a struct that crosses to C is the compiler's job in
  LLVM. Its answers are compared with what `clang` declares for the same C
  prototype, on both targets. A result that comes back from C is frozen
  and is never `noundef`.
- **LLVM 21 is the one supported version.** Textual IR is not stable
  across versions, and the range is widened only by running the tests on
  the new one.

## 8. Crates and tests

There is one crate for each trust level, and the dependencies say who may
know what. `lus_core` depends on no other crate here. `lus_decide`, the
searches, `lus_kernel` and `lus_backend` depend on `lus_core` only. Only
`lus_elab` and `lus_cli` know spans and names: the core, the kernel and the
backend answer with data, and those two make the diagnostics.

`compiler/check.sh` runs format, lints and every test. Beside the snapshots
of each phase and the failing programs marked with the code they owe
(`//~ ERROR LUS3001`), the tests that guard a decision of this file are:

- **The library is the corpus.** Every file of `std/` and `examples/` has
  a snapshot of its core and of what `lus check` says of it.
- **Robustness.** Every file of the repository is cut at every token
  boundary and each prefix is parsed. Nothing may panic.
- **The searches against a slow answer.** 5,000 small arithmetic problems
  from a fixed seed against a search over small numbers, and the closure
  against one computed the slow way.
- **Erasure does not change what runs.** Generated programs from a fixed
  seed are run by an interpreter of the runtime IR, with every fact
  checked where it is used, and compared with evaluation of the core. The
  known ways erasure goes wrong each have a test: an unknown in a runtime
  position solved with an erased variable, a function whose parameters
  are all erased called early, and a runtime `match` on an erased value
  outside rule 5 of 1.3.
- **The kernel against the checker**, on the same core terms: every
  difference is written down with the rule that settles it. And mutants:
  one small change to the core or to a table of each checked program,
  which the kernel has to refuse when it breaks a rule. The kernel's
  failing cases are core terms built by hand, since no source text gives
  a wrong core.

A missing `clang` fails a test and never skips it.

Three measures define good:

- **Parity with C.** The hot loop of `examples/binary_search.lus` against
  the one of `examples/binary_search.c`, in the assembly `clang -O2` makes
  of each, on both targets. `lus build --emit-ir` writes the IR, and the
  word `internal` is dropped from the function so that it is not folded
  into `main`. The hot loop is the label a backward branch goes to, up to
  that branch. The Luminus loop passes when it has no call and no trap, no
  instruction of a class the C loop has none of, the same number of loads,
  and at most as many instructions. An instruction count is a verdict a
  reader checks by eye in the two cut files kept beside the test.
- **`lus check` over `std/` and `examples/` takes under a second**, the
  kernel included, in a release build. `--timings` prints each phase.
- **The step limit of a `const`**, 10,000,000 steps (LUS9005): a proof
  that a computation ends says nothing of how long it takes.

## 9. Open

- **The measure the checker finds.** Whether the candidates should include
  `Lex` pairs. And which counterexample to print when several candidates
  fail: today LUS5005 lists every candidate with the first decrease that
  failed under it.
- **The two rules of `lang.md` 2.3 on a runtime unknown.** A `_` in a
  runtime position is an error, but the rules still have unknowns to apply
  to. Every runtime binder of a call takes an unknown that stands for its
  argument until the argument is checked, and the unknown of a `_` given
  to such a binder is what the error shows as "write `head` here". The
  unifier keeps both rules for them. Open: whether any accepted program
  would change without them, since each such unknown ends as the argument
  written or as an error.
- **3.2 has no filter on hypotheses.** 3.1 sets aside the hypotheses that
  share no atom with the goal. The closure of 3.2 takes every `Eq` in
  scope, the `Eq` of every enclosing branch among them.
- **A file under no root.** Whether `lus check FILE` should name a root by
  default.
- **A prelude name also bound from a module** (`lang.md` 2.9). Two test
  programs hold it. The one for a name bound to a module would fail under
  the other reading. The one for a name a pattern takes from a module
  would not: both definitions are `Type`, so it passes whichever one the
  name reaches.

## 10. References

Those of `lang.md` 7, and:

- Kovács, smalltt: glued evaluation, and the bound on speculative
  conversion. https://github.com/AndrasKovacs/smalltt
- Zhou et al., *Mariposa: Measuring SMT Instability*, FMCAD 2023.
- nanoda_lib, a second kernel for Lean, in Rust; Carneiro, *Lean4Lean*,
  2024, which proves one.
- Kladov, *Against Query Based Compilers*, 2026.
