# The Luminus compiler: plan

This file is the plan for the first compiler. `lang.md` stays the source of
truth for the language. When the two disagree, `lang.md` wins and this file is
fixed.

The compiler is written in Rust. The command is `lus`. How it gets built, work
package by work package, is in `docs/scratchpad/compiler/`.

## 1. Decisions

| Decision | Reason |
|---|---|
| The backend prints textual LLVM IR and calls `clang` to optimize and link | No build dependency on LLVM. The `.ll` file can be read, which serves "what you read is what runs". Parity with C is a diff against `clang -S -emit-llvm` on the C file. Inlining, SROA and vectorization are bought, not rebuilt. |
| C is not the primary backend | C has no guaranteed tail call, and section 5 of `lang.md` needs one for every recursion cycle. Lean 4 names this as the limit of its C backend. |
| Cranelift is a later debug backend, not the release backend, and is not scheduled | It has no place for `noalias` or `nuw`, no vectorizer, and its inliner is off by default. The proofs would buy nothing. Nothing after the kernel is planned for now. |
| The elaborator emits a fully explicit core; an independent kernel comes after M6, and it is the last milestone planned | Every implicit, cast and mark is written in the core term. Usage, positivity and termination run on the core, not on the surface. A second type checker over the same core can then be added with no rework. |
| The checker comes first, codegen after | The risk is in the checker. Section 5 already describes the backend almost as an IR. The loop a language model runs is `lus check`. |
| Explicit phases, no query engine | No macros, no instance search, qualified imports: a file can be parsed and lowered alone. This is the property Zig uses. salsa pays off for an LSP, not for a batch compiler. |
| No SMT solver, ever | `lang.md` 3.1 says so. Z3 is unstable on 2.6% to 5% of queries (Mariposa, FMCAD 2023). The same system written twice was 4.27% unstable over undecidable queries (Komodo in Dafny) and 0.52% over a decidable fragment (Serval). A model cannot tell a wrong proof from a solver that blinked. |
| The arithmetic search is not trusted; its certificate is checked | `lang.md` 3.1. The complete search is thousands of lines and the certificate checker is a page. The checker of certificates lives in `core`, the search in `decide`. |
| The compiler lives in this repository, in `compiler/` | `lang.md`, the `.lus` files and the checker have to move together, and the library is the test corpus. |
| First targets: macOS arm64 and Linux x86-64 | One of each instruction set and of each C ABI that the first users have. `musttail` works on both. |
| Same input, same bytes out | No hash iteration order reaches output, no timeouts, no randomness, no floats. Diagnostics are ordered by source position. |

## 2. Pipeline

```
source files
  -> lex + parse                 per file, never fails: (tree, errors)
  -> module graph                roots, no cycles, topological order
  -> top-level names             definitions, modules as values, pub
  -> elaborate                   bidirectional, surface -> core, metavariables.
                                 Local names and every rewrite of lang.md 2.7,
                                 2.10, 2.12 and 2.14 happen here: they need types.
                                 The class of every type is computed here, and
                                 the content of every cell is kept here (2.10)
  -> solve holes                 3.1 arithmetic, 3.2 equality, 3.3 NoSize,
                                 3.4 casts, the measure of a recursion that is
                                 not structural
  -> core passes                 universes, positivity, termination,
                                 may-not-end, usage per path, erased inference
  -> lends                       what a live lend forbids, after usage (4.6)
  -> kernel                      a second checker over the core, only on a run
                                 with no error; infers nothing (section 3)
  ---------------------------------------------------------- `lus check` stops here
  -> erase                       drop binders of class 0 at the instance
                                 and erased definitions
  -> monomorphize + layout       Type binders and keys
  -> runtime IR                  CFG, blocks with parameters, tail-call cycles
  -> LLVM IR text -> clang       optimize, assemble, link
```

Three IRs and no more:

1. **AST.** Flat, `u32` indices, `u32` spans, struct of arrays where it helps.
2. **Core.** De Bruijn indices, interned terms. Values use de Bruijn levels and
   closures. Evaluation is normalization by evaluation with glued values: each
   value keeps a less reduced and a more reduced form. Errors print the small
   one, conversion uses the other. This is built in from the first day, since
   adding it later rewrites every `eval`, `quote` and `conv`.
3. **Runtime IR.** After erasure and monomorphization. A `loop` is a block with
   parameters. A `match` is a switch on the tag.

## 3. The checker

- **Elaboration.** Bidirectional `check` and `infer`. Higher-order pattern
  unification with a metavariable context. The extra step of 2.3 (argument by
  argument on stuck calls) runs for erased unknowns only, by one fixed
  algorithm (section 6, item 1).
- **Dependent `match`.** Index unification with injectivity, conflict, cycle,
  deletion and solution. The same procedure decides "exactly one constructor
  unifies" for rule 5 of 1.3 and "no two constructors unify" for `NoSize`.
- **`Nat` in binary.** Big integers in the evaluator, with `add`, `sub` and
  `half` as reduction rules on closed values.
- **Arithmetic (3.1).** Normalize to linear constraints over atoms, with
  `x >= 0` for every atom. Each `half` is a fresh variable with
  `2h <= n <= 2h + 1`; Xi's thesis uses this encoding on a binary search
  midpoint. Each truncated `sub` is a case split, made lazily: only when the
  goal is not decided without it, which is what Lean's `omega` does. The
  fragment is conjunctive linear integer arithmetic, which is NP-complete and
  not the doubly exponential case of full Presburger arithmetic.
  The contract is fixed by 3.1: complete, exact on integers, a counterexample
  on failure. Two engines were weighed, and the gate of M4 took the first: the
  atoms of the library have no upper bound, and only the first ends without one.
  The Omega test with dark and grey shadows is complete by itself, and its
  counterexample comes from substituting back through the elimination steps.
  `half` only brings the coefficient 2, so a grey shadow has at most one case
  for each lower bound. Lean's
  `omega` leaves the shadows out and may fail on a true goal, which 3.1 does
  not allow. The other is the simplex of Dutertre and de Moura over exact
  rationals with branch and bound, behind Omega's normalization and equality
  elimination. There the assignment is the counterexample at no cost and the
  conflict row is the certificate, but branch and bound needs a bound on
  every atom to end. All arithmetic is on big integers: ATS documents that its
  solver in machine arithmetic can return wrong answers.
  On success the procedure returns the certificate of 3.1: sums, divisions,
  case splits. The checker of certificates is in `core` and is the only
  trusted part. Rocq's `lia` is built this way: an untrusted oracle and a
  verified certificate checker. Both engines give such a certificate: a
  dark shadow that is empty is refuted by the splits of its grey shadow.
  Hypotheses that share no atom with the goal are decided apart.
- **Obligations.** Every hole the compiler creates carries a kind and a span:
  operator overflow, bounds, measure goes down, inserted cast, an implicit
  binder whose type is a goal form (2.3), a side condition of a step on
  contents (3.1). The error says which kind failed. ATS tags its constraints
  this way, and what it lacks is the counterexample.
- **Equality (3.2).** Congruence closure with a proof forest and `Explain`
  (Nieuwenhuis and Oliveras, 2005). The output is a `trans`/`sym`/`cong` term
  that the core checks. Not an e-graph library: that solves a harder problem
  and brings heuristics. A naive `explain` that rolls back the last union
  (Stevens and Ghidini, 2025) is written first and kept as a test oracle for
  the fast one.
- **Usage.** Counted on the core, per field path, with an interned
  `(variable, field*)` key. The limit of a variable is the class of its type
  at the instance, from `class_of`; nothing is inferred. Branch counts are
  joined and then compared with that class; 0 in one branch and 1 in another
  join to `*`, so an owned name fails. Austral's checker is the model and is
  about 600 lines.
- **Cells.** A cell that memory can change, the pointee of a `Ptr` at any
  depth and every array, has an erased twin in the core: its content, of
  type `Cell(T)` or `List(Cell(T))`, which the elaborator adds and the
  program cannot name. `p.val` in an erased position is the twin, and the
  printer prints `p.val`. Every write, move, call with `mut`, `split`,
  `join`, `whole` and forget rebinds the twin by an erased binding right
  after it. A local of record or scalar type has no twin. The elaborator
  applies 2.10 with the twins, and the kernel checks it again: a read needs `.Init(v)` in the 3.2 closure of the
  twin after the steps on contents of 3.1; a write needs `.Uninit` or a
  type of class `*`; a cell dies `.Uninit` or of class `*`; `x[i]` and
  `x[j]` are one cell unless the elaborator recorded a proof that the
  indices differ. Every step on contents names the prelude lemma that
  proves it, so the kernel trusts one equation more, the length of an
  array.
- **Lends.** A pass after usage over the free runtime variables of every
  statement, memoized per term. A lend of a place is alive at a statement
  when that statement, or a later one of the block, mentions at runtime a
  variable whose type mentions the place, or when the lend was stored or
  returned. A
  statement mentions a lend in every branch of it, and a loop is one
  statement. Places overlap by prefix; `x[i]` and `x[j]` are one cell unless
  a recorded proof decides the indices apart. At a write, a move, a
  consumption, a `free` or a `}`, no lend of an overlapping place is alive;
  at a read, no `mut` is. A `mut` is at most one whole use and any number
  of path uses. A result of lend type comes only from a function with
  exactly one lend parameter of that kind (LUS4009).
- **Diagnostics.** One typed `Diagnostic` enum with the fields of `lang.md` 8.
  JSON is the primary form and the text is rendered from it. Every error has a
  stable code `LUSxxxx`, grouped by phase. Every failed hole lists the
  hypotheses that were read, by name: it turns "prove this" into "bring this
  lemma into scope".

**The kernel.** A second checker runs over the core after the passes and
infers nothing. It is given the type and body of every global, the telescopes,
the written `0` and `1`, the keys, the roles, the erased and may-not-end
tables, the branches of every `match`, the hypotheses of every branch, the
evidence of every decided hole and the twins; every class it recomputes. It
checks each against `lang.md`: the body has the type, the telescopes are well
formed and positive, the uses of a binder fit the class of its type, the
tables are closed under 2.8, the branches are exactly the constructors
that fit by 2.6, a certificate refutes the negation of its goal, a `NoSize`
holds by 3.3. Field counts, sizes and heads are read again from the
telescopes, never from a cache. Its one answer is yes, or a list of refusals,
each with the term it stopped at and why; a limit of depth or steps is a
refusal too. `lus check` runs it only on a run with no other error (`lang.md`
8), and `lus build` and `lus run` compile only what it accepted. There is no
flag to skip it. A refusal is LUS7001, and the message says the program is
not wrong. The kernel is a crate of its own, built without reading the passes
of `lus_core`, so that the two agree only when both are right.

## 4. The backend

Proven facts become LLVM flags and attributes. Each one is only as true as the
checker, so `--no-attributes` exists from the first day and the test suite runs
both ways. A difference in behaviour is a checker bug.

| Fact | Source | LLVM |
|---|---|---|
| `a + b` fits | `add_u64` | `add nuw` |
| `b <= a` | `sub_u64` | `sub nuw` |
| `x / 2` | `half_u64` | `lshr` by 1 |
| index in bounds | the `in_bounds` proof | `getelementptr inbounds`, no check |
| a field path on a `Ptr` | 2.10 | `getelementptr inbounds` on the struct type, never `ptrtoint` |
| an owned `Ptr(T, id)` or a `mut` parameter | usage | nothing. `noalias` was the plan and is not written: the right to a cell follows the value of an address and can pass to another name of the same address, while LLVM's `noalias` follows where a pointer came from. A program that read through `p`, learned `p = q`, wrote through `q` and read `p` again was miscompiled with it, when the right was a permission apart from the address and `eq_ptr` with `cast` moved it |
| a `ref` parameter | 4.6 | nothing. `readonly` was written and is not any more: LLVM's `readonly` on a parameter speaks of every address computed from it, and a `ref` speaks of its own cell only. A function that held a `frozen` permission over `p` and a `whole` one over `at(p, 1)`, and wrote through `at(p, 1)`, was miscompiled with it |
| a `Ptr(T, id)`, a `ref` or a `mut` parameter | section 4 | `nonnull` on every one: an address that was allocated is not null, freed or not. `dereferenceable(n)` on a `ref` or a `mut` of a closed layout, always; on an owned `Ptr` of a closed layout when nothing the function calls may free |
| a `Ptr(T, static)` | 2.10 | `load volatile` and `store volatile`: its content is never known |
| a variant whose one runtime leaf is a pointer, in one constructor | section 5 | one word, zero for the constructor with no leaf: `Option(Ptr(T, id))`, `Option(ref T)` and `Option((p: Ptr(T, id), fact))` are one word, and the `switch` compares with zero |
| no uninitialized value exists | the language | `noundef` |
| no unwinding | 2.1 | `nounwind` |
| a definition that ends, and calls only definitions that end | 2.8 and the calls of the runtime IR | `willreturn`, `mustprogress`. A call through a function value or of `exit` takes it away: 2.8 counts a loop that may not end against the caller who passes it, so the callee's answer alone is not enough for LLVM |
| a tail call in a recursion cycle | section 5 | `tailcc` and `musttail` |
| the tag of a `Dec` | 3.3 | `!range` on the load |

Rules for the emitter:

- The externs in the instruction table are inline IR, never calls. `vec.get`,
  a path through `val`, `split` and `cast` must not hide behind a call the
  optimizer cannot see.
- Emit SSA values directly. Where an `alloca` is needed it goes in the entry
  block, before any call.
- The C ABI for `extern` symbols is the front end's job in LLVM: System V
  AMD64 and AAPCS64 struct classification, with `byval` and `sret`.
- `musttail` is probed per target. The fallback is an error, never silent
  stack growth.
- First targets: macOS arm64 and Linux x86-64. A supported range of `clang`
  versions is fixed and tested, because textual IR is not stable across
  versions.

## 5. Workspace

One crate per trust level:

- `lus_diag`: spans, source map, diagnostics, text and JSON output.
- `lus_syntax`: lexer, parser, AST.
- `lus_core`: terms, values, evaluation, conversion, the core passes, the
  checker of arithmetic certificates. It depends on nothing else here, not
  even on `lus_diag`. A term carries an origin number, and the driver maps
  it to a span.
- `lus_kernel`: the second checker. It depends on `lus_core` for the data
  only (terms, signature, evidence, the checker's answers) and on
  `num-bigint`, and shares no code with the passes of `lus_core`: its own
  evaluation, conversion, typing, levels, positivity, ending, `match`,
  certificates, size and marks. It answers with data, not diagnostics.
- `lus_elab`: module graph, top-level names, elaboration, unification.
- `lus_decide`: arithmetic search, congruence closure, `NoSize`, and the
  steps on contents of 3.1, a layer between 3.1 and 3.2 whose proofs are
  lemmas of the prelude.
- `lus_backend`: erasure, monomorphization, layout, runtime IR, LLVM IR.
- `lus_cli`: the command `lus`.
- `lus_testkit`: snapshot files and `//~ ERROR` markers, for tests only.

Crates from outside: none in M0 and M1, except `serde_json` in tests. The
snapshot helper, the text output of diagnostics, the JSON writer and the
argument parser are each a page and are written here: that is less than the
cost of a dependency whose interface moves. `num-bigint` comes with M2.
`indexmap` and `rustc-hash` come when a profile asks for them. No parser
generator, no salsa, no rowan, no SMT binding, no `egg`, and no `rayon` until a
profile shows that something other than conversion checking takes the time.

Tests: snapshot tests for every phase, a suite of failing programs annotated
with the expected code (`//~ ERROR LUS3001`), a robustness test that parses
every cut of every corpus file, and from M5 a fuzz target that generates core
terms and checks that erasure does not change what runs.

## 6. Risks

- **A wrong proof is a miscompile.** `noalias` on a false fact is undefined
  behaviour, and Rust turned it off twice over LLVM bugs. Hence
  `--no-attributes` and the two test runs.
- **A certificate for every step of the search.** The grey shadow of the
  Omega test and every rounding have to appear in the certificate as splits
  and divisions. A step with no certificate form cannot be used. The fuzz
  target for `decide` checks every certificate it gets and compares the
  answer with brute force on small bounds.
- **Conversion checking is where the time goes.** Parsing is noise at this
  size. Measure `whnf` and `conv`, cache by term and unfolding mode, and assert
  the size of `Term` in a test.
- **Caches and stored facts are inference rules.** The bug suite of the Lean
  kernel arena has two lessons. Derive facts such as the number of fields or
  "this type has no size" again in the core, and never trust the value the
  elaborator stored. A conversion cache must not close a relation that is not
  transitive.
- **Erasure has known ways to go wrong**, and each one gets a test.
  A metavariable in a runtime position solved with an erased variable: Idris 2
  and Agda both have had this bug (Theocharis and Brady, section 8). A function
  whose parameters are all erased stays a function and is never evaluated
  early: removing the proof argument of `div(x, y, nonzero)` must not make a
  stuck call run (Letouzey, section 4). A `match` on an erased value in a
  runtime position only under rule 5 of 1.3.
- **Textual LLVM IR changes between versions.** Pin a range and test each
  major version of `clang` in it.
- **Inlining boundaries.** A hot extern that becomes an opaque call costs more
  than any missing attribute.

## 7. References

- Kovács, smalltt: NbE, glued evaluation, bounded unification.
  https://github.com/AndrasKovacs/smalltt
- Nieuwenhuis and Oliveras, *Proof-Producing Congruence Closure*, RTA 2005.
- Pugh, *The Omega Test*, 1991. https://www.cs.umd.edu/~pugh/papers/omega.pdf
- Dutertre and de Moura, *A Fast Linear-Arithmetic Solver for DPLL(T)*,
  CAV 2006. https://yices.csl.sri.com/papers/cav06.pdf
- Haase, *A Survival Guide to Presburger Arithmetic*, 2018: the complexity of
  the conjunctive fragment.
- Stevens and Ghidini, *Simplified and Verified: A Second Look at a
  Proof-Producing Union-Find Algorithm*, 2025. https://arxiv.org/abs/2504.10246
- Selsam and de Moura, *Congruence Closure in Intensional Type Theory*,
  IJCAR 2016. https://arxiv.org/abs/1701.04391
- Borretti, *How Austral's Linear Type Checker Works*.
  https://borretti.me/article/how-australs-linear-type-checker-works
- Zhou et al., *Mariposa: Measuring SMT Instability*, FMCAD 2023.
- Kladov, *Against Query Based Compilers*, 2026, and *Resilient LL Parsing
  Tutorial*, 2023. https://matklad.github.io
- Kelley, *A Practical Guide to Applying Data-Oriented Design*; Zig 0.10
  release notes on the memory of the self-hosted compiler.
- LLVM, *Performance Tips for Frontend Authors*.
  https://llvm.org/docs/Frontend/PerformanceTips.html
- Peterse, *The mess that is handling structure arguments and returns in LLVM*.
- rustc JSON diagnostics. https://doc.rust-lang.org/rustc/json.html
- Carneiro, *Lean4Lean*, 2024; nanoda_lib: independent kernels, one in Rust.
