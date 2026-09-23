# Execution plan

`compiler.md` says what the compiler is. This folder says how it gets built:
who does what, in which order, and what "done" means.

- `README.md` (this file): the protocol, the roadmap, the gates.
- `m0.md`: milestone 0, defined to the last detail.
- `m1.md`: milestone 1, defined to the last detail.
- `m2.md`, `m2c.md`, `m3.md`, `m4.md`, `m5.md` and later: written at their gate (section 4), not
  before. `m5.md` has the runtime IR and track B; its part C waits for M4.

## 1. Roles

**The orchestrator** is the main session. It takes every decision. It writes
the milestone files, briefs the agents, runs the acceptance commands, reads
every diff, and is the only one that edits `lang.md`, `compiler.md`, the `.lus`
files and this folder.

**An implementer** is an Opus agent. It gets one work package (WP), builds it,
and reports. It decides nothing about the language or the architecture.

**A reviewer** is a second Opus agent with no context from the implementer. It
reads the diff of a WP against the milestone file and reports defects. It is
used for the WPs marked *review* in the milestone files.

## 2. The rules every implementer gets

These go into every brief, word for word.

1. Read `CLAUDE.md`, the milestone file, and the sections of `lang.md` that your
   WP names. Read the code that exists in `compiler/` before you add to it.
2. You own the paths your WP lists. Do not edit any other file. Never edit
   `lang.md`, `compiler.md`, `docs/scratchpad/compiler/`, `std/` or `examples/`.
3. When the milestone file and `lang.md` disagree, or something you need is not
   decided, stop and report the question. Do not guess and do not pick.
   A wrong guess costs more than a pause.
4. No new dependency. The milestone file lists every crate that may be used.
5. No `unsafe`. No `unwrap`, `expect`, indexing that can panic, or `panic!` on
   a path that user input can reach. A malformed source file gives
   diagnostics, never a crash.
6. No hash map iteration may reach any output. Use a `Vec`, a `BTreeMap`, or
   sort before you print.
7. Every public item has a doc comment of one or two plain sentences. Code
   comments say why, not what. English, short sentences. Neither code, nor
   comments, nor tests, nor fixtures ever mention this plan: no file under
   `docs/scratchpad/compiler/`, no `compiler.md`, no milestone, package, wave, round,
   review, orchestrator or agent. Say why in terms of the language and the
   code, and cite `lang.md` by section when a rule of the language is the
   reason. Your brief cites the plan so that you can read it; the code you
   write does not.
8. Tests come with the code, in the same WP. The WP lists the least that must
   be tested; add what you need to be sure.
9. Before you report, run `compiler/check.sh` and paste its last lines. It must
   pass: format, clippy with warnings as errors, all tests.
10. Do not commit. Report: what you built, what you tested, anything the
    milestone file got wrong or left out, and every place you were unsure.

## 3. The cycle of one work package

1. The orchestrator starts the implementer with the brief: section 2, the WP
   text, and the list of files to read.
2. The implementer reports.
3. The orchestrator runs `compiler/check.sh` and the WP's acceptance commands
   itself, and reads the whole diff.
4. For a *review* WP, a reviewer reads the diff. Its findings go back to the
   same implementer, which keeps its context, while that implementer has
   used about 350k tokens or fewer. Past that, the round goes to a NEW
   agent with a full brief (the decisions are in the milestone file, so
   nothing is lost): an agent that has 400k tokens of context spends far
   more on each further step than a fresh one on the whole round.
5. A question from rule 3 is answered by the orchestrator. When the answer is
   a rule of the language, it goes into `lang.md` with a row in section 7
   first, then into the milestone file, then back to the implementer.
6. A commit message names what changed in the language and the code, never
   the plan, a milestone, a package, a wave, a round, a review or an agent
   (`fix(compiler): a difference under a binder is shown with that binder in
   scope`, not `fix(compiler): M2.4 round two`). The same holds for a commit
   that edits the plan itself.
7. When everything passes, the orchestrator commits the WP as one commit on the
   branch `compiler`, in the form `feat(compiler): M0.3 parser`. A change to
   `lang.md` is a commit of its own, `docs(lang): ...`.

One agent builds one WP, never a whole milestone. A WP is sized so that one
agent finishes it in one session with its context to spare: one crate or one
part of a crate, a few hundred to about fifteen hundred lines with tests.

WPs run in waves. The WPs of a wave run at the same time, each agent in its
own git worktree cut from the commit that closed the wave before, so a file
that one agent has half written never breaks the build of another. Three
things make a wave safe, and a milestone file has to provide them:

- each WP of the wave owns files that no other WP of the wave touches;
- every file that two of them would need, such as a `lib.rs`, a manifest or a
  shared type, was made by an earlier wave. This includes a type that one WP
  defines and another only names in a signature: wave 1 of M0 had to work
  around `Diagnostic` being written next to the lexer that returns it;
- a WP that depends on code of the same wave is built on a stub with the final
  signature, made by an earlier wave.

A wave ends with the orchestrator merging its worktrees and running
`compiler/check.sh` on the result. The last wave of a milestone is one
integration WP that makes the parts agree.

Tests and code are written apart where the milestone file is exact enough:
one agent writes the failing files from the specification while another
writes the code. When they disagree, one of them misread the specification or
the specification has a gap, and both are worth finding.

## 4. Gates

A gate is work the orchestrator does before a milestone opens. No implementer
starts a milestone whose gate is not closed.

| Gate | Opens | The orchestrator writes | When |
|---|---|---|---|
| G0 | M0 | `m0.md` | done |
| G1 | M1 | `m1.md` | done |
| G2 | M2 | `m2.md`: the core term language as Rust types, the value representation, one elaboration rule for each surface form, the metavariable context, unification with the pinned step of 2.3, pattern compilation, the ladder of `prelude.lus` sections used as targets | while M0 and M1 are built |
| G3 | M3 | `m3.md`: the usage algorithm per path, positivity, the piece relation as code-level rules, may-not-end, the universe graph, the erased fixpoint. One failing `.lus` file for each error of phases 4 and 5, written first | while M2 is built |
| G4 | M4 | `m4.md`: the constraint language of 3.1, the certificate format as Rust types, the engine, the closure with its proof forest, 3.3, 3.4, `decreases _`, memory paths. The integer layer of `lang.md` section 8 comes after M4, when its proofs can be checked | done |
| G5 | M5 | `m5.md`: erasure, monomorphization, layout, the runtime IR as Rust types, the LLVM IR shape for each IR node, the instruction table | after M4 passes on the whole library |
| G6 | M6 | `m6.md`: the attribute table as code-level rules, the two C ABIs (track B); the parity method and its golden files, the facts from the types (part C) | done |
| G7 | M7 | `m7.md`: the kernel as a checker of the core and the checker's answers: its values and evaluator, one typing rule per `Term`, what fits a `match`, the evidence of a hole, levels, positivity, ending, marks; the refusing terms, the mutants, the corpus | written |

Each gate also writes the worked examples its milestone needs, so that no
feature is built without a program that uses it. None exists yet for
`decreases _`, `match ... as ... return`, `halve`/`rejoin`/`frozen`,
`to_many`, `wf_lex`, `cast_ptr` and `unwrap_or_else`.

A milestone file is complete when an implementer can build every WP in it
without asking a question about intent. The test of a gate is the number of
rule 3 questions its milestone produces. The target is zero.

## 5. Roadmap

| | Scope | Crates | Done when |
|---|---|---|---|
| M0 | Workspace, diagnostics, lexer, parser, `lus` command, syntax tests | `lus_testkit`, `lus_diag`, `lus_syntax`, `lus_cli` | Every `.lus` file in the repository parses to a snapshot. Every syntax error code has a failing file. No prefix of any corpus file makes the parser panic |
| M1 | Module graph, top-level names, imports and visibility | `lus_elab` begins | `lus check --root std` on all eleven files reports nothing. Every phase 1 code has a failing file |
| M2 | Core, evaluation, conversion, elaboration, unification, dependent `match` | `lus_core`, `lus_elab` | `prelude.lus` checks, section by section, up the ladder that G2 fixes |
| M3 | Usage, positivity, termination, may-not-end, universes, erased inference | `lus_core` | Phase 4 and 5 failing files fail with the right code. `prelude.lus` and `machine.lus` pass every pass |
| M4 | 3.1 with certificates, 3.2, 3.3, 3.4, `decreases _` | `lus_decide`, `lus_core` | The whole library and `examples/` check. `lus check` on the tree runs in under a second |
| M5 | Erasure, monomorphization, layout, runtime IR, LLVM IR, `clang` | `lus_backend` | `hello.lus` and `rc_main.lus` run and print what they should |
| M6 | Attributes from proofs, C ABI, `--no-attributes`, parity | `lus_backend` | The hot loop of `binary_search.lus` matches or beats the C file. The suite passes with and without attributes |
| M7 | The kernel: a second checker over the core that infers nothing | `lus_kernel` | The corpus passes it, every refusing term and every mutant is refused, `agree.rs` finds no disagreement with `lus_core`, `lus check` on the tree stays under a second |

After M7 nothing is scheduled. The owner decided (2026-09-22) that what
was listed to come after the kernel is not to be done for now: not
Cranelift for debug builds, not an LSP, not the items under "What the
language still lacks" below, and no new programs under `examples/`. The
orchestrator does not open any of them, and does not write a gate for
them, until the owner says so. Each milestone writes the failing files
of its own phase first, before the code that makes them fail.

### Two tracks after M1

The front of the compiler is a chain: M2 needs M1, M3 needs the core of M2, M4
needs both. The back is not on that chain. The runtime IR of M5 is a data
type, and everything after it (layout, the LLVM IR text, the instruction
table, `clang`, the C ABI, the attributes of M6) can be built and tested on
runtime IR programs written by hand, long before the checker can produce one.
So there are two tracks:

- **Track A:** M2, M3, M4, as above.
- **Track B:** the back half of M5 and all of M6 but the parity gate. It opens
  when the orchestrator has written the runtime IR as Rust types (the first
  part of G5), which comes after G2 because G2 is on the longer chain.

The tracks meet at erasure and monomorphization, which turn a checked core
program into runtime IR. That is the front half of M5 and it waits for M4.

Inside the front track the width of a wave is two or three. In M2 the core
(terms, evaluation, conversion) and the inductive declarations can be built
next to the failing files of the phase. In M4 the three procedures (3.1, 3.2,
3.3) share nothing and are one wave of three, with the certificate checker as
a fourth. The gates fix the exact waves.

What limits the speed is not the number of agents. It is the orchestrator:
every wave needs its milestone file written before and its diffs read after.
That is why the gates are written while the wave before them is being built.

### What is known about the far milestones

Enough is fixed to keep M0 and M1 from painting them into a corner.

- **M2.** Local names are resolved by the elaborator, in its context, not by
  a pass before it: whether a bare name in a pattern is a constructor or a
  variable depends on the type being matched (`lang.md` 2.6). The same holds
  for every rewrite of 2.7, 2.10, 2.12 and 2.14: a path needs the record's
  type, an irrefutable binding needs the constructors. So there is no
  separate desugaring phase. The elaborator takes the AST of M0 as it is.
  M2 is about eight WPs: core terms and printing; values, evaluation,
  conversion, binary `Nat`; inductive declarations; expressions with
  implicit and named arguments; metavariables and unification; `match`;
  blocks, paths, tuples, lambdas and loops; the ladder up `prelude.lus`.
- **M3.** Every pass reads the core and nothing else. The core keeps an
  `Origin` number on each term, and the driver maps it to a span, so
  `lus_core` never depends on `lus_diag`.
- **M4.** The search lives in `lus_decide` and returns data. The certificate
  checker lives in `lus_core`. The engine is the Omega test (`m4.md` section 1).
- **M5 and M6.** `clang` 21 is what this machine has. The supported range is
  fixed at G5 by testing, not now.

### Found by the kernel in `lus_core`

Every bug of the checker the kernel or its review found is fixed: the
hypotheses of a decided hole (M7.6), the `differ` proof term (M7.6), the
`Lex` hole's doubled facts (M7.6), the local function of no parameter
(M7.6), the `NoSize` note over an open index equation (M7.6), and the
conversion of two lambdas whose binders differ (M7.7). The list they
came from is in git before 7118148.

### What the language still lacks

Decided in `lang.md` and `rationale.md`, not written yet. No rule is open.
None of this is to be done for now, by the owner's decision above: the
list is kept so that nothing is forgotten, not as work to schedule.

- `pop` for `Vec`, and a way to empty a `Vec` of copyable elements. Until
  then only an empty `Vec` can be freed, and a program that filled one ends
  in `abort`.
- An `at` that carries the bound: `at(T, base, i)` computes any address,
  so its `ElemAddr` is never `inbounds` (`m6.md` C4). An `at_in(T, base,
  i, cells, perm, lt)` over the array permission would carry it; nothing
  measured asks for it yet.
- Found by the differential test (M5.C8), owed by the checker: `f()`
  evaluates to `f` in the core (`apply_at` on a value with no argument
  gives the value back), so `Eq(Nat, three(), 3)` is refused; `first + 1`
  with `first: u64 = 2000` is LUS9002 (something counts in unary); a loop
  state used only on the exit path and mentioned by an unused binding is
  inferred `1` where 1.2 says `*`. Whether `x = spin(0); match x == 0 {..}`
  should be LUS5003 (the transparent binding puts a value that may not
  end into the `Dec` type) is a question for 2.8.
- Found by the driver of the parity gate (M5.C11), owed by the checker: a
  branch that ends in `match abort(..) {}` is left out of the usage count,
  so a value read only there is inferred `0` and the read is then refused
  against that `0` (a destructuring `(heap, pushed) = push(..)` before such
  a branch is LUS4001), and a `1` value consumed before the branch and
  inside it passes. `lang.md` 2.6 has the rule: such a branch is a path
  like any other up to that point.
- Where the error of a binding forced to `*` stands (1.2 says it names the binding): today it stands at the first owned name inside the binding's value, with notes "the binding" and "the field". For `match found { some(_) => .. }` that is `world` in `(world, heap) = open_heap(world)`, forty lines above the `match`. It should stand at what asked for `*` (the second use, or the `match` that left a field unused) and name the owned name and the binding. A diagnostics change in `usage.rs`, after M5.C13.
- A question for 3.3, found by the review of M7.3: the text says the size judgment unifies "with the fields of both constructors as variables"; `lus_core` also solves a local of the context (`x := succ(k)`) and reads a later clash on it, which is sound (the local must have both forms) and decides more `NoSize` goals; the kernel follows the text. Either 3.3 says so, or `lus_core` is narrowed. Not decided.
- A question for 2.10, found by M7.4: a path on a permission, `perm.field`, is counted at the field's own mark ("exactly as above"), so the permission over a `*` field is copyable, which 4.2 does not intend. Either 2.10 says a path on a permission is counted at `1` whatever the field's mark, or the permission of a `*` field is meant to be shared. Not decided.
- The same question seen from a loop (M5.C13): `held = puts(world, "a"); loop turn(.., w: World = held) { .. turn(i + 1, puts(w, "x")) }` infers `0 w` and `0 held`, and the `puts` never run.
- A question for 1.2 and 2.7, found by M5.C9: `world2 = puts(world, "x");
  world;` checks. `world2` is unused, so it is `0`, its value is not
  counted, `world` is then used once (returned), and the `puts` is
  erased with its effect. By the letter of 1.2 that is right (the token
  is consumed by a value that does not run, so nothing is left
  unconsumed), and it is a trap: an effect whose result is dropped
  vanishes without a word. The candidates: a binding whose value mentions
  an owned `1` variable is never `0` (the value runs, and `world` is then
  used twice, an error that names the trap); or a lint. Not decided.
- Found by the programs of `compiler/tests/build/` (M5.C4): a hypothesis
  `Eq(u64, a, 10)` is not read by an arithmetic hole, although 3.1 says an
  equation between `u64` terms identifies atoms; the program writes
  `cong(a_is, f: nat)` by hand until the reading of `Eq(u64, ..)` gives
  `nat(a) = nat(b)` to the closure (a checker fix, no rule). A cycle of
  forward declarations over a `u64` has no `decreases` of its own (2.8
  describes it for a `function` that calls itself), so the programs pass an
  `Acc` by hand. Multiplication by a constant is the integer layer above.
- The congruence closure of 3.2 reads a call of a definition as it is
  written, so two calls that are convertible only after unfolding
  (`twice(a)` against `add(a, a)`) are two leaves it does not identify, and
  3.1 sees them as two atoms as well. Whether the closure should unfold a
  definition once, and at what cost, is open.
- The integer layer: the other widths, `Int`, the wrapping operations,
  `mul`, `div` and `mod` on `Nat` with their externs, and the rows of the
  operator table for `*`, `%` and `/` by any literal. The decided fragment
  grows with them by `div` and `mod` by a literal.
- A source of `frozen` data. The bytes of a `Str` need a byte type, which is
  the item above. Only static data is born frozen: a heap block that was
  frozen could never be freed, since `free_array` wants `whole`, and its
  `Block` would have nowhere to go.
- A `type` inside a function that mentions a variable of the function. The
  type would have to take that variable as one more parameter. Until then
  the compiler says LUS9001, and a local `type` that mentions nothing
  outside itself works.
- Views of the containers over half a permission, so that two parts of a
  program read one `Vec`.
- A lint for `*` on a field whose type is a resource. The checker cannot
  tell a resource from data, since both are declared types, so this is a
  tool and not a rule. The error already shows where the value is built.

## 6. Status

| WP | State |
|---|---|
| M0.0 to M0.3 (waves 0 and 1) | done |
| M0.4, M0.5, M0.6 (wave 2) | done, M0.4 reviewed |
| M0.7 | done: M0 is closed |
| The test cases of M1 | done |
| M1.1 | done |
| M1.2 | done |
| M1.3 | done |
| M1 reviewed; two rounds on its findings | done: M1 is closed |
| G2 parts A and B | written |
| M2.1 | done |
| M2.3 | done |
| M2.2 | done |
| M2.4b | done |
| M2.4 | done: reviewed, two rounds merged. Part A of M2 is closed |
| M2.5 | done: reviewed, its round merged |
| M2.6 | done, with one round |
| M2.7, M2.9 | done |
| M2.8 | done: reviewed, its round merged |
| M2.10 | done: reviewed (no wrong acceptance in ~130 programs), three rounds merged. Part B of M2 is closed |
| M2.11 | done: `Decided`, open holes, `dump holes`, the plug points of the rest of part C |
| Code, tests, fixtures and commit messages describe only the language and the code (`CLAUDE.md`) | done: 197 commits rewritten with the same trees; no mention left outside `docs/scratchpad/compiler/` |
| G6, track B | written |
| The failing files of M2 (70 cases) | done; each has an `.expected` |
| G3 | written |
| First part of G5: the runtime IR, track B | written |
| M5.B1 | done |
| M5.B3 | done |
| M5.B4 | done |
| M5.B2 | done |
| M5.B6 | done |
| M5.B5 | done: reviewed, its round merged |
| M5.B7 | done: reviewed, its round merged |
| M6.B1 | done: reviewed (1218 prototypes against `clang`), its round merged. Track B of M6 is closed |
| M3.1 | done (reviewed, round merged) |
| M3.2, M3.3, M3.4 | done |
| M3.5 | done: 51 cases, 9 of them wait for part C of M2 |
| M3.6 | done: reviewed, its round merged |
| M6.B2 | done |
| M3: `check/mod.rs` | written |
| G2 part C (`m2c.md`) | written |
| G4 (`m4.md`) | written |
| Before C-2: `Builtins` knows `Acc`, `acc`, `wf_nat`, `wf_lex`, `Str` and the five externs of the operators; `push_self_loop` | done |
| M2.15 | done: 28 cases, all agreed with the code of C-2 with no change |
| M2.12 | done |
| M2.14 | done: reviewed, its round merged |
| M2.13 | done: reviewed, its round merged. Wave C-2 of M2 is closed |
| M2.16 | done: reviewed, its round merged (by a new agent: the first passed 350k). Every file of the library elaborates or fails only with what M4 owes; snapshots of `dump core` and `check` for each file. M2 is closed |
| Before wave 3 of M3: the stub of `erased::check_group` | done |
| M3.7 | done: reviewed, its round merged (a marked parameter anywhere in a curried type says the function runs; the blame of an alias follows its path) |
| Before wave 1 of M4: the crate `lus_decide`, the modules of `arith/` and `nosize.rs`, the sentence of `lang.md` 3.1 | done |
| M4.4 | done: 25 cases under `tests/holes/`, their harness with `WAITS` and `WAITS_OK` |
| M4.3 | done |
| M4.1 | done: reviewed (no soundness hole in 160,000 random certificates), its round merged |
| M4.2 | done: reviewed, its round merged. Wave 1 of M4 is closed |
| Before wave 2 of M4: `DecidedData` names its hypotheses, the store holds certificates | done |
| M3.8 | done (the harness of `check/fail/`, `lus check` with the passes, `dump core` with marks, `erased.txt`); the list of what it found is `m3.md` section 7 |
| M4.5 | done: reviewed, its round merged (the translation takes the levels; `Kind` per unknown) |
| M4.7 | done: reviewed, its round merged (congruence at the function position; leaves numbered by conversion; the closure's rule per position) |
| M4.6 | done: reviewed, its round merged (the `mod hat` step over the problem's own unknowns; the goal's component first). Wave 2 of M4 is closed |
| M3.9 | done: reviewed, its round merged (by a new agent). Positivity opens a definition once on a path; a whole move reads no erased field; the prelude and `machine.lus` pass every pass. M3 is closed but for what M4.12 owes |
| Before wave 3 of M4: `Builtins.nat_inj` | done |
| M4.8 | done: reviewed, its round merged (the real binder types of a decided leaf; the goal printed as decided; `asked_by: measure`; `Not(Eq(u64))` through `nat_inj`; a note when a limit bit). The closure cannot read `add`/`sub` over open variables yet: M4.10 clears it first |
| M4.9 | done: reviewed, its round merged (by a new agent). A field with no cell weighs nothing in a permission; a `Join` is typed and compared by the cell it stands over; `CellState` and `ArrayPerm` by name. `chain.lus` owes only line 138 to 3.4 |
| Before the round of M4.10: a `match` on a subsingleton is no use of the value, and a binding is kept for a loop only where the loop runs (`chain.lus:124`) | done |
| M4.10 | done: reviewed, its round merged (by a new agent: the first error of a definition by position; a deferred cast's value is an unknown settled at the end; 3.4 on a call, a match and a loop as values; the pinned step sees held equations). `vec.lus` owes only 248 (an `append` against a `shape` that 3.2 cannot close) and `grow_push`/`push` are not checked because `fill` leaves no type; `chain.lus` reports nothing |
| `vec.lus` reports nothing: `fill` writes the type of its permission, `grow_push` counts its empty cells as the move asks | done |
| Before M4.12: `lang.md` 3.3 reads a hypothesis about a family of types by first-order matching, and 2.2 counts every binder of an axiom's list in its size check; `m4.md` section 12 has everything the library still owes, decided; the brief of M4.12 | done |
| Before M4.11 closed: a `match` that reads a loop state counts as a use while its mark is raised (found by its fixtures) | done |
| M4.11 | done, with one round on its fixtures: the measure is an unknown of the head, the candidates of 2.14 are tried in order at the end of the definition on the decrease holes of that loop alone, LUS3004 lists each with its counterexample. `WAITS_OK` is empty |
| M4.12 | done: reviewed, its round merged (by a new agent: the first passed 350k). The closure keeps a proof found beside a value too deep and reads the run folded only when it found none; the matcher leaves the level graph as it was; an axiom that fails its size check keeps its declared type. M4 is closed. A hypothesis about a family of types by first-order matching; every binder of an axiom's list in its size check; LUS6001 emitted; a meta solved with the glued call; the closure computes a call to a constructor; a failed function keeps its declared type; `--timings`. The library and `examples/` report nothing, 0.08 s in release |
| G5 part C (`m5.md`): the lowering from the core to the runtime IR | final. `lang.md` 5 has the third shape with no layout, LUS6004 and LUS6005; the briefs of M5.C0 to M5.C4 are written |
| M5.C0 | done: the entry, `LowerError`, the keys of an instance, `TypeKeys`, the stubs, LUS6004 and LUS6005. Found: the core holds no text for a `Name`, so the entry takes the caller's `names` and `LevelGraph` (M5.C5 adds them) |
| M5.C4 | done: fourteen programs under `compiler/tests/build/`, each checked, with what it prints |
| M5.C3 | done: the interpreter of the runtime IR, 19 programs of `tests/rir/` byte for byte on both targets |
| Found by M5.C1: the size judgment read a `match` waiting on an axiom value as the axiom's type (`NoSize(Slot(nat(x)))` decided); fixed, with a failing case | done |
| Found by the review of M5.C1: `Self` in the size judgment took any application of the former (`NoSize(Box(Box(u64)))` decided); fixed: `Self` is the former at the same type parameters, with two cases | done |
| M5.C1 | done: reviewed, its round merged (with M5.C2's, by a new agent). Found: `TypeKeys::key` quotes unfolded and does not end on a stuck recursive call; variants keyed by the whole printed type; the `Type` field rule read too widely (`lang.md` 5 now says "a runtime field whose type mentions it"); an extern type the backend does not know (now LUS6002) |
| M5.C8 | done: 1000 random programs agree between the core's evaluator and the runtime IR in strict mode (`LUS_SEED`, `LUS_COUNT`); `run_function` and `Strict` on the interpreter; the three ways erasure goes wrong as programs under `tests/build/`. Found: the core evaluator drops a call with no argument (`f()` is `f`); LUS9002 on `first + 1` with `first = 2000`; a loop state used only on the exit path and mentioned by an unused binding is inferred `1`, not `*`; the lowering refuses a loop with no state |
| M5.C7 | done: `lus build`, `lus run`, `lus dump rir`; every program of `tests/build/` builds through `clang` and runs to its `.expected` with and without attributes; `hello.lus` and `rc_main.lus` run. Owed: the errors of the lowering print keys and variables by number |
| M5.C5 | done: reviewed, its round merged (4ae11d3). Every program of `tests/build/` lowers and runs through the interpreter; `WAITS` empty. The review found a lambda with captures in a record field miscompiled (LUS6007 now, `lang.md` 5), a rule-5 `match` on a path of an erased binder, a local function with no cycle, a captured function-typed field; the round also made a loop with no state lower, LUS6004 and LUS6005 print names, and one writer of the `.rir` snapshots. Found: a `Let` of no size named at runtime is lowered for its effects; a call through any runtime head; "a call with no size produces no code" is a debt; LUS6002 and LUS6006 still print some types by number |
| Found by the driver of the parity gate: a branch that never returns was no path of the usage count (`lang.md` 2.6 says it is one now); a value read only on the way to `abort` was inferred `0` and the read refused, so correct programs failed, and a `1` value consumed before the branch and inside it passed | rule written; M5.C11 is its package, after M5.C9 |
| M5.C6 | done: the table of externs, planned before a function opens and written into it; 16 tests through the interpreter. Found: `Option` has `none` first, so `AddChecked` gets a variant of the table's own; a C symbol has one type (LUS6006) |
| M5.C2 | done: reviewed, its round merged (with M5.C1's, by a new agent: `names.rs`, keys with a placeholder, `call_presences`, LUS6003, LUS6004 pointwise and by the chain, `Builtins.world`). The review found a field's presence in a branch asked at the wrong depth, a capture of function type keyed by its type alone, captures found from the syntax, LUS6004 on a swap, names not injective, `World` by name. Found: a family binder must be part of an instance, a type's variables must not (`lang.md` 5 and `m5.md` C4 decide both); the core's names are bare, so the caller hands a qualified `global_name` in; the presences are three; polymorphic recursion by the chain of "asked by" |
| M5.C9 | merged (2d9e06e); its review is open. `f()` computes; a sum of large literals stays binary (`closed_number`); a loop state used once on some paths only is `*` when `*` adds no error. Found: an unused binding whose value consumed a `World` is erased with its effect (a question for 1.2, below) |
| M5.C12 | done (9077f30): the fields a pattern binds out of a binding with no mark yet are paths of it and infer its mark; `x: Option(u64) = some(3); match x { some(v) => v == 3 .. }` checks with `x: *`; `an_option_payload_compared_twice` builds. The acceptance `some(_)` on the `Found` of `binary_search` is refused by 1.2 itself (the `1` payload left unused asks `*` of a binding whose value consumes the Vec); `some((_, _))` checks. The error stands at the first owned name in the binding's value, far from the `match`: a debt below |
| M5.C13 | done (ae914cd): a misfit state is `*` when its own values fit `*`, by a greatest fixpoint over the misfits; `spread_ok` is `* a, * b`, `dropped_around` keeps `1 w` with its path error, `spread` keeps both at `1`; the path error says `0 times`. M5 is closed |
| M5.C11 | merged (70a7c50): `Count::Excused`; a branch that never returns joins like any other with its unused leaves excused; two programs refused, the `push` destructuring before `abort` checks. Found: a binding with no mark yet is taken apart at `1`, so a `1` field read in a `*` position or dropped is refused (`some(v) => v == 3`, `some(_)`); `lang.md` 2.6 has the rule, M5.C12 is its round (same implementer) |
| M6.C1 | done (66d2c97): the parity test on both targets with its goldens; arm64 10 against 11, x86-64 12 against 12, one load each, no call and no check. The hot loop of `binary_search.lus` matches or beats the C file |
| M6.C2 | built (550f173, not merged): its implementer found `total`, `noalias` and `readonly` unsound as the table read them, with two miscompiles run (`apply` of a function that never returns under `willreturn`; a permission moved to another name by `eq_ptr` and `cast` under `noalias`). `compiler.md` 4 and `m6.md` C3 now have the rules: no `noalias`; `readonly` for `frozen` written; `total` and "may free" as fixpoints over the runtime IR. Its round is merged (c2b80ed, the two commits squashed): the three programs that decided the rules run with and without attributes; `vec.free` and `rc.new` get `v0: ptr nonnull`; `total` is off for `apply`, `abort` and their callers. Its review found two more wrong facts, both run by the orchestrator: `readonly` from `frozen` (LLVM's `readonly` covers every address computed from the parameter; a write through `at(p, 1)` next to a `frozen` cell at `p` was miscompiled) and `dereferenceable` from a binder at `0` (a `Block` passed erased after `free_array`). `m6.md` C3 has the rules; M6.C4 is their round |
| M6.C4 | done (998760b): `readonly` is never written; `dereferenceable` only from a binder at `1` or `*` (a field: with its record binder); the two programs of the review are under `tests/build/` and print the same with and without attributes; no `.ll` has `readonly` |
| M6 | closed: the parity test passes on both targets (arm64 10 instructions against 11, x86-64 12 against 12), the 29 programs of `tests/build/` run the same with and without attributes, and the two facts the review found are gone. M5 is closed at ae914cd |
| G7 | written: `m7.md` |
| M7.0 | done (b7de0e9): the crate, its types and signatures, `LUS7001`, the call from `lus check`, `build`, `run` and `dump rir`; every check `NotBuilt` |
| M7.T | done (ce979d3): 42 refusing terms next to their kept twins, ignored until the sections land; one pair (the fuel of `decreases` passed whole) in a second commit |
| M7.2 | done (b7fbf4a): levels, positivity, recursion and the ending table; the cycles found once; the 18 refusing terms of its sections pass through a throwaway driver |
| M7.1 | done (22100c4): values, `eval`, `whnf`, `conv`, typing of every `Term`; the corpus passes with branches not yet checked. Review open |
| Seam of M7.1 and M7.2 | done (2e18bab): positivity opens a `Closure::Value` under fresh variables and reads both parts of a telescope |
| Review of M7.1 | done: tuple eta accepted (2.10 says none); closed numbers not computed in binary through `succ` and constants (2.11), so a sum of millions is `Limit`; conversion of nested calls exponential with no limit firing (22 s on twenty `s`); constructor parameters not implicit; and `lus_core` types a local function of no binder as its result (2.3 says `Pi()`). Its round is M7.1R |
| M7.4 | done (merged from eb14cbc): the marks check; 19 of 20 refusing tests pass through a driver, the twentieth expects `ErasedUse` for a `0` binder used at runtime and the rule says `Marks` (M7.5 fixes the test) |
| M7.3 | done (merged from 0043b4a): `match`, evidence at the site, `Lex`, `NoSize`, `Join`; the corpus refuses only the elaborator's bugs listed for M7.6; kernel lap 8.1 ms |
| M7.1R | done (2058225): closed numbers in binary, calls compared without unfolding first, one step limit that fires, no tuple eta, implicit constructor parameters |
| Review of M7.3 | done: one acceptance too many (a type stuck on a `match` of an axiom value judged to have no size), five refusals too many (unification past an open equation, hypotheses of a function-typed hole read at the wrong depth, the `nat` bound not on every atom, a `half`/`sub` numbered before its arguments), a catch-all nobody reaches let through; the numbering of facts confirmed against `translate.rs`. Its round is M7.3R, after M7.5 |
| M7.5 | done (096a196 and 6636da0): the kernel wired, every refusing term refused, the corpus test, `agree.rs`, the mutants (no must-refuse mutant accepted). Landed together with M7.6 |
| M7.6 | done (baf12e6, seam 9001128): the five faults of the elaborator fixed (hypotheses zonked; `differ` quoted at the right depth; `Lex` facts merged once; a local function of no parameter is a function; the `NoSize` note printed under the fields, LUS3003 instead of LUS9003); the corpus reports no LUS7001; and the kernel runs only on a run with no other error (`lang.md` 8, decided here: M7.5 had written a transitive filter by mentions for the same fixture, M7.6 the rule). `lus check --root std std examples` 99 ms in release, kernel 17 ms; `a_function_of_no_parameter` prints `fourteen`. Six disagreements left in `agree.rs`, all the checker's or by design |
| M7.3R | done (7118148): rule 1 of 3.3 only on a global applied to arguments, so a type stuck on a `match` has a size; unification stops at the first open equation; a function-typed hole's hypotheses typed under the locals alone; every atom whose normal form is `nat(x)` bounded; `half` and `sub` number their arguments first; a catch-all no constructor reaches is `Coverage` (the elaborator refuses it first with LUS2003, for a two-constructor type and for an empty type). The six probes of the review report nothing |
| M7 | closed at 7118148: the corpus passes the kernel with no LUS7001; every refusing term is refused with its `Why`; no must-refuse mutant is accepted; `agree.rs` has five disagreements left, all on hand-built ill-typed terms where the checker's `type_of` trusts the elaboration (by design, the elaborator never makes them); `lus check --root std std examples` 114 ms in release, kernel 22 ms |
| M7.7 | done (2a4e2c0): the checker's conversion compares the binders of two lambdas, marks, implicit flags and types, then the bodies (`lang.md` 2.3); one walk over telescopes shared by `Pi` and `Lam`; `agree.rs` keeps five disagreements, all by design (the checker's `type_of` infers where the kernel checks) |
| M6.C3 | done (f19af79): `binary_search` over the nine numbers that fit a `u64` prints `2 is found`, `5 is not found` and exits with the index 2; every harness of `tests/build/` passes `--root examples` too. The rule-3 stop was right: two `lus_backend` tests load the programs as well |
| Review of M5.C9 | done: `?m()` is solved as `?m` in `unify.rs` (an ill-typed core passes `lus check`, older than C9); a `Lam` of no binder is refused by the core's typing (LUS9003 at `lus run`); the loop-state trial keeps `*` by comparing whole error sets, which refuses a data loop 1.2 accepts and hides a path error; one printed motive got less reduced; six seeds of the differential test agree. Its round is in two parts: the first is merged (6ef2583: `?m()` is solved as a function of no parameter, `[App([])]` and `[App(vars), App([])]` are patterns; a `Lam` of no binder is typed as a `Pi` of no binder; `a_function_of_no_parameter` builds and prints `fourteen`), the state rule comes after M5.C11 (both edit `usage.rs`) |
| The rest of G6 (`m6.md` part C): the parity method, measured by hand on 8464eab (arm64: 10 instructions in the hot loop of `search` against 11 in `bsearch`, one load each, no call and no check), the facts the lowering reads from the types, `at` without `inbounds`, the program with data | written |
