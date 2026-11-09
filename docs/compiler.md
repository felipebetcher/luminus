# The Luminus compiler

This file says what the compiler is: its crates, the path of a program from
source to a binary, memory and what the checkers trust, the errors, the
limits and the tests.
`lang.md` is the source of truth for the language. When the two disagree,
`lang.md` wins and this file is fixed.

The compiler is written in Rust, in `compiler/`, a Cargo workspace. The
command is `lus`. `unsafe` is forbidden in `lus_kernel`, the trust boundary,
and denied everywhere else: a module that needs it allows it for itself,
keeps each unsafe operation in its own block with a `// SAFETY:` comment
that argues why the operation's conditions hold there, documents the
conditions of every `unsafe fn` under `# Safety`, and offers a safe
interface to the rest of the crate. A vetted crate is preferred to unsafe
of our own where one exists, and a module with unsafe is run under Miri
(`cargo +nightly miri test -p <crate>`) before it is merged.

## 1. Decisions

| Decision | Reason |
|---|---|
| The backend prints LLVM IR as text and calls `clang` to optimize, assemble and link | No build dependency on LLVM. The `.ll` file can be read, which serves "what you read is what runs". Parity with C is a diff against what `clang` makes of the C file. Inlining, SROA and vectorization are bought, not rebuilt. Rejected: C, which has no guaranteed tail call, and `lang.md` 5 needs one for every recursion cycle; Cranelift, which has no place for `nuw` or `inbounds` and no vectorizer, so the proofs would buy nothing. |
| The elaborator emits a fully explicit core, and a second checker, the kernel, reads it again | Every implicit argument, cast, written class, hypothesis of a branch, move of a token and decided hole is in the core term. So a checker that infers nothing can check the same terms (section 3.5). |
| A cache of checking, by content, for every process of the machine | What a check made is kept in a store of this compiler (`lus_cache`), each part under a key of what it is and with a record of what it read, and a later check takes a part whose reads read the same. The phases stay as they are: a part taken is what the phase would have made. Section 3.10 |
| Explicit phases, no query engine | No macros and no instance search, and an import is a path: a file is parsed alone, and a definition is elaborated once, in order. A query engine pays off for an editor, not for a batch compiler. |
| No SMT solver | `lang.md` 3.1 promises a proof or a counterexample. A writer cannot tell a wrong proof from a solver that gave up. |
| A search is not trusted; what it finds is checked | The arithmetic search gives a certificate, the equality search a term, the steps on contents a chain of lemmas of the prelude. The searches are a crate of their own, `lus_decide`; the checker of certificates is `lus_kernel::certificate`, which the checker calls too: one checker, in the kernel, which calls nothing above it. |
| The arithmetic search is the Omega test with both shadows, and Fourier-Motzkin for rational unknowns. It reads no fact that another fact or the sort states: one over natural unknowns whose constant and coefficients are all at least zero, or one whose terms another fact has with a smaller constant. In the goal's component it tries the facts over the goal's own unknowns first, and the whole component where those do not refute it. The facts of products are made of the facts it reads, and the real shadow of them reads the goal's component. Each decision is kept for the definition, by the whole problem, the goal and the budget, through every attempt that goes back to a checkpoint | `lang.md` 3.1 promises two outcomes for a problem with no product, with atoms that have no upper bound, such as `length(items)`. Omega is complete there. A model of the facts read is a model of them all, and Lean's `omega` keeps the same, the tightest bound of each linear combination. A proof from fewer facts is a proof, and a goal among many facts that reach it only through others is refuted by its neighbours. Without the facts another states, a body of 320 statements each with a product and a bound took 197 s, the real shadow running over every fact of the body; it takes 4.9 s. A decision reads the numbers of its problem and nothing of the program, so going back to a checkpoint keeps it; `bench/matmul.lus` searched each of its problems 24 times, once for each attempt of its definitions, while the decisions were dropped with the reads of the scope: 6.7 s, where it takes 4.7 s with 743 searches and 6,207 answered again. The certificate does not name the search, so the search can be replaced. |
| The checker knows the library by name | `Natural`, `Equal`, `Pointer`, `Access` and the rest are definitions of `std/`. `lus_term::library` is the one table of the 364 names of `std/` the compiler knows; the elaborator fills `Builtins` from it as the library defines each, and a rule whose name is not set does not fire. |
| Same input, same output | Every limit is a count, never a time. The one clock is the time `lus run` gives the program it starts, a year. Diagnostics are ordered by module and position (section 5). |
| Targets: macOS arm64 and Linux x86-64 | One of each instruction set and of each C ABI. `musttail` works on both. A build for the other target stops at the object file. |
| Crates from outside: `num-bigint`, `libc` on 64-bit Linux and macOS, `blake3`, `rusqlite` with SQLite bundled, and in tests `serde_json` and `libtest-mimic` | The snapshot helper, the two outputs of a diagnostic and the argument parser are each a page, which is less than the cost of a dependency whose interface moves. No parser generator, no SMT binding, no e-graph library. `blake3` hashes what the cache of checking is keyed by: at 256 bits no collision is found by chance or by search, and it is several times faster than SHA-256 on a CPU without the SHA extensions. `rusqlite` holds the store of that cache (`lus_cache`). Every process of the machine shares one store: in WAL mode a reader never waits, and a writer writes one module at a time in a short transaction, which a crash rolls back whole. A file per entry reads a blob a few microseconds sooner, which over the few thousand rows of a run is nothing, and leaves no transaction: a module's entries would appear one by one, and a crash would leave part of them. SQLite is bundled so that every platform runs the same one. `libc` declares the calls that reserve and map the address space of the regions (`lus_core::region`), whose flags differ by system and architecture. |

## 2. Crates

Each crate is in `compiler/crates/`. The dependencies say who may know what.

```
                lus_term            the data of the core; judges nothing
               /        \
      lus_kernel        lus_core    checks | the checker's logic over the data
       /  |            /
lus_backend   lus_decide
          |        |
          +---- lus_elab
                   |
               lus_cli              the command
```

A crate depends on the crates above it that a line joins it to, and on
those the table adds: `lus_term` on `lus_image` and `num-bigint`,
`lus_core` on `lus_syntax`, `lus_elab` on `lus_cache`. `lus_backend`
depends on `lus_kernel` and `lus_term` alone: it takes the kernel's yes and
asks every question of the checked program of the kernel (section 3.6).

| Crate | What it is for | Depends on |
|---|---|---|
| `lus_diag` | Spans, the source map, the diagnostic, its text and JSON forms, the table of error codes | nothing |
| `lus_syntax` | The interner, the lexer and its tokens, the AST and its printer, the scopes of the names a node binds, the parser | `lus_diag` |
| `lus_term` | The data of the core: ids, terms, the store and its readers (`Terms`, `StoreCopy`), the signature with `Builtins` and what it holds (the level context of each block, the formula of a class, the index of the rules of computation), the table of the names of the library (`library`), the children of a term (`children`), what a read notes (`read_set`), the tables the passes fill (`check::CheckInfo`, `check::Kind`), the formats of a problem and a certificate of 3.1 (`arith`), and the names of the integer and float types and operations. It evaluates nothing and searches nothing | `lus_image`, `num-bigint`, `hashbrown` |
| `lus_core` | The checker's logic over the core: values, evaluation, quoting, conversion, metavariables and their replacement (`zonk`), index unification, levels, classes, the layout of a type, the judgments on a type and the builders of their proofs, the strict evaluator, the translation of arithmetic, a node built again over new children (`rebuild`), the functions an operator stands for (`operators`), the components of a graph (`components`), and the passes over the core (`check/`) | `lus_term`, `lus_syntax`, `num-bigint` |
| `lus_decide` | The searches behind a decided hole: Omega (`omega`), Fourier-Motzkin (`fourier`), counterexamples (`model`), congruence closure (`closure`) and its proof terms (`proof`), the steps on contents (`contents`), `Full` (`full`), and the casts and functions of `congruence` it builds, closed over what they would capture (`closed`) | `lus_core`, `lus_term`, `num-bigint` |
| `lus_elab` | The module graph, the top-level names and the elaborator: source to core. It drives the passes, makes every diagnostic of the checker and of the kernel (`kernel`), and keeps and takes what it made (section 3.10) | `lus_core`, `lus_term`, `lus_decide`, `lus_kernel`, `lus_diag`, `lus_syntax`, `lus_cache`, `lus_image`; `lus_testkit` under the feature `testing`, which opens files in memory to the tests of other crates |
| `lus_kernel` | The second checker over the core | `lus_term`, `lus_image`, `num-bigint`; `lus_decide` in its tests only, to propose the certificates of terms they build by hand |
| `lus_image` | The bytes of a state of the checker, written and read back by field, and the hash of a content: BLAKE3 at 256 bits, with a context for each kind of thing hashed | `blake3`, `num-bigint` |
| `lus_cache` | The store of the cache of checking: rows of bytes under a key, pieces by the hash of their bytes, what is known of the files of a worktree, the locks of work in progress and the GC, in one SQLite file per compiler that every process of the machine shares. It knows bytes and hashes, never terms. An error of SQLite is a miss or a dropped write, never a failure of the run | `lus_image`, `rusqlite` |
| `lus_backend` | The lowering, the runtime IR, the layout, the C ABI, LLVM IR and the `clang` driver | `lus_term`, `lus_kernel`; in its tests `lus_kernel` under the feature `testing`, whose terms built by hand no kernel checked, and `lus_core` under `testing`, whose builder makes them |
| `lus_cli` | The command `lus` | every crate above but `lus_decide` |
| `lus_testkit` | Snapshot files, the `//~` markers of a failing file, the path of the repository, files in memory, a thread with a large stack, and the programs of the differential test | nothing |

`lus_term` and `lus_core` know no span and no file. Every term has an
origin number, and `lus_elab` maps an origin to a place. So the core, the
kernel and the backend answer with data, and `lus_elab` and `lus_cli` make
the diagnostics.

**The kernel depends only on the data.** `lus_kernel` depends on
`lus_term` and on no crate that judges, so it calls nothing above it and
searches nothing, and any crate may call it. Cargo holds this: a crate cannot name what it does
not depend on, and `lus_kernel/tests/lus_kernel/dependencies.rs` fails when
the kernel or `lus_term` gains a dependency outside its list. A function
of `lus_term` that the checker and the kernel both call is kernel code in
effect, so `lus_term` holds data and the readers of data only.

The kernel shares all of `lus_term` and nothing else of the checker:

- `ids`, `term` (`Term`, `Form`, `Binder`, `MatchData`, `BranchData`,
  `FixKind`, `Unfold`, `Written`, `PiClass`, `SortClass`), `store::TermStore`
  with `Evidence`, `signature::Signature` with `Builtins`, `GlobalKind`,
  `GlobalDecl`, `TypeConDecl`, and the level context of a block, `level::LevelContext`;
- `store::Terms`, what a reader reads of a store, which the kernel is
  generic over: the `TermStore` a run built, or the `StoreCopy` its thread
  holds (section 3.5), each read by its own code;
- `check::CheckInfo` and `check::Kind`, the tables of the passes, which it
  checks entry by entry;
- `children::children`, the children of a term with the binders they stand
  under, `read_set`, what a read notes for the cache, and
  `library::Known` with `Found`, the names of the library;
- the format of a problem and of a certificate: `arith::problem`,
  `arith::linear`, `arith::rational`, `arith::certificate`, and the atoms and
  sources a certificate reads, `arith::read`;
- the names of the integer and float types and operations:
  `integer::IntegerType`, `Sign`, `Width`, `Operation`, `Named`,
  `float::Precision`, `FloatOp`;
- `error::MAX_DEPTH`, the depth past which a walk stops.

It does not read `lus_core`'s values, evaluation, conversion, quoting,
metavariables, level graph, class computation, index unification, strict
evaluator, translation of arithmetic, layout, `depth`, `objective`, or any
pass of `check/`. It has its own of each, written from `lang.md` and not
from the pass of `lus_core` it mirrors, but for the translation of
arithmetic, which it does not need: a certificate holds its readings
(section 3.5). It
has no rule for `Filled`, `NoSize`, `Valid` or `Kept`: those are
definitions of the library, and a proof of one is a term it types.

## 3. The path of a program

```
source files
  -> lex + parse           lus_syntax. Per file, never fails: a tree and
                           its errors
  -> module graph          lus_elab::graph. Roots, the paths that reach a
                           file, no cycle, an order
  -> top-level names       lus_elab::items. Items, names bound from
                           modules, public
  -> elaborate             lus_elab::top. Source -> core, one definition at
                           a time, in order
  -> passes over the core  lus_elab::passes drives lus_core::check
  -> kernel                lus_kernel, on every definition that
                           elaborated. On a run with no error it checks
                           each module on a thread of its own as the
                           elaborator leaves it, and its yes is what the
                           lowering takes
  ------------------------------------------------ `lus check` stops here
  -> lower                 lus_backend::lower. From `main` and the
                           exports outwards, one walk of each function
  -> runtime IR            lus_backend::rir, verified
  -> LLVM IR text          lus_backend::llvm
  -> clang                 lus_backend::driver. Optimize, assemble, link
```

A program has three forms and no more: the AST, the core, the runtime IR.

The work of a command runs on one thread with a stack of 1 GiB, since
evaluation and conversion recurse to the depth limit, and the kernel on a
second one with the same stack (section 3.5). What it writes is printed
when it is done.

### 3.1 Parsing

`lus_syntax::parser::parse` reads one file into a tree and its errors. It
never fails: every input gives a tree.

`lus_syntax::lexer::lex` makes the tokens of the text, ending in one `Eof`.
Three dots are one token, `...`; the parser takes it once in the binder
list of the function type that is the whole type of an `external`, and
reads the string after `=` of an `external` as its C symbol (`lang.md` 2.1,
2.2).
A character that starts no token (LUS0002) and a string not closed on its
line (LUS0003) become an error token with a diagnostic beside it. When the
lexer reports one of the two, the file keeps the lexer's errors only, since
the parser's beside them would be the same cause; an unknown escape
(LUS0004) leaves the string whole, and a syntax error beside it is kept.

The parser is hand-written recursive descent with a Pratt loop for the
operators of `lang.md` 2.1. Three rules keep any input from making it
panic, loop or run out of stack:

- every loop consumes a token or stops;
- nesting is counted: an expression, a block, a pattern, a prefix, a
  bracket, an `as`, and each step of a chain of postfixes or operators is a
  level. Past 256 levels (`MAX_DEPTH`) it reports LUS0007 and gives the
  statement up;
- an error unwinds to the statement it is in, which is skipped to its `;`,
  so a statement reports at most one syntax error. A constructor of a
  `type` is the one exception: an error there costs that constructor only.

An error found at the end of the file is reported at the end of its last
token, never on a line past the file's last.

The tree (`ast`) is flat: nodes live in vectors and refer to each other by
ids, each a `NonZeroU32`, and a list of children is a range into a side
vector. `Ast::children` gives the children of a node, and `scope` gives the
names a node binds and which of its children stand under them, so the scopes
of 2.1 are written once and every walk with a scope reads them. The
interner (`intern`) makes each name of the run a `Symbol`; one interner
serves the whole run. `print` writes a tree as S-expressions with no spans,
for `lus dump ast` and the snapshots.

### 3.2 Modules and names

`lus_elab::graph::load` is `lang.md` 2.9 read as an algorithm. A root is a
name and a directory, given by `--root NAME=DIR`; two roots of one name or
of one directory are LUS1013 (`root_clash`). A path whose head is the name
of a root, where nothing of the file hides that name, reaches a file:
`std.array_list` is `array_list.lus` of the root `std`, and `std.collections.array_list` is
`collections/array_list.lus`. `root_paths` finds those paths in a tree, with the
scope of each, and holds its work in a `ArrayList`, so a file nested as deep as
the parser allows is read. Each path is an edge. The walk is depth first: a
file is read when it is first reached, and the modules it reaches are taken
in source order. A module reaches `std.prelude` and `std.fixed_integers` without
writing so, first; the prelude reaches nothing, and the fixed integers module the
prelude only. With the root `std` given, a file that writes a step of 2.10
reaches `std.memory` too. A path that reaches no file is LUS1002, and a
module reached again while it is on the stack closes a cycle, LUS1003. A
name a top-level pattern on a module binds hides a root, and whether the
pattern binds it is known only once that module is read: the graph is read
again without each name the pattern turns out not to bind, and each turn
adds a name, so it ends. Files come through the trait `Files` (`files`):
`DiskFiles` for the command, a map in memory for the tests, and `Overlay`,
one file in memory over another, which the command uses to put the module
`std.target` it writes for the target of the run (`lang.md` 6) at
`target.lus` under the root `std`. Its identity starts with a NUL, which
no file of the disk has, and no directory lists it. A file larger
than 2^32 - 1 bytes is not read, since a span is a `u32`.

`lus_elab::items::collect` names the top level of each module, in the
order of the session (`lang.md` 2.2 and 2.9): its items, the names it binds
from other modules, and what is `public`. A definition whose value is a
module, `array_list = std.array_list;`, and a name a pattern on a module takes, `(Pointer,
read = rd) = std.memory;`, bind that module or that name and are no item.
`Session::lookup` says what a top-level name reaches: a name of the file,
then a `public` name of `std.prelude` and `std.fixed_integers`, so a name of the file
hides one of the prelude. The result is the `Session`: every module in the
order of `lang.md` 8, with its tree, the modules it reaches and its state.

A module is a value the resolver knows. A name bound to a module binds
nothing in the core, so the core and the backend see no module.

### 3.3 Elaboration

`lus_elab::top::elaborate` walks the modules in order and the items in
source order. Each item gives at most one error. A definition that fails
keeps its declared type and no body, so what mentions it is still checked.
With no declared type it is absent, and what mentions it is listed as not
checked.

Elaboration is bidirectional (`expr`: `check` and `infer`). Everything goes
through `Ctx` (`ctx`), which owns the core's `Cx`, the locals, the
metavariables and the side tables.

| Work | Module |
|---|---|
| The walk over modules and items, one statement until its recursions end, the end of a definition | `top` |
| What a name or a `.name` reaches | `names`, `lookup`, `path` |
| Which binders are implicit, and how a call writes each binder (roles) | `function`, `roles` |
| Calls: binders matched with arguments, unknowns made for what is left out | `call`, `tuple`, `lambda` |
| Unification: conversion with a handler that solves unknowns, and the equations that wait | `unify`, `unify/rename` |
| Blocks, bindings, writes to locals, what a change leaves a block with | `block`, `changes`, `opened`, `pattern` |
| `match`, index unification, the hypotheses of a branch, where paths meet | `matching`, `meets` |
| `loop`, local functions, fuels | `loops`, `fix`, `measure`, `measure_search` |
| A local function a block binds by its name with a key, a `Type` binder or a result `constant U`, lifted to a definition: the locals it names, closed over the locals their types name, become its first binders by a renaming of its terms (`lus_core::weaken::rename`), a `Fix` of it calls the definition instead of itself, and a call of its name is a call of the definition with those locals first (`function::lifted_callee`). A recursion of it no measure proves is given a fuel at its expression, as the statement's own definition is | `function`, `call`, `top` |
| `type` definitions, some-types | `inductive`, `some` |
| Literals, operators, string literals and the bindings they are hoisted to | `literal`, `operator`, `hoist` |
| Memory: `Part` literals, `.pointer`, `.dereference`, a local with an address, reads and writes | `memory`, `content` |
| Tokens: what a body holds and the search for the one a `tracked` binder asks | `tokens`, `tokens/scope` |
| Moves: the cut, mend, split or join the search asks for | `moves` |
| A request whose address is a `match` | `cases` |
| Facts of tokens | `facts` |
| Casts between equal types (3.4), and the casts and congs the checker writes, closed over what they would capture | `equal_types`, `bundled` |
| Holes and their hypotheses | `holes`, `hypotheses`, `reads` |
| `constant`, bindings of type `constant T`, keys, closed computations | `constant` |
| A call of a function whose result is `constant U` | `checker_call` |
| Static cells, devices | `statics`, `devices` |
| `public` signatures name `public` things | `pub_signature` |
| The passes over the core, driven a module at a time, and their errors | `passes` |
| Errors to diagnostics, the dumps | `error`, `closest`, `print`, `dump` |

**Implicit arguments.** Whether a binder is implicit is read off the text of
the signature, never off what unification found, so a call is written the
same way wherever it stands. A binder a call leaves out is an unknown, a
closed function of the locals in scope.

**Tokens and moves.** A binder declared `tracked` that a call leaves out is
a request. The search of `tokens` reads the scope as a set, never guesses
and never goes back: exactly one candidate answers. It never changes a
token. Where a request needs one cut, mended, split or joined, the search
stops with a move. `moves` undoes the elaboration of the statement, writes
the move in front of it, as a call of a `tracked function` of `memory.lus`
or `device.lus` or as a built-in form, and elaborates the statement again.
So the core and the kernel check a move as they check any call.

**The token search by an index** (`tokens::scope::Index`). A request does
not read every local of the body. `Ctx` keeps the places of the locals that
hold a token not used, by the former of each token, the places a fact of a
former may stand in, and the uses by local. A local is read into it the
first time a read meets it, and what was read is kept with the local. A
place whose tokens are all used leaves it, a truncation cuts it, and an edit
in place reads the local again. A local whose read stood on an unknown or a
definition is read at every request. Where the scope goes back (a rewind,
a scope entered again, a new definition) or a use is taken back, the index
is made again at the next read. A read for an error still goes over every
local.

**The rows of a `match`** (`matching::rows`, `lang.md` 2.6). A `match`
with an or-pattern, or with a row that tests inside a field followed by a
row that takes the same constructor, goes through two passes over its rows;
any other is elaborated one level at a time as before. A row is the
patterns it still has to test, each on a column: the scrutinee, or a field
a split opened. The plan opens the tree without elaborating a body: it
counts the leaves of each row, keeps the first value no row takes, and,
for each row, the names it binds with their types at its first leaf, written
at the depth of the `Match` under the names before them. Then the body of
each row with two leaves or more is elaborated once, at that depth, with
the names as `Bound` locals and against the motive at the scrutinee as it
is, and the build makes the tree: each split is a `walk` of its own, a
branch for each constructor a row names, with its fields as locals no
source name reaches, and the catch-all for the rest. A leaf of a row
reached once binds its names as `as` binds one and elaborates the body
there; a leaf of a shared row is a copy of the elaborated body, `Let`s of
the names around it renamed past the locals of the leaf, after a check
that each name has the type the body was checked with. The copies are kept
on `Ctx` (`note_join`) and, once the body is zonked, found again in it
(`matching::joins_after`) and written to `CheckInfo::joins`. The
hypotheses of a shared row (`rows::hypotheses`) are its parameters before
its names: the plan asks each one quietly at every leaf of the row, inside a
`probe`, and keeps those every leaf proves; the copy binds the proof the
leaf asks again. A split whose first catch-all row is done and has
hypotheses gives each constructor that fits a branch of its own
(`rows::each_constructor`), in the plan and in the build alike.

**A request whose address is a `match`** (`cases`, `lang.md` 4.6). The
request is answered under each constructor of the scrutinee the address is
stuck on, up to eight scrutinees. A local that nothing defined is split on
as it is: each branch defines it as its constructor. Any other scrutinee is
first bound with no name in front of the statement, and the split is on
that binding. The split is a move: the statement is undone and elaborated
again under it. A function the scrutinee holds is written again with each
`match` in its body on a binding of its scrutinee, with its type
(`cases::rebound`). The `match` joins the tokens the branches leave, each
with the type every branch gives it.

**A path that gives an `Exited`** (`lang.md` 2.6). `block::exited_end`
writes the end of such a path as the `match` with no branch on the
`Exited` it gives, after the calls bound in front of it, at the type the
place asks, the tuple of the hidden states where a loop or a `match` gives
one. The passes over the core, the kernel and the lowering then read it as
any `match` with no branch: it agrees with any usage and any tokens, and is
`unreachable`. The end of a path is asked of the tokens it leaves only once
its value is made, so such an end is asked nothing. The cells of the locals
end before the value is made; only where ending them fails is the value
made alone, and kept when it is such an end (`memory::end_cells`).

**Facts of tokens.** A fact is the result of a `tracked function` that
`memory.lus` declares. `facts` states it by writing that call in front of a
statement, as a move is written. Nothing is assumed that the library does
not declare.

**Problems that wait.** A problem that needs an unknown solved waits on
it (`Ctx::wait_on`), as Agda postpones a constraint on a meta and Lean a
problem until `synthesizeSyntheticMVars`. It names its blockers, the
unknowns that wake it, and the statement it waits on. `Ctx::settle_waiting`
tries again each problem one of whose blockers is solved where a statement
settles its requests; a problem tried may wait again on what is still open.
Where the next statement of the block starts, or the block ends, each
problem of that statement takes its default, and where the definition ends
each one left does. Where a question is stuck on an unknown, every problem
takes its default and the question is asked again, as Lean takes its
default instances: today a `match` that cannot tell which constructors fit
(`matching::probe`). A checkpoint keeps the list whole, so a problem
undone is no longer in it. The one problem today is an erased field of a
mend that waits for the statement after it (`lang.md` 2.10): woken, it is
what that statement fixed, and its default is the field of the shell. The
mend is then decided and checked where it stands, once its body is
elaborated (`moves::checked_after`).

**The end of a definition.** `top::define` ends a definition in this order.
Steps 2 to 7 are `Ctx::end_of_definition`.

1. `constant::settle`: the literals whose type waited are typed
   (`literal::settle`), then every `constant`, binding of type `constant T` and
   call of a function the checker runs that waited is run. What it runs
   never reads a proof. One stuck only on a key stays as it is written, and
   each instance computes it.
2. The last requests for tokens are asked, and a problem that waits on an
   unknown takes its default.
3. A literal whose type still waits is typed by what the definition fixed,
   or is LUS2002.
4. The equations that wait are tried again, and the pinned step of 2.3 is
   taken. An equation the step applies to was tried first-order already
   when it came to wait (`Unifier::wait`): its arguments were compared
   pairwise under a mark of the metas and the level graph, and kept only
   where every pair converted.
5. The casts that waited are settled.
6. A measure is searched for each recursion that owes one
   (`measure_search::run`).
7. The holes left are decided.
8. The types given where `c Type` is expected are checked by class.
9. The keys are checked (`constant::check_keys`).
10. The body is written with every unknown replaced, and an unknown nothing
    solved is the error of its hole. A mention of `main` is LUS2041.
11. A value that is a call of `memory.static` makes a cell
    (`statics::define`), and the definition ends there.
12. Closed computations are asked their `constant`
    (`constant::closed_computations`, over `lus_core::check::closed`),
    and a top-level value that is no function is run
    (`constant::top_level_value`). A ghost, a definition of class `ghost` and
    a function the checker runs skip this step.
13. The body is set, and a top-level value of class `linear` or `tracked` is
    refused.

**What a finished definition keeps.** On the command line's run
(`top::elaborate_each`, `Ctx::compact_definitions`), each finished
definition cuts the store back to its mark and writes again what the
signature reaches of what it made (`TermStore::cut_back`, `Tail`,
`Signature::relocate`), and its unknowns lose their solutions. The sites of
its holes keep where they are and which unknown, and the unknowns let go of
their environments. A run whose reader reads the unknowns or the sites of
holes after it, as tests do, keeps the store whole.

**Holes.** A hole reads its hypotheses where the `_` is written. It is
decided at the end of the definition, so that unification fixes its type
first (`lang.md` 3.1, "When"). A hole whose type is fixed is decided earlier
where the checker needs it, and the answer is the one the end would give:

- in a value the token search compares, the proof of an argument of a call
  (`Ctx::decide_holes_in`);
- in a goal the checker asks where it stands, or in a hypothesis of it
  set aside because it mentions the hole (`Ctx::decide_hole_here`);
- in a `type` written in a block, at the end of the `type`: its former is
  closed, so what its holes read is known before it is made.

The checker asks goals of 3.1 and 3.2 of its own where it stands, with the
hypotheses in scope there (`Ctx::ask`): the bound of a read, what a move
or a fact needs. A proof is the term a hole of that goal written there
would be filled with.

**What a hole reads first** (`holes::Decide::rings`). A goal is decided
under every hypothesis in scope (`lang.md` 3.1), but it is tried first
under two smaller scopes: the facts that mention a variable of the goal,
then every fact the goal reaches through a chain of facts that share a
variable. A definition in force is an equation between its variable and
those of its value, and a link of such a chain. A ring is tried only where
it has more facts than the one before and fewer than the whole scope, and
a goal that mentions no variable, such as `Empty`, reads every fact at
once. What fails under the rings is decided under the whole scope, so the
answer is the one the rule gives: a goal that only a contradiction among
facts it does not reach proves is still proved.

**What a hole unfolds** (`holes::closing`). A decided hole is a goal closed
over the locals it reads, with every definition a branch made unfolded. It
unfolds a definition only where its goal, the proofs it holds or the types
of the binders it keeps reach it, directly or through the definitions they
name in turn (`holes::reach`). A name nothing reaches stays a variable, so
a scope with a name for each statement before it costs a hole what the hole
reads. Where the definitions it reaches name each other in a ring, every
definition is unfolded, as before. The site of each hole moves each name in
scope under the binders of its unknown (`hypotheses::refinements`); a name
moved under the same binders before it is kept (`Ctx::moved_names`) and
taken again by the next site, and a checkpoint drops the ones moved after
it when the context goes back to it, since such a value may name a term the
rewind takes back.

`holes` picks the procedure by the head of the goal and stores the evidence
in a `Decided` term: the closed goal, the hypotheses it read, and the
evidence. A fact in scope that is the goal of `Valid` or `Kept` is the
proof. When a limit of the reading left a note and the goal is not proved,
the hole is LUS9002, "a limit of the checker kept this hole from reading
what it needs: the goal is neither proved nor refuted", with the note and
no counterexample (`holes.rs` `not_decided`).

| Goal | Procedure | Evidence |
|---|---|---|
| `NaturalLessOrEqual`, `NaturalLess`, `Equal` over numbers, parts and sizes, and `Not` of one (3.1) | `lus_core::arith::translate` reads the atoms and the sources; `lus_decide::omega`, `fourier` and `products` search | the certificate with its atoms and sources (3.5) |
| `Equal(T, ..)` at another `T` (3.2) | `lus_decide::closure`, then `proof` | a term of `transitivity`, `symmetry` and `congruence` |
| `Full(content)`, contents of arrays (3.1) | `lus_decide::contents`, `full` | a term over lemmas of the prelude |
| `Filled(value)` (3.1) | `lus_core::filled` | a term: lemmas of the prelude, `held` of a value in hand, computation |
| `NoSize(T)` (3.3) | `lus_core::check::nosize` | a term: `.Reflexivity` where `size(T)` computes to 0, or a fact in scope read at the arguments that make `T` |
| `Lexicographic` (2.8) | one of its two cases | a term: the constructor of the case and its proof |
| `Valid(T, bytes)`, `Kept(T, bytes, part)` (3.5) | `lus_core::valid` says yes or why not; `lus_core::valid_proof` writes the proof, and at an array over numbers the hole writes `array_of_plain_is_plain` of the proof at the element, under the binders of `Plain` | a term: the value the bytes are and a proof of each field |
| `Splits` (3.7), `Objective` (3.8), `NoMask` (4.8) | a walk over the type, in `lus_core` | nothing: whoever checks it walks again |
| `NaturalLess(depth(P), level)` (3.6) | `lus_core::depth`, then 3.1 for each bound | one evidence for each bound |

A term the checker writes stands under the binders of the goal and is
typed against it, as any term is. The decider of a goal form stays beside
its builder: it says where a goal fails, and the builder writes what its
run amounts to. A part of a proof that is a goal of 3.1, a length or the
bound of an address, is a hole of 3.1 inside the term.

The translation of 3.1 is exact or weaker than the truth: a term it does not
interpret is an unknown number, and a hypothesis it cannot read is dropped.
That can lose a proof and never makes one up. Every certificate is run
through the kernel's checker of certificates, `lus_kernel::certificate`,
before it leaves the search, and every counterexample is evaluated against
the problem.

**Names** (`indices`, `lus_core::eval::Names`, `lang.md` 4.2). Where a
statement ends, each index of a token made since the last look that is
built over another, a constructor with a field of its own type (`.Prepend`,
`.Successor`) or a call that gives a value of such a type (`with_last`, `append`), is
bound to an erased local, a name. A name is the identity of a value, not a
variable inside values. `Cx` keeps the value of each name by level and by
identity (`Cx::named`). `quote` with names on (`Cx::with_names`) and the
renaming of a solution write the name where they meet that very value;
every other reader reads the value as it is, so no rule changes.
Conversion holds two values of one identity equal, and the pattern
unifier reads a named value as the name's variable. The mark of what was
looked at goes back with the locals, so the tuple a `match` leaves, which
stands where its branches' locals stood, is looked at too: the trace after
a `match` is named as one step over the name before it.

The table of names is kept by state: each name given or taken back is one
node over the state before it, and is never changed, so a state is a
number, and a saved stack of definitions keeps the number. Going to
another state takes back the nodes to the state both come from and gives
the nodes from there, as the rerooting of a persistent array does
(Baker; Conchon and Filliâtre). Nothing is cut at a rewind: a scope entered
again may give names in an older state while the newer one is saved.

**The finder of a trace** (`trace`, `lang.md` 4.2). The proof that a
`Host` is at `append(did, done)` is built from the layers of the trace held,
innermost first. Each layer's proof and the list in front so far are bound
in turn (`trace::layers_out`), and the list is a name while the layers
after it are written, so the proof of a trace of many layers is one binding
of each and not each list written again at every layer. A request a cast
answers gives its unknown the term written (`Unifier::solve_written`), not
the value read back from it, which would walk as a tree what the proof
shares; the unknown is solved where it was made, under the rule a solution
by comparison follows, and the waiting equations are tried again.

**Unknowns by reference** (`lus_core::meta`). An unknown refers to its
scope instead of copying it. The scope is a tree of nodes, one per binder
the elaborator brings into scope (`Ctx::push`), each with its parent,
level, name, type, mark, and whether a solution may name it; a jump
pointer finds the ancestor at a level in logarithmic steps. An unknown
keeps the node of its innermost binder, its depth, the environment as it
stood, and its type written in its scope: making one is constant in the
scope. `Term::Meta(m)` alone is `m` read in its own scope. `Term::MetaIn(m,
args)` is `m` read elsewhere, with one value for each level a solution may
name, and `Elim::Scope(args)` is the same on a value, only ever the first
elimination of a `Flex`. An environment knows which scope it is, so
evaluation tells in logarithmic steps whether an unknown reads its own
scope (`MetaStore::reads_own_scope`). A solution is a term at the depth of
the unknown's scope, and its value is that term evaluated where the unknown
was made. A reader that wants a function type over the scope, a decided hole
or `lus_decide::closed`, gets it from the tree (`meta::closed_type`).

**Termination.** A statement is elaborated with no fuel first, and the
structural check (`lus_core::check::recursion`) runs on what that made. Each
recursion it refuses is given a fuel, the context goes back to a checkpoint
taken before the statement, and the statement is elaborated again, until the
check refuses nothing new. The fuel of a measure `m` is `Accessible(Natural, NaturalLess, m)`,
started at `every_natural_is_accessible(m)`. `measure_search` tries a fixed list of candidates
and takes the first that goes down at every self call. When none does, it
fills a table, lazily, of each candidate at each call: goes down (the
decrease hole of that call alone, under the candidate) or stays (its two
sides convert), and picks columns greedily as GuessLex does. An order of two
or more is kept by its candidates' places, and the statement is elaborated
again; that attempt's `measure_search::begin` makes the measure over the
order (`measure::ordered`) and solves its unknown at once. No candidate and
no order is LUS5005.

A cycle of forward declarations is ordered across runs
(`cycle_order`, `top::elaborate_all`). After a run, `top::found_cycles` takes
each cycle the items read off the text, splits it by the mentions of the
bodies, and asks the structural check of each part. A cycle it refuses is
elaborated in the next run with each member fuelled and its measure an
unknown, and each call of another member asks one decrease hole for each of
the callee's candidates (`cycle_order::member_call`); the end of the member
fills its table instead of choosing (`measure_search::fill_table`), and the
statement fails. `Cycles::solve` picks the columns, one candidate of each
member at each place, and the run after gives each member `name#fuel`,
declared at its forward declaration (`measure_search::member_function`): the
members call it with `below(y, p)`, and `define` makes the member's `Fix`
its body (`cycle_order::lifted_body`). A cycle with no order is elaborated
once more as written, and the structural check reports it (LUS5001).

The cache keeps the orders of a run whose cycles passed, by the cycles the
text has (`cache::keep_cycle_orders`), and the first run of a later check
asks for them (`Cycles::from_hints`), so it is the run that gives the fuel.
A hint the run refutes, a cycle still refused or a member that failed, is
dropped and the three runs are made. Each run tells the cache what it adds
to a member's statement (`Ctx::statement_mode`), which the statement's key
reads, so no run takes the record of another.

**Instances of a cycle.** After the structural check of a cycle,
`lus_core::check::expansion` builds the graph of its instance binders (keys,
`Type` and family binders, read with `check::chosen`): an edge at each
argument that is the caller's binder, a growing edge from each binder any
other argument mentions, and a variable of the body read through the `let`
or the scrutinee that bound it. A growing edge inside a strongly connected
component is LUS6004 at its call (`lang.md` 2.15). The function the checker
makes of a body whose measure it infers is the definition: its binders are
the definition's, and each of its own calls passes them on at their place.
A cycle refused there is skipped by the walk of the orders of atomic
instructions (`check::order`), whose instances it would never finish.
`lus_kernel::expansion` checks the rule again for each global.

**`constant` and functions the checker runs.** `constant e` keeps the term written
and its value form (`Term::Const`). `lus_core::strict` runs the term: an
argument is a value before the call, a tail call is an iteration, what is
erased is not run. A `constant` whose term is closed and holds no unknown is
run where it stands (`constant::settle_now`), so what reads it after reads
its value form; any other waits for the end of the definition. A binding
of type `constant T` with no `constant` written is computed the same way.

A result `constant U` stands only on the type of a top-level definition or of
a declared function (`lang.md` 2.15): `top` names those as the item's own
functions (`Ctx::set_own_functions`), and on any other function type it is
LUS2018. A call of such a function is run as a `constant` is (`checker_call`),
and may not stand in the body of a loop that runs or in a branch of a
`match` on a value of the program. Its body is run by the checker alone,
so no call in it is asked a `constant`. `memory.static` is the one such
function that is not run: it makes a cell.

`lus_core::strict::memory` is the checker's memory: the cells such a run
makes, where an address is a symbol and not a number, and where `read` and
`write` of `memory.lus` have their equations.

**Universe levels** (`lang.md` 1.4) are generalized once for each block,
when its last statement ends (`generalize::close`). A block's statements
are found by the transitive rule of 1.4 (`items`); a block still open is
handed to neither the passes nor the kernel until it closes (`top`).

The checker keeps a level graph of its own (`lus_core::level`) for what
elaboration chooses: the solutions of level unknowns, and the names of a
block's levels at its end. The levels of the types the checker wrote in a
block's terms, the goals and the hypotheses of its decided holes too, join
that graph before the levels are named at their least
(`lus_core::check::written`), since naming a level at its least needs its
bounds from below. A level of another block names no level of the block
there. The context the checker writes into the signature
(`lus_term::level::LevelContext`) holds its choices, which the kernel
reads: the levels, the inner levels and the mark, the levels only a proof
names (`held`), and the variance. Its `edges`, `within` and `aliases` are
the checker's own reading of its graph, which later mentions in the
checker instantiate; the kernel reads none of them.

A block has one context for each set of levels its members write: a
mention of a member writes the levels the member's own type names and the
**mark**, a level of the block that stands for the mention. Every other
level of the block is an **inner level** of that mention, made the first
time a rule reads it at the mark, with the constraints of the block and
every unread inner level read through. Elimination of the unread levels is
exact for constraints `x + k <= y`, so the order of reads changes nothing.
Two marks that conversion finds one term are linked, and read one inner
level each. A level only a proof names, a decided hole, an `ap`, the
proof a cast is along or the body of a lemma, is listed in `held` and read
through as a level no term names, since no rule reads a proof (`lang.md`
1.5); one only a lemma's body names is no inner level, since no mention
reads it.

A mention writes an instance from when it is made, the checker's as the
program's (`lus_core::make`): where a level graph is at hand its levels are
made there, under the checker's context, with the mark noted; where none
is, as in a rule of evaluation, `Cx` names them, and the graph gives them
their levels the first time it reads one, as it gives an inner level its
level. The terms of a declaration are read at the instance of the mention
that reads them (`eval::read_former`, `eval::read_ctor`); as written they
stand at the levels of their own block (`own_params`, `own_fields`). There
a mention of another block that has a context and writes no instance is a
fault of the compiler, LUS9003. The graph notes each mark and each inner
level made at a mark, and an entry keeps those its statement noted.

### 3.4 The core and its passes

**The core.** Terms live in a store and name each other by id. A `Term` is
16 bytes, which a test asserts. A node with no list of its own, a variable,
a global, a projection, a literal number, an unknown, is shared: adding one
equal to a node of the store, at the same origin, gives back that node
(`TermStore::add`), and a leaf the checker makes has a slot of its own. A
node that holds a list of its own, a call, a function, a tuple, a `let`, a
`match`, is made anew at each add, and so is a node made apart for what an
overwrite writes later (`TermStore::add_apart`). Functions, calls
and tuples are n-ary. Beside each node the store keeps a summary, made at
the add from the summaries of its children (`store/summary.rs`), as Lean 4
keeps one in each `Expr`: whether it holds an unknown, one more than the
largest index it names, and the indices below 32 it names. `zonk`, the
search for an unsolved unknown and `strict::free_variables` stop at a node
whose summary answers. A node made apart may be overwritten, so its summary,
and that of every node above it, says nothing. Evaluation (`eval`) is
normalization by evaluation with glued values: a call of a definition
keeps the call as written and its unfolding. Conversion (`conv`) is one
traversal and is unification too. The values of one definition live in a
region of their own (`region`), given back whole when the definition ends.
Every chunk of every region lies in one range of address space the process
reserves once and maps page by page, so a part a value shares is a 32-bit
offset into that range, as pointer compression in V8 keeps the heap: a
value is 28 bytes aligned at four. A chunk given back is kept in memory for
the next region up to 64 MB, and returned to the system past that. A closed
number of more than 1024 bits is kept once in its region: the library's
`length_of` divides by 2^65536, and a `div` the checker unfolds on a
numerator that is not closed takes the predecessor of that divisor anew
each time.
A local function and a `loop` are one term, a `Fix`, and an `unbounded` one
is opaque. The hypotheses of a branch are erased binders after its fields.
The forms of memory the language has built in are `Term::Form` (section
4.1). A `constant` runs on a strict evaluator of its own (`strict`), with a
memory of cells and the allocators of `memory.lus` (`lang.md` 2.15).

**The passes** are in `lus_core::check`. They read core terms, change none,
and answer with data: what they infer goes into `CheckInfo`, and what they
refuse is a `CheckError` with its code and what it shows (`lang.md` 8).
`lus_elab::passes::run` drives them a module at a time, in the order the
modules resolved in; `lus check` and `lus build` run them on each closed
piece of a module as the elaborator leaves it (`passes::part`, section
3.5), so that the kernel can check it. Types are grouped by the mentions in
their fields, definitions by the mentions in their bodies. A group is a cycle of forward
declarations, or one declaration, and groups run callees first: a mention
outside the group is read from the tables as they stand.

Positivity (`positivity`, 2.4) runs over each group of types and fills the
table of positive parameters. Then each group of definitions runs these
passes, in this order:

| Pass | Module | What it does |
|---|---|---|
| Recursion | `recursion` | Finds, for each member of a cycle and each local function or loop, the list of parameters it decreases on in lexicographic order, and writes it; a loop name is called in tail position (2.8, 2.14) |
| What may not end | `ends` | Fills the table, with the rank of each yes (2.8). Raises nothing |
| Actions | `action` | Which definitions are actions (rule 6 of 1.3): by a binder or a result declared used once, by a mention of an action where it runs, or by a call through a parameter or a field of a key whose type takes or gives a value used once. Fills the table |
| Kinds | `erased`, `function_type` | Whether each definition is erased, tracked or runs, read off its type alone (1.2). A `ghost function` written to run that hands over a value with a size is LUS6001 |
| Held | `held` | For each definition that runs, the minimal sets of its `Type` binders that, all of class `ghost`, erase what it hands to an extern at a binder in the program or matches on with two arms or more, through its calls too, found by asking the class of the type read with those binders as `ghost Type`; written into `CheckInfo::held`. A call whose `Type` arguments erase a set of its callee with no binder of the caller left is LUS6008 (5). A `match` on a type that names a key gives no set, since the key may leave one arm at an instance. A cycle is read again until no set changes. The kernel checks that the sets cover each read (`instances`): a set more only refuses more calls, so it needs no rank |

A pass infers; none only checks. The uses of every binder (1.1, 1.3), what
is chosen at compile time (2.15), what stands while an invariant is open
(4.8), what a lambda captures (2.5, 3.8) and the orders of an atomic
instruction (4.10) are checked by the kernel alone, and its refusal is the
writer's error (section 3.5). `chosen` says which binders are chosen at
compile time, `order` which orders an instruction admits, and `count`
the class a field is held at: the elaborator asks them as it builds.

The other modules of `check` are asked. `typing` finds the type of a
position for the passes; it compares only the hypotheses of a branch
against what the branch owes (2.6) and the elements of a list against their
type (2.10), since the elaborator compared and the kernel compares again. A
body is checked once, generic in its keys (`lang.md` 2.10, 2.15), and the
backend enters the branches of its copy for each key's value. Substitution
keeps a typed term typed, so `typing` is stable under it. Under the value,
index unification can go further than in the body: an equation the body
kept open is split, and some of its parts, or all, now hold. So a written
hypothesis is read as the unification reads the equations of the branch:
each part whose two sides convert is dropped, two applications of one
constructor, or two tuples, are split into their fields, and the first part
that does neither stops the reading. What is left has to be exactly what
the branch owes now; where nothing is left and every equation held, the
written equations stand for the `Equal` of the constructor. Where unification
now refutes the constructor, the answer is `CoreError::Unreachable`, not
`Malformed`: the branch cannot be reached in that copy, and the lowering
may drop it. `tokens` gives the type of each form of memory. `nosize` is
the judgment of 3.3, which `usage` and `erased` ask, and the backend asks
of a closed type. `closed` says what the checker can compute and what has
to be written `constant` (2.15); the elaborator asks it at the end of each
definition (LUS2028). `lus_elab::alias` fills, for each `Pointer` parameter,
whether every use of the cells behind it goes through it, whether anything
writes through it, and whether the function holds its cell from entry to
exit, with the kernel's own walk of a body (`lus_kernel::alias`); the
backend reads the table.

Classes (`lus_core::class`), objectivity (`objective`) and `depth` are
judgments on a type that passes and holes ask. `NoSize`, `depth`, `Splits`, `Objective`
and `NoMask` read the formation of a type through one walk
(`lus_core::walk`). `layout` computes the layout of a type (section 4.3);
`valid` and `valid_proof` decide `Valid` and `Kept` and write their proofs,
and `filled` writes the proofs of `Filled` (`lang.md` 3.1, 3.5).

`CheckInfo` holds the tables of the passes: the kind of each definition, what may not end, which
definitions hold what may not end in their value or in what they give back, which fields of a
constructor only code that runs calls, and the positive parameters of each
type former; and the certificates of each definition and of each local
function and loop (below). The two tables of what may not end are filled
together, in one least fixpoint over each cycle, so no depth bounds how far
a record is read. The kernel checks the kinds, both tables of what may not
end and the positive parameters against its own reading, and
the backend reads the kinds, what may not end and what the optimizer is
told. The table of actions
is kept in the signature, since evaluation reads it: a call of an action is
no term and never unfolds. The kernel checks it too.

**The tables the kernel checks.** The kernel searches nothing (section
1): where a rule asks for a fixpoint or a choice, the checker writes the
answer, and the kernel checks each entry once, against the entries its rule
reads, with one general checker (`lus_kernel::tables`).

- **A least table** says yes of a node when the node has a reason of its
  own or rests on a yes. The checker gives each yes a rank, the order it
  was set in within its group, so what it rests on was set before it. The
  kernel checks it is closed (a reason that holds needs a yes) and that a
  yes has a witness: a reason of its own, or a yes it rests on that stands
  in another cycle or has a lower rank. So no yes rests on itself, and the
  table is the least. These are what may not end and the records that hold
  it, with one count of ranks for the three (`ends`), and the actions
  (`action`). A wrong yes changes what evaluation unfolds and what the
  backend lowers, so both ways are checked.
- **A greatest table** is checked as a post-fixpoint: each yes holds with
  the whole table assumed, and a no is always allowed, since it only
  refuses more. These are the positive parameters of a type former and the
  polarity of a definition that calls itself and gives a type (rule 9 of
  `lang.md` 2.4), which the checker writes when it checks the definition's
  own group (`positivity::fill_polarity`), and the polarity of each local
  function that gives a type (`FixCertificates::polarity`), read with the
  values it was made with as variables; the kernel checks a local
  function's table the first time a walk reads it.
- **The positions a recursion decreases on** (`lang.md` 2.8), a list for
  each member of a cycle (`Certificates::decreasing`) and for each local
  function or loop (`FixCertificates::decreasing`), in lexicographic order.
  The kernel walks each body once with its parameters read at its list, and
  checks each call against the callee's list. The checker finds the lists
  as Lean's `GuessLex` does (Bulwahn, Krauss and Nipkow, TPHOLs 2007): for
  the calls left, any column, one parameter for each member they involve,
  under which every call left passes the parameter itself or a piece and one
  passes a piece; the calls that pass a piece are dropped, and the search
  goes on until none is left. Dropping calls only frees the next column, so
  the greedy choice finds lists whenever some exist. A column is found by a
  search over the members, each choice checked against the calls between
  members chosen; each step counts as work of the definition (LUS9002).
- **What the optimizer is told** of each `Pointer` binder of a function
  (`lang.md` 5): its summary, or nothing. The summary of a binder rests on
  the summaries of the callees its address reaches, so each carries a rank.
  The kernel runs the same walk (`lus_kernel::alias::faithful`) with the
  summaries of the table, those of its own cycle only where their rank is
  lower, and requires the summary written. The checker asks that walk of
  each binder of a group, callees first; a callee of the group whose answer
  is still being found reads nothing, so a cycle of calls says nothing of
  the binders it goes through. A binder the table says nothing of tells
  the optimizer nothing, which is always sound.

A cycle of forward declarations is read again with a member that turns out
an action marked from its declaration on, so that a definition elaborated
before that body binds its calls (`lus_elab::top::note_late_action`): the
table is the least one over the cycle (rule 6 of `lang.md` 1.3), and
actions only grow, so the reading ends.

### 3.5 The kernel

`lus_kernel::check_program` is given the store, the signature, `CheckInfo`
(the answers of the checker it checks: the kind of each definition, what may
not end, the positive parameters), the definitions in the order they were
elaborated, which name is the `self` of a some-type, and which definitions
are `main`. It infers nothing, adds no term and searches nothing. It
answers yes, or at most one refusal for each definition: the term it
stopped at, the definition, a reason, `Why`, one case for each rule it
checks (53 cases), and for a rule of the program the error the writer is
shown, with the data of its row of `lang.md` 8.

**Whom a refusal blames** (`Why::blame`) decides what the writer sees
(`lus_elab::kernel`, `lus_elab::passes::report`):

- a rule of the program that the kernel alone checks: the writer's error,
  under that rule's code;
- something the checker wrote, a term, a table, a certificate, a level, a
  kind: LUS7001, a fault of the compiler;
- a limit of the kernel: LUS9002.

The kernel reports; the error it carries decides nothing. Where it stopped
at a term the checker made, a rule's error stands at the innermost term the
source wrote around it.

**What it checks**, for each definition, in this order. Each row cites the
rule of `lang.md` it enforces; the last column says whom a refusal blames.

| Check | Module | `lang.md` | A refusal |
|---|---|---|---|
| The definition and the type former it is bound to are well typed, with their constructors; every written class fits its type | `typing`, `class`, `forms`, `cells` | 1.2, 1.3, 2.3, 2.4 | LUS7001 |
| The branches of every `match` are exactly the constructors that fit, in the order of the type, each by the trace of its index unification that the `match` holds, replayed step by step; every other constructor is under the catch-all or omitted by a trace that ends in a clash or a cycle | `matching` | 2.6 | LUS7001 |
| The evidence of every decided hole proves its goal | `arith`, `reading`, `formation`, `objective`, `depth` | 3, 3.1, 3.6 | LUS7001 |
| Every `constant` computes to the value form it carries; a key is given a closed value form where code runs | `strict`, `memory` | 2.15 | LUS7001 |
| A list given for an array stands bare only by conversion | `cells` | 2.10 | LUS7001 |
| The forms of memory keep their rules: cuts, mends, ends, frames, the visibility of a constructor | `forms` | 2.9, 2.10 | LUS7001 |
| What is chosen at compile time stands on a definition at the top level, and no type in the program holds a function type that chooses | `typing`, `formation` | 2.15 | LUS2018 |
| A call that is no term stands in code only | `typing`, `forms`, `marks` | rule 6 of 1.3 | LUS4021 |
| A lambda captures no fact that is not objective | `typing`, `objective` | 2.5, 3.8 | LUS4028 |
| The table of positive parameters, and positivity | `positivity` | 2.4 | LUS7001 |
| Recursion against the checker's lists of decreasing positions; the tables of what may not end and of the records that hold it, and the polarity of a definition that calls itself, each table by `tables` | `ending`, `positivity`, `tables` | 2.4, 2.8, 2.14 | LUS7001 |
| What may not end stands nowhere code has to end: in an erased position or in a tracked function | `ending` | 2.8 | LUS5003 |
| A declared type of class `free` or `linear` is one the backend lays out; no field of a type stores a mask; the table of which pairs of constructors of a former may meet holds both ways: the trace of a pair said apart replays to a clash or a cycle, and of a pair said to meet each equation left fits no rule (`size::check_tags`) | `size`, `formation` | 2.2, 3.3, 4.8 | LUS7001 |
| What the optimizer is told of each `Pointer` binder | `alias` | 5 | LUS7001 |
| The table of actions | `action`, `running` | rule 6 of 1.3 | LUS7001 |
| The sets of `Type` binders an instance may not all make `ghost` cover each read of a body where code runs; no call erases a set of its callee at every instance | `instances` | 5 | LUS7001; the call LUS6008 |
| The `Mask` of the first thread, each access to static memory and each `Device` are bound at the start of `main` and mentioned nowhere else | `held`, `statics` | 2.2, 4.2 | LUS7001 |
| The uses of every binder fit the class of its type; the table of kinds | `marks` | 1.1, 1.2, 2.10 | LUS4001; the table LUS7001 |
| What is erased is not used, nor taken apart, where code runs | `marks` | 1.2, rule 5 of 1.3 | LUS4002, LUS4003 |
| A lambda captures no runtime variable | `marks` | 2.5 | LUS4004 |
| A cell of static memory ends `main` holding no value used once | `marks` | 4.2 | LUS4006 |
| What stands while an atomic invariant is open | `atomic` | 4.8 | LUS4024, LUS4029 |
| The orders of the atomic instructions, at each instance a key closes | `order` | 2.15, 4.10 | LUS4026 |

Then the universe levels of each global (`level::check_global`). The
kernel derives the constraints of each block (`lang.md` 1.4): it reads
which levels an instance writes off the checker's context, as it reads the
places of an instance, and every constraint off its own check. Typing
records each constraint it needs between nodes; a mention of another
block records its instance, and an inner level read at its mark the
mention it was read at. When the check of a global ends, each such mention
gets the constraints of its block: those on the levels it writes, read
onto them once for each context (`projected`), and those on each inner
level read at its mark, with the inner levels read nowhere there read
through. A level of another block read at no instance stands at one
instance of that block made for the check (`Graph::read_level`). Then
every constraint of the check is read through the nodes no term names, the
levels only a proof names among them (`read_through`, exact for `x + k <=
y`), onto levels of the block, of the program and the lowest level; a
level of another block there is LUS7001, since every reader gives one an
instance. What it reads is kept with the block, and with the global for
its verdict (`Graph::derived`). After the block's last member is checked,
the block's constraints, with those of the program and the lowest level
below every level, must go up a level around no cycle (`level::end_block`);
they are then the block's constraints, which later mentions read, and what
they say of the levels of the program, read through the block's own,
joins the program's. A cycle is LUS2006, the writer's error, shown at the
step the source wrote last, with each step. A global with no context
stands at levels of the program: what its check needs joins the
constraints of the program. A type former that no definition is bound to
is checked with the first definition that mentions it. With each global it
checks the shape and the variance of the context of its block (`variance`,
1.4): one walk of its body and of the constructors of the formers of its
statement, the walk the checker infers the variance with, finds where each
level stands, and a declared variance that does not admit it is refused.

Typing runs over every definition before the rest, and records what the
later checks read: what each branch of a `match` learned, which the rules of
recursion of a cycle read; the calls through a function value that takes or
gives a value used once, which make a definition an action; and the calls
of a definition with keys, with the values of the keys, from which the
orders are judged; and, where code runs, the calls of an extern or of a
definition with sets and the `match`es of two arms, with the locals they
stand under, which the sets of `held` cover.

**The trace of a `match`.** Each branch holds the steps of the index
unification of its constructor against the scrutinee's type, and the
`match` holds, for each constructor it omits, `Omits` and that
constructor's steps. The equations are numbered: the indices first, 0 to
k-1, left to right, and the pairs of fields of an `Inject` after the last,
in field order. A step names an equation and a rule: `Irrelevant`,
`Delete`, `Solve(side)`, `Inject`, `Clash` or `Cycle(side)`, the left side
being the scrutinee's. The kernel takes the equations again from the
scrutinee's type, with the definitions of the context put in, and the
constructor's result indices at fresh fields, and checks each step on its
equation once the solutions so far are applied and both sides are in weak
head normal form: the type has one value (`claims::all_one`); the sides
convert; the side is a variable of the context with no definition or a
field, the other side does not mention it, and the two types convert; the
sides split; the sides are two constructors of one former, last in the
trace; the variable stands under constructors only in a constructor, last
in the trace. It never checks that an equation left fits no rule. The
equations left whose two types convert are the hypotheses of the branch.
The checker chooses the step: the first equation in number order that a
rule fits, the rules tried in the order of `lang.md` 2.6, and an equation
no rule fits read again only after a new solution. Two sides that convert
in a type of one value are `Irrelevant`, since the kernel's conversion does
not read the type. A definition the checker knows ahead of the `match`
that teaches it (a read of memory knows its value before the `match` on
the equation that says so) is not read by that unification, so its trace
solves it as the kernel does.

**Where a hole's evidence is read.** Every evidence is checked once, over
the binders of its goal, and read at the arguments where it holds only
with what its site defines (`lang.md` section 3). A proof term
a decided hole holds is typed where the hole stands, with what the
branches around it refined: a binding a `match` took apart, named or not,
is its constructor there, and a term the checker typed under that
refinement is typed again under it.

**A certificate of 3.1** (`lus_term::arith::read::Refutation`) holds three
things: a table of atoms, the sources of the facts it reads, and the steps.

An atom is a term of a sort, `Natural`, `Integer` or `Part`, under the binders
of the decided term: its goal's locals, then its parameters. Or it is an
unknown a rule makes, the call of the head of the rule on readings of its
arguments, with the proof the call takes where it takes one: the `fits` of
`natural_difference`, and the `P` of a `depth(P)`. Or it is a product of
unknowns, with no term. A reading is a term over the atoms: the atoms are its
variables, the innermost the last atom, and every other part of it is a head
3.1 interprets or a literal (`lus_kernel::read_form`).

A source says what one fact list is read from: a hypothesis of the decided
term, by its number, and the reading of its type; a hypothesis of function
type, by its number, with the readings of its parameters and of its result,
which is a guarded fact; the goal, whose negation is stated; or what the rule
of an atom states.

**How the kernel checks one** (`lus_kernel::arith::refutes_goal`). It gives
each atom its value: a term is evaluated where the binders of the decided
term were opened, a made atom is the call of its head, and a product has no
value. It converts each source's reading, with those values put in, with the
type of its hypothesis or with the goal; a guarded source converts each
parameter and the result. It folds the readings into a problem by their
heads (`read_form::fold`), the one fold the checker also runs. It types the
proof of each made difference against what the rule reads of it, and
computes the bounds each made `depth(P)` names from `P`, as 3.6 does, and
converts each with the reading in its place. Then it runs the steps on the
problem (`lus_kernel::certificate`). Nothing else is read and nothing is
searched. The checker runs the same checker of certificates on its own fold
before it writes the term.

**Numbering.** The checker numbers what it reads, and the certificate's
numbers mean that order. The unknowns are those of the atoms, in their order:
one for each atom, and two for an atom of sort `Integer` and for an integer a
rule makes, `u` then `v`, whose term is `u - v`. The facts, the differences and
the guarded facts are those of the sources, in their order, each source
stating its own in the order its rule gives. Facts are numbered from zero in
one list, strict or not; differences and guarded facts each in their own.
The checker reads the hypotheses in the order of the scope, then those it
makes, then the bounds of the integers it read (`lang.md` 3.1, "Built in"),
the bounds of the atoms those make in turn, and the negated goal last. The
two sides of a proposition are read left, then right, and the arguments of a
call left to right. A made atom is stated where it is made, before the facts
of what is being read, and an atom met again is the same one and states
nothing. That a part is above zero is stated last, for each `Part` atom and
each product of parts, in the order of the unknowns. After the search the
checker cuts the certificate to the atoms and sources its steps reach, and
numbers what is kept again in the same order.

**The problem.** A term is a constant and a coefficient for each unknown it names. The constant
and the coefficients are whole numbers, in both sorts. A written term names
each unknown once, in the order of their numbers, and gives none the
coefficient zero. Two terms are the same when they have the same constant and
the same coefficient for every unknown.

**Problems that are refused.** A problem is refused before any step when:

- a term names an unknown the problem does not have;
- a term is not written as above: an unknown named twice, unknowns out of the
  order of their numbers, or a coefficient zero;
- the rational sort is given to an unknown the problem does not have, or a
  fact the problem does not have is marked strict;
- a fact or a difference names unknowns of both sorts;
- a strict fact names an unknown of the integer sort;
- the guard or a term of a guarded fact names an unknown of the rational sort.

A refused problem has no proof and no counterexample. It is a fault of the
compiler.

A step names a fact in one of three ways: a fact of the problem by its number;
the `x >= 0` of an unknown of the integer sort by the number of the unknown; a
derived fact by its number. Derived facts are numbered from zero along a
branch, from the root down. A step that derives `n` facts gives them the next
`n` numbers, in order. Each side of a split starts with the facts derived above
the split and with one more, which has the same number on both sides. What one
side derives is not in scope on the other.

**Facts in hand.** A fact in hand is a term, strict or not, and a sort.

- A fact of the problem is of the rational sort when it is strict or names an
  unknown of the rational sort. Otherwise it is of the integer sort. So a fact
  with no unknown is of the integer sort when it is not strict, and of the
  rational sort when it is. It is strict when the problem says so.
- The `x >= 0` of an unknown of the integer sort is the term `x`, not strict,
  of the integer sort. An unknown of the rational sort has none, and a step
  that names one is refused.
- A derived fact has the sort of the step that derived it.

A fact of the integer sort has whole coefficients and a whole constant, and is
never strict. A derived fact of the rational sort may have fractions as
coefficients and as constant.

A step over integers reads a fact of the integer sort and no other. A step over
rationals reads a fact of the rational sort, and a fact of the problem that has
no unknown. A step that names a fact that is not in scope, or one it does not
read, is refused, even where it multiplies that fact by zero.

**Steps over integers.** There are seven steps, five over integers and two over rationals, and three ways to end a branch.

- *Add.* It names facts, each with a natural number. It derives one fact of the
  integer sort: the sum of the terms, each times its number. With no fact named
  it derives `0 >= 0`.
- *Divide.* It names one fact and a natural number `d`. `d` is above zero and
  divides every coefficient of the fact. It derives one fact of the integer
  sort: each coefficient divided by `d`, and the constant divided by `d` and
  rounded towards minus infinity. A fact with no unknown is divided by any `d`
  above zero.
- *Split.* It gives a term `t` and a whole number `c`. `t` names no unknown of
  the rational sort. It has two sides. The low side starts with the fact `c - t
  >= 0`, the high side with the fact `t - c - 1 >= 0`, both of the integer
  sort. The certificate holds when both sides hold.
- *Use.* It names a guarded fact of the problem and one fact in hand for
  each of its guards, in their order, of the integer sort. Each fact in hand
  is its guard itself, the same term. It derives each term of the guarded
  fact, in order, as a fact of the integer sort.
- *Multiply.* It names two facts in hand of the integer sort. It derives
  one fact of the integer sort, their product multiplied out, with each
  product of unknowns replaced by the unknown the problem says is that
  product. A product the problem does not have refuses the certificate.

**Steps over rationals.**

- *Add over rationals.* It names facts, each with a rational that is not below
  zero. It derives one fact of the rational sort. Its constant is the sum of
  the constants, each times its multiplier, and its coefficient for an unknown
  is the sum of the coefficients, each times its multiplier, exact. An unknown
  whose coefficient comes to zero is not in the fact. Nothing is scaled back to
  whole numbers. The fact is strict when one of the facts with a multiplier
  above zero is strict. A fact with multiplier zero adds nothing and no
  strictness. With no fact named it derives `0 >= 0`.
- *Split over rationals.* It gives a term `t` and a rational `c`. `t` names no
  unknown of the integer sort. The low side starts with the fact `c - t >= 0`,
  not strict. The high side starts with the fact `t - c > 0`, strict. Both are
  of the rational sort. Nothing is added to `c`.

The term of a split, of either sort, is written as a term of the problem is. A
split whose term is not so written, or names an unknown the problem does not
have, refuses the certificate.

No step over rationals rounds. *Divide* reads no fact of the rational sort, so
a certificate that rounds an inequality with a rational unknown in it is
refused.

**Ends.** A branch ends in one of three ways. An end reads any fact in scope,
of the sort it asks, and an end that names a fact that is not in scope is
refused, as a step is.

- *At a constant below zero.* It names one fact in hand, of either sort, strict
  or not. The fact has no unknown and its constant is below zero.
- *At `0 < 0`.* It names one fact in hand of the rational sort. The fact is
  strict, has no unknown, and its constant is zero or below.
- *At a difference.* It names a difference `t` of the problem and two facts in
  hand, each of either sort, strict or not. The term of the first is `t` and
  the term of the second is `-t`. The two are named in that order. Only the two
  terms are compared: the two facts need not be of one sort, nor of the sort of
  the difference.

The root of a certificate is at depth 0, and each step is one deeper than the
step it stands under. A certificate is nested at most 10,000 steps deep: a step
at depth 10,001 is the first that is refused, as a limit of the compiler.

**A difference over rationals.** `t != 0` over rationals holds when `t` is
below zero or above zero. The procedure reads a difference only when the values
it found make `t` zero. It then decides the problem twice, once with `-t > 0`
and once with `t > 0`. A solution of either is a counterexample. When neither
has one, the certificate is a split over rationals on `-t` at zero. Its high
side holds `-t > 0` and is the first refutation. Its low side holds `t >= 0`
and is a split over rationals on `t` at zero. The high side of that one holds
`t > 0` and is the second refutation. Its low side holds `-t >= 0`, and ends at
the difference, with `t >= 0` and `-t >= 0` in hand. A certificate may also end
at a difference with no split, where both facts are in hand already.

A problem with a product the search cannot settle is answered by one round of
the facts of products (`lus_decide::products`, `lang.md` 3.1); each fact of the
round is derived by *Multiply* in the certificate.

**A list given for an array.** A list given where an erased `Array(T, n)`
is expected stands bare only when `length(list)` converts with `n` (`lang.md`
2.10). Any other list carries the proof of its length, a `Sized` form, which
the kernel types as it types any decided proof. The kernel looks for no fact
in scope and runs no search.

**Its values** are simpler than the checker's: no glued forms, no unknowns,
and a stuck `match` is an elimination in a spine. A value keeps its weak
head normal form once `whnf` found it, and which variables it may mention
once that was asked. An environment binds the arguments of a call in one
cell.

For the check of one definition the kernel keeps the weak head normal form
of a term under an environment, and the value of a call typing checked,
under the environment it was checked in, at most 1,024 of them; each is
keyed by the term and the address of the environment, and kept with that
environment. It keeps the class it found last, with the type and the
context it was asked of; the scopes of the goals of its holes, so each
binder of a scope is typed once; the facts of its locals as its lambdas
ask them; and the values that calls that are no term gave.

For the whole run it keeps what never changes: what evaluation learned of
each term it met (the variables it names, whether it makes a closure, and
the value of a closed term that makes none), the declared type of each
global and the value of its name, which globals a rule of evaluation
computes (a machine extern, a literal builtin, a primitive of layout,
`nodes` on a constructor), the
class formula of each type former, the kind of each global's type, the
height of each global, what the body of each loop says of it, what each
decided hole names of its locals, and which holes had their evidence
checked and their goal found a type. It has no cache of conversion.

**Its limits.** One outermost evaluation or conversion takes at most
1,000,000 steps, at a depth of at most 10,000. A `constant` takes at most
10,000,000 steps, its calls nest at most 2,000 deep, and the cells it makes
hold at most 2^24 slots. The other limits are in section 6. A limit is a
refusal too, `Why::Limit`: a program the kernel cannot finish is not one it
said yes to. It is reported as a limit of the compiler, LUS9002, and not as
LUS7001: no rule was broken. A chain of `.Successor`, the closed length of a
long list, is read in a loop, in conversion against a number and in the
reading of 3.1, so its length is no depth.

**Where it runs.** `lus check`, `lus build` and `lus run` run it after the
passes, on every run, and on every definition that elaborated (`lang.md`
8). `lus build` and `lus run` compile only what it accepted. No flag skips
it. On a run with another error (`lus_elab::kernel::check_with_errors`), a
definition that failed, or that a pass refused, is read by its declared type
alone: the kernel is given a copy of the signature where it is a
declaration (`Signature::declare_only`), and is not checked. Only refusals
of rules are reported there, and a use of a failed definition where code
runs is none: such a run compiles nothing.

It runs beside the elaborator, a few definitions behind
(`lus_cli::pipeline`). What a top-level statement made is final when the
elaborator leaves it, and only a forward declaration waits for its body. A
module so far in which nothing waits is closed: nothing in it mentions what
is not final, and no cycle reaches past it. On such a piece the passes run
(`lus_elab::passes::part`), the terms added since the piece before are
copied to the kernel's thread with the signature and the tables of the
passes (`TermStore::delta_since`, `StoreCopy::apply`), and the kernel
checks the piece there (`lus_kernel::Checking`). A piece is cut at the end
of each module, and inside one once the store has grown by 32,768 nodes
since the last: each costs a copy of the signature.
What no global reaches, and the levels of the program, are checked once, at the end. The
copy, a `StoreCopy`, holds only what the kernel reads: the nodes, term
lists and telescopes that the types, bodies, formers and constructors of
the piece reach, under the ids of the store, and no origins, since a place
is read only to report a refusal. The kernel reads it through `Terms`, so
the store a run builds reads as it did before any copy. Most of the store is what elaboration tried and
dropped, and a seventh of its nodes is reached. A node's list is read
where the copy holds it, marked by the high bit of its first place; a
copy asked for what it does not hold notes it.
On a run with an error the thread's answer is dropped and the kernel runs
on the main store at the end. The thread's answer counts only on a run with
no error, when each copy was
a prefix of the core at the end (no list cut back or node overwritten
below it, each signature `extends` the one before), the signature and the
tables at the end are the last ones sent, the run was not made again from
the start, and the kernel refused nothing there and asked the copy for
nothing it does not hold. Otherwise the kernel runs
on the whole run at the end, so the answer and the places of a refusal are
the same either way. Run between pieces, the passes find fewer shared
values of the globals ready than at the end, so the count of unfoldings of
`--timings` is higher by those they compute again.

**What it does not check.** The translation from the source to the core:
parsing, names, and what the elaborator makes of a form. The backend. And an
`unbounded` loop is taken as such.

### 3.6 Lowering and the runtime IR

`lus_backend::lower` lowers only what the kernel accepted. It takes the
kernel's yes, a `lus_kernel::Checked` that only the kernel makes, and takes
no step until that yes covers every definition of the signature: a driver
that lowers what the kernel refused or never saw is a defect of the
compiler, which the lowering refuses. The lowering reads the core through
the evaluation and conversion of `lus_core` and writes the runtime IR
directly: there is no form between the two. It starts from `main` and from the exports: each `public` definition
of the file of `main` that is a C symbol, a function that runs, with no
`Type` binder and no key, and a C prototype (`lang.md` 5). Any other `public`
definition is not lowered for being named. Erasure, instances and layout
are judgments the walk asks, not passes that rewrite the core.

The walk lowers each function once (`lower/body`). Its blocks are built
apart from the program, in a `Body`, and each instruction is checked against
the program as it is written. The walk holds that body beside the table of
leaves, which owns the program and adds a variant, a struct, a symbol or a
function whenever a type or a call asks for one. So each construct asks the
program what it needs where it writes its instructions: it asks a type its
leaves, plans an extern, enters an instance it calls, and builds a lambda it
meets as a function of its own while the one around it is open. An extern
is planned before its arguments are lowered and written after them: the
plan declares the variants, symbols and entries of threads the call needs,
so they come before what its arguments declare, and holds only their ids.

One case walks the program twice. Where a tail call between two instances
of a cycle with a `Type` binder or a key finds no slot for a held array,
the whole program is walked again from the start, with the instances each
one reaches by tail calls, which the first walk collected.

Five passes over the runtime IR follow the walk. `lower/elide` drops the
copies of a held block that are the same memory. `lower/forward` drops a
lambda that only calls another function with its own parameters, and its
uses take that function. `lower/inline` puts a small function in place of
a call that a `match` takes apart, each return jumping to its arm.
`lower/facts` settles the
facts that rest on the whole program, whether a function returns, and the
size behind each `dereferenceable` address, which is the target's. Then the
program is held against the verifier and the layouts of the target; a
program either refuses is a fault of the lowering, LUS9003.

What the lowering refuses is one code each:

| Code | When |
|---|---|
| LUS6002 | A binder in the program whose type has no layout (`lang.md` 5) |
| LUS6005 | `main` is not `function (host: Host) -> (host)`, `-> Exited` or `-> Result((host: Host), Exited)` (`lower/instance`), or the file has none (`lus_cli`) |
| LUS6006 | One `external` symbol at two C types |
| LUS9003 | A generic body that reads or matches on a binder its instance erases: the checker refuses the call that makes the instance (LUS6008, `lus_core::check::held`), so the lowering meeting one is a fault |
| LUS6010 | An array passed to C by value |
| LUS6011 | A code address passed to C, on its own or in a field: C would call it with its own convention |
| LUS6015 | A vector passed to C, on its own or in a field: C has no vector type of its own, and each target passes those of its compilers its own way |
| LUS6013 | A C function written with `...` given, after it, an integer under 32 bits, a byte, a variant, an `f32`, a struct, a token or nothing to pass; or nothing that crosses before it; or a struct before it or as its result |
| LUS6014 | A declared C function named as a function value |
| LUS9002 | Types nested more than 256 deep by value, or a term deeper than 10,000 |
| LUS9003 | The lowering found its own data wrong |

`lus_cli` asks LUS6009 of each declared type or former of class `free` or `linear`
that did not already fail: `lower::leaves::in_table` says whether the
backend lays it out, by `lus_core::layout::declared`.

| Module | What it does |
|---|---|
| `lower/instance` | The table of instances. An instance is keyed by its `Type` arguments, its families and its keys, and is lowered once. It also checks the type of `main` |
| `lower/types` | A type as a key, with every variable of the caller folded into one placeholder |
| `lower/erase` | Whether a binder, a field, a state or a definition exists at runtime, by its class and its size, and what a `match` is at runtime. A token is erased |
| `lower/trace` | The trace of index unification of a constructor at an instance, where a key or a `Type` binder the checker read as a variable is its value: the rules tried in the checker's order, each step kept where the kernel's replay holds it (`matching::listed`), an equation no rule fits left open. The kernel replays it to rule a branch out (`matching::enter_branch`) and to read which constructors fit a `match` |
| `lower/leaves` | The leaves of a type, its layout as a C struct, and what each leaf is as an address: three answers of one walk, which decides once which shapes have no layout. A type of several constructors held whole in memory, one that holds such an array, whose constructors hold more than 4,096 scalars together, or that needs no tag, has a variant of every leaf in memory, for its layout alone, with no tag where the type needs none |
| `lower/body` | The body of one instance: a `match` is a switch, or the one branch taken where its scrutinee is closed over keys or names a top-level definition whose value is a constructor, a C function named as a value is LUS6014, a `loop` a header and the jumps to it, which meet in one block first when there are several, so the loop has one back edge, a lambda a function of its own, a tail call inside a recursion cycle always a jump, the functions it joins of one convention that gives back in place the union of the fields any of them gives back so, a function with no binder for such a field taking a cell for it after its binders, found by a second walk where the first meets two conventions joined, and a call that still cannot jump a fault (LUS9003), a binding in tail position whose body gives back the value it bound, field by field, lowered as that value in tail position, so a call the checker binds stays a jump, and the tail calls of a function to itself meet in one block first, as the jumps of a loop do, and each copy of the body of a row reached on two paths lowered where it stands: the one block of `lang.md` 5 that the copies jump to (`CheckInfo::joins`) is not built yet |
| `lower/body/memory` | The cells of locals, the addresses of fields, the array literals, and a binder given back in place, which lives in the cell its caller hands over. An array value of more leaves than a value lists, and a record whose fields have more, is held in a slot of the frame, its address its one leaf, a field of the record read at its offset, moved by `memcpy`, given back in a slot the caller passes, and kept in one slot for a whole loop or recursion cycle, which every function of the cycle takes. A constructor held in memory is a struct of its fields, so an array held in it is in one piece |
| `lower/body/constant` | The value of a constant in read-only static data, and a cell of static memory (`memory.static`) in writable data, lowered by the same walk into blocks of no function and read back from them |
| `lower/elide` | The copies of a held block that are the same memory: a slot filled once from a block that does not change while it is read is that block, and so is one field of a record cell filled so, where no other address of the slot reaches it; a slot filled by the last use of another is the other; the slot of the result is the one the function made it in; and a copy of a block onto itself goes. What a function does with each address parameter, read across the whole program, says which call may write a block |
| `lower/forward` | A lambda whose one block calls a function of no cycle with the block's parameters, in order, and returns what the call gives: every use of it takes the callee, and the functions after it move down. A lambda around a C symbol or a function of a cycle stays, since those are called another way |
| `lower/inline` | A call that is the last instruction of its block, whose result only the `switch` ending the block reads, and whose callee is small (32 instructions), of no recursion cycle, not `noinline`, holds no cell of the frame, and gives on each return a constructor its block makes: the callee's blocks go right after, and each return jumps to the arm of its constructor with the fields. The copy of the callee's entry begins with an `assume` of each fact of a parameter that is a fact of its value (`nonnull`, `deref`, `pow2`), so they hold of the argument; `noalias` and `readonly` say what a call does, which the code put in place shows. The tag is never made, as GHC's case of a known constructor and rustc's MIR inliner with `JumpThreading`; LLVM simplifies the caller before it inlines and keeps a `switch` on `select`s. Repeated up to eight times, so an order built from others is put in place level by level |
| `lower/externs` | The table of externs that are instructions; every other extern as a C symbol with its prototype (LUS6006, LUS6010, LUS6011, LUS6015), under the symbol its declaration names after `=`; one written with `...` as a symbol of the C types before it, the binders after it what each call passes there (LUS6013); the entries of threads |
| `lower/facts` | The facts of a function: that it returns, what each address it takes or gives is, and which words it takes are powers of two. A `Pointer` is never null by its type; `noalias`, `readonly` and `dereferenceable` are what the table of `lus_elab::alias` says of the body, which the kernel checks. Whether it returns and the size behind an address are settled once the program is whole |
| `lower/names` | An injective rewriting of a name into one the text form accepts |

**The runtime IR** (`rir`) is what is left when everything erased is gone:
first order, monomorphic, SSA with block parameters. A record is its leaves,
so a field path, taking a record apart and putting it back are nothing.
Struct layouts are for memory and for a struct passed to C. A constructor of
a variant lists its leaves, and also the struct or array each field is in
memory where one is. A program holds variants, layouts, C symbols, strings,
static data (constants, and the cells of static memory), declared values,
functions, exports and `main`. A C symbol written with `...` holds the C
types before it, `symbol open(ptr, i32, ...) -> i32`, and a `callsymbol` of
it passes one or more `i32`, `i64` or `ptr` operands after those.

A vector type, `i32x4` and its like, is 2, 4, 8, 16, 32 or 64 lanes of one
integer width, lane 0 at the lowest address, at an alignment of its size
up to 16 bytes, which `malloc` gives.
`int`, `unary` and `compare` at a vector type act on each lane: `int` takes
no division, no remainder and no `nuw` or `nsw`, and `compare` gives a mask
of the same type, each lane all ones or zero. `splat` makes every lane one
integer, `extract` and `insert` read and write one lane at an `i64` index,
`shuffle` picks each lane of its result from two vectors by a constant
mask, the lanes of the second numbered after those of the first, `select`
picks each lane by the top bit of the lane of a mask, and `reduce` folds the
lanes with `add`, `and`, `or`, `xor`, `umin`, `smin`, `umax` or
`smax`. Each is one instruction or intrinsic of LLVM on `<n x iW>`, and a
splat, a comparison and a `select` are two written together. How many
instructions of the target come of one is the target's: a rotation is
several everywhere, and a shift, a multiply or an unsigned comparison is
several on x86-64 without AVX2. A vector crosses to C in no way (LUS6015).

- `rir/print` and `rir/parse` are a text form that reads back as itself, so
  a test writes a program with no checker. `lus dump rir` prints it.
- `rir/build` builds a program from Rust, and refuses an instruction that
  does not fit the program.
- `rir/verify` lists every error of a program. The lowering runs it on what
  it made, and `llvm` takes only a program that passed.
- `rir/interp` runs a program in tests, on one flat memory laid out as the
  emitter would. In its strict mode it traps where a fact used is false:
  `nuw` and `nsw`, `inbounds`, the alignment of a load or a store, a
  power of two, and `unreachable`. `rir/int` is what an instruction on integers computes,
  on the bits of its operands, as the interpreter reads it, and `rir/vector`
  is the same on each lane of a vector.

**The layout** (`layout`) gives size, alignment and field offsets for each
target, from one table of scalars and one struct rule: a struct is laid out
as the C compiler of the target does. `abi` says how a struct crosses to C
on each target: in integer and vector registers by the class of each word
on x86-64, a homogeneous aggregate of floats in vector registers on arm64,
or through memory. Before a build goes on, `lus_cli::layouts` holds the layout
of each type the backend compiles against `layout(T)` as the kernel
computes it (section 4.3).

**Externs that are instructions.** An extern of the library is found by its
qualified name and written in place. Its row takes as operands the binders
that are in the program, in the order they are written, so a proof or a
token added to an extern moves none; externs that lower alike, as `deallocate`,
`deallocate_array` and `deallocate_libc`, share a row. Every other extern reached at
runtime is a C symbol that receives the leaves of its runtime arguments. A
struct that holds a value held in memory crosses as the bytes of a block
instead: a `callsymbol` argument `at v`, which the emitter copies into the
block the call hands over, and a result `into v`, a new slot of the frame.

| Library | Externs | What they become |
|---|---|---|
| `fixed_integers` | `fixed_integer_sum`, `fixed_integer_difference`, `fixed_integer_product`, `fixed_integer_quotient`, `fixed_integer_remainder`; `wrapping_sum`, `wrapping_difference`, `wrapping_product`; their `checked_` forms and `checked_shift_left`, `checked_shift_right`; `and`, `or`, `xor`, `shift_left`, `shift_right`, `decide_fixed_integer_less`, `decide_fixed_integer_less_or_equal`, `decide_fixed_integer_equal`, `decide_fixed_integer_not_equal`; `fixed_integer_minimum`, `fixed_integer_maximum`, `rotate_left`, `rotate_right`; `convert`, `wrapping_convert`, `checked_convert` | One instruction on integers, `int`, `checked`, `compare` or `convert`. The sign and the width are keys, closed at every instance |
| `fixed_integers` | `not`, `count_ones`, `count_leading_zeros`, `count_trailing_zeros`, `swap_bytes`, `reverse_bits` | `unary`: one instruction on one integer |
| `fixed_integers` | `wide_product`, `sum_with_carry`, `difference_with_borrow` | `wide`: one instruction on unsigned integers that gives two, the low word and the high word. The width is the one key |
| `floats` | `to_bits`, `from_bits`; `negation`, `absolute`, `copy_sign`; `is_negative`, `is_nan`, `is_infinite`, `is_zero`, `is_subnormal`; `decide_before`, `decide_before_or_same`, `decide_same`, `decide_not_same`; `to_integer`, `from_integer`; `float_sum`, `float_difference`, `float_product`, `float_quotient`, `square_root`, `fused_multiply_add`; `to_precision` | `bitcast`, `sign`, `ftest`, `fcompare`, `fptoint`, `inttofp`, `farith` or `fpconvert`: one instruction on floats, and `to_precision` to the precision of its operand none. The precision is a key, and so are the sign and the width of a conversion and the precision it goes to |
| `simd` | `splat`, `extract`, `insert` | `splat`, `extract` or `insert`: the lane is the `u64` the call gives, an `i64` |
| `simd` | `shuffle` | `shuffle`: its mask is the value form of the key `indices`, and its two counts are the keys `lanes` and `out` |
| `simd` | `load_lanes`, `store_lanes`, and their `_aligned` forms | `elemaddr` of cell `i`, then a `load` or a `store` of the vector type, `unaligned` for the plain forms |
| `simd` | `wrapping_sum`, `wrapping_difference`, `wrapping_product`, `lanes_minimum`, `lanes_maximum`, `and`, `or`, `xor`, `shift_left`, `shift_right`, `rotate_left`, `rotate_right` | `int` at a vector type. The sign is a key, which chooses `lanes_minimum`, `lanes_maximum` and `shift_right`; the width and the count are keys, read off the vector type |
| `simd` | `not`, `count_ones`, `count_leading_zeros`, `count_trailing_zeros`, `swap_bytes`, `reverse_bits` | `unary` at a vector type |
| `simd` | `lanes_less`, `lanes_equal`, `select` | `compare` at a vector type, which gives a mask of it, and `select`, which reads neither of its two signs |
| `simd` | `reduce_sum`, `reduce_and`, `reduce_or`, `reduce_xor`, `reduce_minimum`, `reduce_maximum` | `reduce`: the lanes folded into one integer. The sign chooses `umin` or `smin`, and `umax` or `smax` |
| `memory` | `allocate`, `allocate_array`, `resize_array`, `deallocate`, `deallocate_array`, `deallocate_libc` | `malloc`, `realloc`, `free` |
| `memory` | `read`, `move_out`, `write`, and their `_at` forms | A load or a store of each leaf |
| `memory` | `index`, `slice`, `move_array`, `alloca`, `retype` | An address, `memmove`, an array on the stack, the same address |
| `memory` | `address`, `with_address`, `expose`, `from_exposed`, `decide_address_equal` | The number of an address |
| `bytes` | `number`, `value`, `pack`, `unpack`, `copy_bytes`, `freeze_bytes` | Nothing, the same address, `memcpy`, a loop of `freeze` |
| `atomic` | `load`, `store`, `compare_exchange`, `read_modify_write`, `fence`, and the `seq_` forms | One atomic instruction each |
| `device` | `read`, `write` | A volatile load or store |
| `threads` | `spawn`, `join` | `pthread_create`, `pthread_join` over one block from `malloc` |
| `prophecy` | `resolve` | Nothing |
| `effects` | `puts`, `exit` | The C functions |

The table has 143 rows, 38 of them of `fixed_integers`, 22 of `floats` and 35 of
`simd`. An extern of `std/` that is
no row is a proof, a token, of class `ghost` or a type former, and nothing of it
runs; `memory.static` is lowered by the walk as a cell of static memory.

### 3.7 What LLVM is told

`llvm` writes one module of text for one target. A function of the program
is `internal`, `fastcc`, or `tailcc` when it is in a recursion cycle. A tail
call inside a cycle is `musttail`. `main` is the C `main`: it calls the
program's `main` and returns 0. An export is an entry with the C types of
its prototype, which takes what C hands over and calls the function; a
second export of one function with the same C types is an alias of the
first. The entry of a thread, `@t.NAME`, takes the block it is handed,
calls the function and gives null.

Proven facts are flags of the runtime IR and then LLVM flags and attributes.
Each is only as true as the checker, so `--no-attributes` turns every one
off at once (`llvm::facts::proof_facts_written` is the one place that reads
it), and the tests build and run each program both ways. A difference in
behaviour is a bug of the checker.

| Fact | Source | LLVM | Under `--no-attributes` |
|---|---|---|---|
| A sum, difference or product fits | the proof an `_exact` operation takes | `nuw` or `nsw` | dropped |
| The same, in the `.Ok` of `checked_sum`, `checked_difference` or `checked_product`, and the size of `allocate_array` and `resize_array` where it fitted | the overflow test the operation made: the arm computes the result again | `nuw` or `nsw` | dropped |
| An index is in bounds | the proof an access at an index owes | `getelementptr inbounds` | dropped |
| A field path through an address | 2.10 | `getelementptr inbounds` | dropped |
| A constructor a proof ruled out | 2.6 | `unreachable` | `llvm.trap`, then `unreachable` |
| A `Pointer` in a parameter, or a result that is one `Pointer` | its type | `nonnull` | not written |
| A `Pointer` parameter whose cells the body reaches through it alone | `lus_elab::alias`, checked by `lus_kernel::alias` | `noalias` | not written |
| The same, and nothing writes through it | `alias` | `readonly` | not written |
| The function holds the cell of the parameter from entry to exit, or gives a binder back in place | `alias`, and the layout | `dereferenceable(n)` | not written |
| A definition that ends, calls only functions that end, calls nothing through a code address and never `exit` | 2.8, then the calls of the whole program | `mustprogress willreturn` | not written |
| An unsigned parameter, or a word of a record it takes, is a power of two | a binder or a field beside it of type `Equal(natural(x), power_of_two(k))` | `llvm.assume(ctpop(x) == 1)` at the entry | no assume |

What is not a fact of a proof stays in both modes: `noundef` on every
parameter and result but a `byte` and what comes back from C, `nounwind`,
the calling conventions, and the address a function of a cycle writes its
results through, `noundef nonnull noalias`, with `inbounds` on the places
in it.

- **`noalias`, `readonly` and `dereferenceable` come from the body.**
  Nothing is read off the signature: LLVM's `noalias` follows where a
  pointer came from, and the right to a cell follows the token. The backend
  writes nothing where the walk is silent.
- **A power of two is an assume.** LLVM has no attribute for it and reads
  it from `llvm.assume` of `ctpop(x) == 1` (`isKnownToBeAPowerOfTwo`, LLVM
  20 on), which turns a remainder by `x` into a mask. The assume stands at
  the entry, so it holds wherever the function is inlined.
- **Facts are written on the definition of a function**, never at a call:
  every function of the program is `internal`, so LLVM reads the callee.
  Only `main` and the exports are symbols the linker sees.
- **Volatile.** `read` and `write` of `device.lus` make every access they
  write `volatile`. An access through `Unaligned(T)` is `align 1`.
- **Atomics.** The order of an instruction is a key, closed at every
  instance. `.Relaxed` is LLVM's `monotonic`, then `acquire`, `release`,
  `acq_rel`, `seq_cst`. On arm64 two things more are written. A read that
  does not acquire, and a `compare_exchange` either of whose orders does not
  acquire, is followed by a branch on the value read, written in assembly so
  the optimizer keeps it. An instruction of the `seq_` forms over a
  sequential cell (`lang.md` 4.10) has an `acquire` fence before it where it
  reads, and a `seq_cst` fence after it where it writes; at `.Sequential`
  over a `Cell` neither is written. On x86-64 none of these is written.
- **An address is a `getelementptr` over bytes**: a field is an offset the
  compiler computes, and a cell of an array is its index over an array of
  bytes as long as the cell. The layout is checked against `clang` in the
  tests.
- **A variant with fields is a list of SSA scalars**, its tag and then its
  slots, and never an `alloca`: the address of one's own `alloca` must not
  reach a `musttail` callee. A variant of two constructors, one that holds
  only an address and one that holds nothing, is one `ptr`, null for the
  second.
- **The tag beside fields is an `i64`**, as in memory, also for two
  constructors. LLVM reads an `i1` tag as a condition: where each
  constructor is made on one side of a compare, it takes the compare for the
  tag, and a loop that gives such a value sets it on every turn. A word is
  set once, where the value is made, as rustc does by widening its tags. A
  variant of two constructors and no field is an `i1`; of more, an `i64`.
- **A variant moves to and from memory with no branch** when no constructor
  holds a variant with fields and no payload offset holds two LLVM types.
  Every payload load is frozen, and so is a tag that is read. A variant
  with a field at alignment 1 moves at `align 1`.
- **A function of a cycle with more than three result scalars** writes its
  results through an address it is given.
- **What C hands over or gives back is frozen** and is never `noundef`.
- **A C function written with `...`** is declared with the types before it
  and `...`, and each call is written with that type, `call i32 (ptr, i32,
  ...) @open(ptr %p, i32 %f, i32 %m)`: LLVM reads variadic-ness off the
  type of the call, and its code generator puts what follows where the
  target passes the arguments of `...`, the stack on Apple arm64 and the
  next registers with `%al` set on x86-64. What follows is of the type of
  its operand, never narrower than 32 bits (LUS6013).

**Static data and declared values** (`llvm/data`). A constant is one
read-only global, `@d.N`: a packed struct of its scalars at the offsets of
the layout, with zero between them. A cell of static memory is the same, a
`global` the program writes. One of no byte is `[ghost x i8]`. A string literal
is `@s.N`, its bytes and a final 0. A declared value whose type is a `Pointer`
is an `external global` the linker resolves.

### 3.8 The call of `clang`

`driver` finds `clang`: the program `$LUS_CLANG` names when it is set and
not empty, else `clang` on the path. It reads the version from the first
line of `clang --version` that has one. LLVM 21 is the one supported
version, since textual IR is not stable across versions; another LLVM
version is an error. Apple's `clang` numbers itself, so its LLVM is not
known: the build goes on with a warning.

The command line has no shell:
`clang -O2 -Wno-override-module -ffp-contract=off [-target TRIPLE] [-c | -pthread] -o OUT OUT.ll [LINK]... [-lm]`.
`LINK` is what the command was given to link, `-l NAME`, `-L DIR` and the
paths of C files, objects and static libraries, in the order given; an
object file links nothing, so a build for another machine leaves them out.
`-target` is given when the target is not this machine, and the build then
stops at the object file (`-c`), with a note on standard error. `-pthread`
is given when the program makes threads, and `-lm` when it calls
`llvm.fma`, which a target with no fused multiply-add of its own makes a
call of `fma` of the C library, kept in `libm` by glibc. The IR is written beside the
output as `OUT.ll`; without `--emit-ir` the build runs in a directory of its
own and only the result is copied.

### 3.9 The command

```
lus check [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] [--format text|json] [--timings] [--fix] [--fix-only CODES] [--deny-warnings] [--runs FILE] PATH...
lus build [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] [--no-attributes] [--also-no-attributes OUT] [--emit-ir] [--timings] [-l NAME] [-L DIR]... -o OUT FILE [INPUT]...
lus run [--root NAME=DIR]... [-l NAME] [-L DIR]... FILE [INPUT]...
lus dump tokens FILE
lus dump ast FILE
lus dump modules [--root NAME=DIR]... PATH...
lus dump core [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] FILE
lus dump holes [--root NAME=DIR]... FILE
lus dump rir [--root NAME=DIR]... [--target arm64-apple|x86_64-linux] FILE
lus --version
```

The arguments are read by hand in `lus_cli::args`. An option may come before
or after the paths; `--target` and `-o` are given once, `-l`, `-L` and the
inputs as often as needed. Any wrong use prints
these ten lines on standard error and ends with status 2; there is no
`--help`. `lus --version` stands alone and prints `lus VERSION`.

| Flag | Of | What it does |
|---|---|---|
| `--root NAME=DIR` | all but `dump tokens`, `dump ast` | A root: `NAME` is the head of every path into `DIR`. `NAME` is an identifier. A root that is no directory, or that has the name or the directory of an earlier one, is LUS1013 and status 2 |
| `--format text\|json` | `check` | Text is the head line, the source line and the carets. JSON is one object on each line |
| `--fix` | `check` | Applies the edits the warnings and errors carry (`lang.md` 8), in the files of the paths of the run only, and checks again, until a round applies none or sixteen rounds have run, then prints what the last round found. A fix is all its edits or none; two that touch the same bytes wait a round; a file whose text on disk is not the one the run read is not written. A round after the first checks again only the runs that read a file the round before wrote, and keeps what the others said; a round that brings every file it writes back to a text it had is a cycle, and the run stops there. One line on standard error for each file written, `fixed: PATH (N edits)` |
| `--fix-only CODES` | `check` | `--fix` for the warnings and errors of these codes alone, written `LUS2052,LUS2054` |
| `--deny-warnings` | `check` | A warning fails the run as an error does: status 1. The repository checks `std/`, `examples/`, `bench/` and its tests so |
| `--runs FILE` | `check` | The runs, one on each line of `FILE`: the roots, `--root NAME=DIR`, and then the paths, of one check each, in place of those of the command line. `--read-only` on a line keeps `--fix` from applying the fixes of that run, a program kept for the errors it has. A blank line and one that starts with `#` are no run. `--fix` reads every run of a round before it writes |
| `--timings` | `check`, `build` | The time of each phase, on standard error. For `check`, also one count for each kind of work of the checker: statements elaborated, moves, walks of a `match` and the ones kept, token requests and the candidates compared, goals asked and the ones remembered, scopes read, holes decided at the end of a definition, hypotheses read into a problem of 3.1, atoms compared by conversion, goals read under every hypothesis after the rings, problems of 3.1 searched and the ones answered by an earlier search of the same problem, unfoldings; and at the end of the run the terms, argument entries and telescope binders of the store and those the signature reaches, the unknowns, the scope nodes and the name nodes. A count is the same on every machine, so a change to the checker is read off the counts, and the time says what they cost |
| `--target` | `check`, `build`, `dump core`, `dump rir` | The machine to check and build for, which `std.target` names (`lang.md` 6). The default is this one when it is one of the two, else `arm64-apple`; the other dumps take the default |
| `--no-attributes` | `build` | No fact a proof gave reaches LLVM |
| `--also-no-attributes OUT` | `build` | Also writes `OUT`: the same program built with no fact a proof gave. The program is checked and lowered once for both outputs |
| `--emit-ir` | `build` | Keeps the LLVM IR as `OUT.ll` |
| `-o OUT` | `build` | The file to write. Required |
| `-l NAME`, `-lNAME` | `build`, `run` | Links the library `libNAME`, found in the directories of the linker and those of `-L` |
| `-L DIR`, `-LDIR` | `build`, `run` | One more directory a library of `-l` is looked for in |
| `INPUT` | `build`, `run` | A path that ends in `.c`, `.o` or `.a`: a C file `clang` compiles, an object, a static library. `-l`, `-L` and the inputs reach `clang` in the order given |

`lus check` takes files and directories, or the runs of `--runs`. It prints the diagnostics and what
was not checked on standard output; in text the count of errors and of
warnings follows on standard error, and in JSON what was not checked is one object a line too
and no count is printed. `lus build` and `lus run` take the one file that
defines `main`, run everything `check` runs, stop at any error, and print
the diagnostics on standard error; a warning does not stop them. `lus run` builds for this machine into a
temporary directory and runs the program with no standard input; what it
printed is passed on when it ends, and the status is the program's, or 1
when a signal killed it. On a machine that is neither target `lus run` is
status 2. A dump prints what one phase made on standard output and the
diagnostics on standard error; `dump core` elaborates and `dump rir` lowers
for `--target`, else the default target.

| Status | Meaning |
|---|---|
| 0 | no error |
| 1 | the run reported errors, or warnings under `--deny-warnings`. A refusal of the kernel (LUS7001) and a fault the compiler found in its own data (LUS9003) are errors of the run too |
| 2 | a wrong use, a file that cannot be read or written, or `clang` could not do its part |
| 3 | the compiler went wrong where no diagnostic could say so: a panic, or no LLVM IR for a lowered program. It prints `lus: internal error: REASON` |

### 3.10 The cache of checking

A check keeps what it made in the store of this compiler, and a later check
takes it in place of making it again. The store is one SQLite file per
compiler, shared by every process of the machine (`lus_cache`). The
compiler is known by a hash of the sources that build what checks a program
and the command that writes what a check found, of the script that makes
the hash, and of the compiler, profile, features and flags that build them
(`lus_elab/build.rs`), so two builds of the same sources share one store,
and a build of other sources never meets what another kept.

| Part | Key | Taken when |
|---|---|---|
| A whole `check` | the compiler, the arguments, the directory | every question the check asked of the file system has the same answer: the text of each file it read, what each path it asked of is, the files under each directory it listed. A file whose size, times and inode are those the store saw it with is not read again, but for one changed less than 2 s before the store saw it. What it wrote and its status are written again |
| A block: a top-level statement, until the levels design's blocks | its tokens without layout, its module and the name of its item; what each name it writes reaches from its module, and in each module so reached among that module's names, each by the identity elaboration reads; the tables of the signature as it begins, each thing by its identity | found under the key: no read is checked. What it made is made again from its entry, each thing outside it named by an identity this run maps back to its own things |
| The verdict of the kernel on a global or a cycle | the identity the kernel reads of the global, and the tables of the signature as its piece went to the kernel | found under the key, and each global and type former the kernel read, listed in the record, is in the run |

The identity of a thing (`lus_term::identity`) is a hash of what another
block can observe of it, over the identities of what it names: a Merkle
hash, made apart from ids, places and the run. A term hashes each node from
its kind, its data and the hashes of what it holds, with a thing outside
the term by its identity, and every name by its text, since a name a call
or a field reads may stand anywhere a type or an unfolded body holds one;
a name the checker makes, with `#`, counts only up to the `#`, since its
number is the run's. A block is hashed as one unit: inside it a global, a
type former, a constructor or a level counts by its place among those the
block made, so a cycle needs no fixed point. Each thing is salted by the
qualified name of its item, so two items written alike stay two things,
and an identity names one thing of a run. A global counts its kind,
whether it unfolds, its type, its body when it unfolds, what the signature
says of it and its level context by position; a type former its
telescopes, level, class, constructors and context. A decided hole counts
its goal alone: no reader of a block's terms depends on what its decision
found, which the passes attach later.

The identity elaboration reads is given to the things of a block as the
block ends. A global declared ahead gets one of its declaration then,
which is all a block before its body reads of it, and another with its
body in the block that gives it. Its first identity still finds it, and a
block record names each thing by the identity it had as the block ended,
so a run that takes the record before the body finds it by that. A level named in the table of one statement
(`LevelId::written`, an inner level) counts as the block's own wherever it
stands, since the same number in another block is another level. The
lowest level is made before the first statement, so a block taken and one
elaborated read it alike. The identity the kernel reads counts every body,
what each decision found, and what the tables of the passes say of each
global, binding, loop, type former and constructor, the bindings and loops
by the place of their ops in the walk. A global gets it when its piece goes
to the kernel, once the passes ran over it; the globals and type formers of
the piece are hashed by strongly connected components of what they name. A
level a term names that no level context holds, of no block before and not
the lowest, counts as the block's own by where it is first named; the
levels design leaves none. The tables of the signature count a level of no
block, as an equation's goal names, by where they first name it.

A thing that names one with no identity has none, and no record names it.
The entry of a block is its terms as a piece of the store
(`lus_term::store::portable`), the levels it made with their constraints,
its type formers and constructors, its globals with what the signature
says of each, the names of the table of builtins it declared, its fuels,
and what the plain function of an async function saw at each `await`. It is
written as the run ends, once the passes attached what they decide of its
terms. A block whose statement has an error, writes what an earlier
statement made, defines what an earlier statement declared, adds an async
function, or changes the equations or the first thread of the table of
builtins is not kept. The passes run again over a block taken: what they
find of it rests on what they found of its callees, which no key holds.
The kernel's bytes of a verdict name globals, type formers, constructors
and levels by their place in a list of identities, which a later run maps
back to its own things. The identity the kernel reads of a
global names everything outside it by the identity the kernel reads of
that, hashed by strongly connected components callees first, so it
covers every body and table its check can reach: the kernel notes no
reads for a kept check (`lus_kernel::Checking::trace_reads`).

A decided hole is kept too. Its record (`lus_elab::cache::holes`) is
keyed by what the decision reads, in the order of the scope: the goal
closed over the binders of its site, the proof and the type of each
hypothesis of the site, as terms over those binders, and the value of each
local definition a branch put in force, quoted there, with each other
thing by its identity. A level of no block, a decided hole of the site
and a place in the source count by where the key first reads them. The
key also holds the keys of the goals of the statement decided before it:
a decision reads what those kept of the scope (`lus_elab::reads`), which a
goal taken keeps none of, so a goal is taken only after goals decided or
taken alike. A goal decided with no key ends that chain for the
statement.

The record is the closed term the decision gave, and what the decision
gave the level graph and the levels named in `Cx`: the levels it made, its
constraints and notes, and the inner levels and instances it named, in
order. Each level is one the decision made or named, by its place, the
lowest, one of an identified block by its identity, or one the goal names.
Taking a record gives all of it again in that order, so the run goes on as
one that decides the goal. A decision is not kept when it set the lowest
level, made a level of `above`, made the graph read an instance the
checker wrote, or named a level outside these. Two marks linked before are
not linked again, and a constraint held is not added again
(`lus_core::level`): a conversion remembered from a decision is made again
by a run that took it, and must find the graph as it was.

| Variable | What it does |
|---|---|
| `LUS_CACHE` | `on` (the default of `lus check`), `off` or `verify`. `verify` takes nothing: it checks as with no cache and compares what it makes with what the cache would have given (each block, verdict and decided goal) and with what a whole check kept: a difference is said on standard error, and the status is 3. The constraints and the links of marks of a block compare as sets |
| `LUS_CACHE_DIR` | The directory of the stores, in place of the user's cache directory |
| `LUS_CACHE_FROM` | Stores of other machines, read only, asked after the local one |
| `LUS_CACHE_SAY` | Says what a run took and kept |
| `LUS_CACHE_DEBUG` | Says why a block was not taken or not kept |
| `LUS_CACHE_RUNS=off` | Leave out whole checks, so the rest can be measured |

The file holds results: a `result` table from a key to the BLAKE3 hash of
a blob and the day it was last used, and a `blob` table of the bytes of
each blob compressed with zstd, shared by every key that made them. A
reader checks the key of the row it is given and the hash of the bytes it
decompresses, so a torn, flipped or forged row is a miss. Each connection
writes its results on a thread of its own, which hashes, compresses and
commits them in batches every 50 ms; checking never waits on SQLite, and a
run flushes the thread before it ends. Connections run with
`synchronous=OFF`: a crash of the system may lose the last commits or break
the file, a broken file is set aside and made anew, and nothing lost is read
as kept.

Once a day the GC removes the results not used for 30 days, then those used
longest ago while the blobs pass 8 GiB, then the blobs no result names,
then the stores of other compilers and the files set aside as broken: those
not written for 30 days, then those written longest ago while the directory
passes 8 GiB, but for one written in the last hour, which a process may
still have open. A store on a network file system is not opened: WAL needs
memory shared by every process of the file.

No process waits long on another. A write waits 2 s for the writer before
it, then drops its batch. A whole check takes a lock of its key when the
store did not hold it, and one that finds the lock held waits for it 3 s at
most, then asks the store again; the lock is held until what the check made
is kept.

What a store holds is read as untrusted, since `LUS_CACHE_FROM` names stores
of other machines and a file may be damaged: a blob whose bytes miss their
hash is dropped, and a record that does not read back whole is none. A file
is read again where the system gives no inode or ctime.

Only `lus check` uses the cache: the driver opens it and hands it to the
elaborator. `lus build`, `lus run`, `lus dump` and the tests take none, and
a run that reports its holes takes nothing.

A check that takes from the store writes what a check with no cache
writes. The tests of the repository run with no store.

## 4. Memory, tokens and what is trusted

### 4.1 The forms of memory

Everything of memory is a declaration of the library, typed as any call is,
but for the forms below. Each is a `Term::Form`, typed by
`lus_core::check::tokens` (`Sized` by `check::typing`, with the terms) and
again by `lus_kernel::forms`, and lowered by
`lus_backend::lower::body::memory`. An address is a value, `Pointer(T)`, and the
right to use it is a token, `Access(T, at, content, part)`.

| Form | What it is |
|---|---|
| `Cell(T)` | The cell of a local with an address. It stands as the value of a `Let`, whose body is the scope of the cell, and gives the address, the whole access to the cell, empty, and the frame mark |
| `Frame(at)` | The type of the frame mark: the right to end the cell, which only the `Let` of a `Cell` gives |
| `End(frame, access)` | The end of the cell: it takes the frame mark and the whole access |
| `Field(at, k, name)` | The address of field `k`, named `name`, of the record at `at` |
| `Cut(access)` | The cut of an access to a record by field: the shell of the record, then the access to the cell of each field that is not erased, or the token the field is. Of the `Device` of a record, the `Device` of each field in the program and no shell (`lang.md` 4.6) |
| `Outer(at, field, proof)` | `outer` of `memory.lus`, C's `container_of` (`lang.md` 2.10): `at` runs; `field`, erased, is the address of a field of a record written as the form `Field` or `Arm`, of the type of `at`, as the checker writes it once reduced; `proof`, erased, says `at` is it. Its type is a `Pointer` of the record, and it evaluates to the record's address. The backend lowers it to `at` less the offset of the field |
| `Begin(at, access, C)` | The start of the constructor `C` in the empty cell at `at` (`lang.md` 2.10). The access is whole and empty, at `at`. It gives what the cut of that cell at `C` gives: the empty access to the cell of each field in the program, then the shell, which keeps `C` in its `kept`. The kernel checks that `C` is a constructor of the type of the cell, seen there. It is the one form of memory that runs: the backend stores the tag of `C` where the layout keeps one, and nothing at the niche shape or for a record. The strict machines of the checker and of the kernel run it as the cell coming to hold `C` with every field empty |
| `Mend(content, parts)` | The mend: the shell and the parts give back the access to the record with that content. Of a `Device`, the address of the record and the `Device` of each field in the program give back the `Device` of the record |
| `Bytes(s)`, `Frozen(s)` | A string literal: its bytes, the `Text` it is in an erased position, and the fact `Frozen` that nobody writes or frees them |
| `ConstantRef(g)`, `ConstantFrozen(g)` | `.pointer` of a constant: the address of its value in read-only static data, and the fact `Frozen` of it |
| `ValueRef(T, v)`, `ValueFrozen(T, v)` | `.pointer` of a key or of a local constant: the address of that closed value of type `T` in read-only static data, which each instance of the body holds, and the fact `Frozen` of it. The value is checked against `T`, and the value form of an array is its list (`lang.md` 2.15). Two of one value are one address |
| `Sized(list, proof)` | A list given for an array, with the proof of `Equal(length(list), n)` (`lang.md` 2.10). It stands in an erased position only, and computes to the list |
| `At(at, values)` | The address `at` of a cell of a some-type at its full type, at `values`, the values of the parameters the some-type leaves out (`lang.md` 2.10). Each value is checked, erased, against the type of its parameter, and the type is a `Pointer` of the type of the value at them. The checker writes the values where it reads such an address at a full type: in an erased position, from its unification, and in the tokens a cut or a cell taken at its full type gives, from the content stated. The kernel finds no value for it. It computes to `at`, and forcing sees through it, as through `Sized`; a quote keeps it. It lowers to `at` |
| `View(at, access)` | The address `at` of a cell of a some-type viewed at the parameters `access` states: the access, or the shell its cut left, says the cell holds `.Initialized(value)`, and the type is a `Pointer` of the type of the field `self` of `value` at the fields `value` packs. The kernel projects those fields; it searches nothing, so a view carries no values of its own (`lang.md` 2.10). It computes to `at`, and the access stands erased |

Where the checker leaves an address of a cell of a some-type bare in a binder of a full type, the kernel reads the values off that type, first-order (`lus_kernel::forms::at_some_values`, `full_cell` and `full_address`). This is left only where unification filled an erased argument with the address, in `std/driver.lus` and the steps of async functions. Decided, not done yet: the checker writes `At` there too, when it writes the solved arguments of a call, where the type of the binder is known; the three functions then go.

`Cell`, `End`, `Cut`, `Begin` and `Mend` make or take a token, so each
stands in code only, as a call that is no term does. The shell is what a
cut or a start leaves of the record: it holds the fields that are erased,
and the constructor a start named, and the mend takes it back. A `Part` is data of `memory.lus`, and its literal is a value of it.

### 4.2 Tokens

A token is a value held `tracked` (`lang.md` 4.6): a local, named or not,
or a field of a local that holds a record, at any depth. The types of
tokens are declarations of the library: `Access`, `Allocation` and `Shell` of
`memory.lus`, `Device` of `device.lus`, `Seen` of `atomic.lus`, `Mask`,
`Opened` and `Stake` of `invariant.lus`, `Host` of
`effects.lus`, and the rest. `Frozen` of `memory.lus` is a fact, held at
`ghost` and copied as any fact is. The frame mark of a cell is the core form
`Frame`. The checker reads them by the ids the library table gives
(`lus_term::library`), held in `lus_term::signature::Builtins`.

**The tokens in scope** (`lus_elab::tokens`). A token is found as a path,
a local and the fields after it; a record is its fields, read 16 deep. The
context records each use of a token, where it stands and what took it
(`TokenUse`, `By`), so the search offers no token twice and an error says
where the one asked went (LUS4018). A read, a write, a move of the checker
and a fact it states take a token and give it back at its address, so such
a use is not where the token went; the calls that do are a list of library
names (`memory::GIVES_BACK`): the reads and writes, `as_bytes` and
`as_value`, and the pair facts `apart`, `agree` and `held_ranges_do_not_overlap`. What
one walk of the scope found is kept for the next request
(`tokens/scope.rs`) and read again only where a solution was taken back,
the definitions in force changed, or the type held an unknown.

**A request.** A binder declared `tracked` that a call, a constructor or a
tuple leaves out is a `Request`: its type, with the arguments the call
fixes and the unknowns it leaves. A candidate answers where each fixed
argument is its own: by conversion, by a proof of 3.2 for a `Natural` or an
`Integer`, and by the address for an address; an argument proved and not
convertible adds a cast. A candidate neither proved at the address asked
nor proved apart from it is LUS4008. Requests
are asked where their call ends, the ones that one candidate answers
first; one whose type waits on an unknown is asked again at the end of its
statement, the last time (LUS2002 there). Exactly one candidate answers, or
it is LUS4020, and several hypotheses that answer a proposition are
LUS2002; the search never guesses and never goes back, and the order
of the tokens in scope decides nothing. Where no candidate answers and the
type leaves one constructor visible here, or is a tuple type, the request
is built: each `tracked` field is a request of its own, eight builds deep
at most (LUS9006). A constructor that is not visible is LUS4022. Where a
token in scope holds what is asked inside a type of one constructor, it is
taken apart in front of the statement, as a pattern would.

**Moves.** Where the tokens in scope hold what a request asks but not as
one token, the search answers with a move (`lus_elab::moves`, `Move`): the
statement is undone, the move is written in front of it, and the statement
is elaborated again under it. By part, an `Access`, an `Allocation`, a `Stake`,
a `Device` and a `Seen` answer by their parts together: they are split
where too little is held and joined where two parts answer (`split_part`,
`join_part` and the like). By place, an
`Access` and a `Device` are cut and mended by field, as the forms `Cut` and
`Mend` (section 4.1), and by range and by cell, as `cut`, `mend`,
`as_cell` and `as_array` of `memory.lus` and their `device.lus` twins; an
access also moves between a cell and its bytes (`as_bytes` and `as_value`
of `bytes.lus`) and is read through a `Frozen` (`thaw`). The other moves
take a token apart as a pattern would (`Open`, and `OpenContent` through
`full_content_is_initialized_filled_value`), forget one (`Forget`, `ForgetCells`), spread an array of
accesses into its cells and gather them back (`Spread`, `Gather`), split on
the case of an address (`Case`), and state a pair fact (`Pair`)
(`moves::Kind`). An address is one path
(`lus_elab::address`): a root and its steps, a field, a cell, a range and
the bytes of a cell, read as written or through the equation in scope that
`index` or `slice` left. `memory::pieces` walks that path outwards once,
and at each level takes the token held there, or cuts by the next step,
so a field of a cell of an array, or a cell of an array of arrays, is
reached step by step. Two addresses are apart where their paths part: at
two fields, or at two runs of ranges and cells over one array that cover no
cell in common. A run is brought to the cells it covers by the laws of
addresses (`lang.md` 3.2), computed where its numbers are written out, and
otherwise 3.1 is asked whether one ends at or before the start of the
other (`memory::runs_apart`).
A statement writes at most 64 moves, and a mend, by field or of an array,
nests at most 64 deep (LUS9002, section 6). `lus_elab::facts` states the facts of tokens
the same way, in front of the statement: for each access in scope with no
fact yet, `placed`, `bounded` or `below_frozen`, a call that takes the
access and gives it back with the fact; and for two tokens, `apart`,
`agree` or `held_ranges_do_not_overlap`, where a request or a goal reads them, and only
when the goal names every variable of the fact. No pair is stated for a
goal that names no variable and that 3.1 decides with no hypothesis. What
the call of a pair asks of 3.1 is asked first where the request stands: a
goal refuted there is refuted in front of the statement too, where fewer
facts stand, so the pair is declined with no move and the statement is not
elaborated again. A pair the checker cannot state in front of the
statement is LUS9006.

**Through a `match` and a loop** (`lus_elab::meets`). A `match`, and so an
`else`, is walked once to find what its first branch that falls through
leaves; each other branch has to leave the same tokens, and the `match`
gives a tuple of its value and those tokens. A branch that leaves fewer or
more, or a loop whose turns differ from the state it was given, is LUS4023;
contents that differ by branch become one token whose content is open. A
loop takes the unused tokens its body uses as states of its own, asked at
each `self`; at an exit the tokens leave as at a branch.

So the core holds every move as a term, and the passes and the kernel count
the uses of a token as they count any variable (`lus_core::check::usage`,
`lus_kernel::marks`). Nothing of the search is trusted.

`main` holds three kinds of token that no name of the program reaches: the
`Mask` of the first thread at `.Top`, the access to each cell of static memory,
and the `Device` of each declared value. Each is bound at the start of
`main` and mentioned nowhere else (`lus_kernel::held`, `statics`).

### 4.3 The layout of a type

`layout(T)` of the prelude is declared with no body, and gives a value of
`Layout`: scalars, arrays, `Unaligned`, records as a chain of fields at
their offsets, and the three shapes of a type of several constructors:
`.Tagged`, `.OneWord`, which keeps the record of its empty constructor
beside the one that holds the address, and `.Untagged`. `rep` is its value
half: a value seen through its layout, as a scalar's bytes, and for an
address its number and reach beside them, the list of the contents of an
array, the chain of a record's fields, and which constructor a value is;
`rep` is stuck at the address of code and at a `Thread`. The declared
types of the backend's table are scalars: `FixedInteger`, `Float`, `Vector` of
`simd.lus`, `Byte`, `Pointer` and `Thread`. A vector is one unsigned number of
all its lanes, up to 512 bytes, and `rep` gives the digits of its
`vector_bits`, which unfold to its lanes. `size`, `align`, `NoSize`, `whole`, `Filled`, `to_bytes`,
`Valid` and `Kept` are definitions over the two (`lang.md` 2.10, 3.3, 3.5).

Each checker computes `layout` and `rep` by its own rule, one former at a
time, by the table of `lang.md` 2.10 and section 5: `lus_core::layout` and
`lus_kernel::size`. An array and an `Unaligned` give the layout of what
they hold as a call of `layout`, whatever it is, so `size(Array(T, n))` is
`n` times `size(T)` by conversion. Conversion knows no local: a record is
laid out where the layout of each of its fields is known, and a type of
several constructors where its parameters name no variable too, since
whether it needs a tag is read by unification. A type asked inside its own
layout holds itself, and the inner call is stuck. Anywhere else the call
is stuck, and `size(T)` is an atom of 3.1. A type of class `ghost` or `tracked`
has no byte, and is laid out with a field no byte holds, so that bytes give
no value of it. A field takes the bytes and the alignment of its own
layout, so `Array(u64, 0)` aligns the next field as a `u64` does. A type
of several constructors of which one only has no field of a type of no
constructor is laid out as that one alone, a record
(`lus_core::layout::built_alone`, which the backend calls too, and
`size::holds_nothing` in the kernel), and `rep` is stuck there.

The checker lays out a type under the locals in scope too, with their
classes (`lus_core::layout::laid`): `Valid` and `Kept` read there the shape
and the numbers of a type of several constructors and the size behind a
`Pointer`, and a `match` reads whether its scrutinee has no byte (`no_byte`;
whether a type of several constructors needs a tag is `class::needs_tag`,
`lang.md` 3.3). `lus_core::valid` reads the bytes of 3.5 by its own walk
over the type, which places the fields of a record itself, by the rule of
section 5, since it stops at the first field that no bytes make or whose
layout is not known. It holds what a layout does not: the name of each
field, the type behind each `Pointer`, whether a part no bytes make is erased
or tracked, and which part has no known layout. The walk answers no value
wherever `whole(layout(T))` is `.No`: a part erased or tracked, the
address of code, cells of no size, several constructors with no tag.

The backend lays out each type it compiles from the kernel's answers (no
size, the one constructor built, the tag, the bounds of a field) and by its
own rule for what the runtime IR holds (`lus_backend::lower::leaves`,
`lus_backend::layout`). `lus_cli::layouts` holds that against `layout(T)` as
the kernel computes it, from the kernel's value of each type: the size, the
alignment, the offset and the size of each leaf, and of a type of several
constructors where its fields start and which constructor of one word holds
the address. A build goes on only where the two agree. A type at which
`layout` is stuck is not compared: no proof reads a number of it. A test
holds the checker's layout against the kernel's, over the types of `std/`
and `examples/` that take no argument, at least 40 of them.

### 4.4 What the kernel trusts

The kernel believes these and nothing else. Every other statement is a
definition or a lemma of the library that it types, or an `external` of
`std/`, each one stated in `lang.md` and taken as written.

| What | Where in the kernel |
|---|---|
| The base theory: functions, inductive types, `match`, levels, positivity, recursion, conversion | `typing`, `eval`, `conv`, `value`, `matching`, `positivity`, `ending`, `level` |
| Classes, kinds of function, counting, actions, what a term mentions where it runs | `class`, `marks`, `action`, `running` |
| The judgments read off the formation of a type: `depth`, `Splits`, `Objective`, `NoMask`, and that no field stores a mask | `formation`, `depth`, `objective`, `forms` |
| Native numbers: a closed `Natural` in binary, the functions of the prelude on it, and the externs of `fixed_integers.lus` and of `floats.lus` on literals | `eval`, `integers`, `floats` |
| A repeat of a closed count: `replicate(n, e)` kept as the call, with its `length` and its cells read off it, and two compared by count and copy | `eval`, `conv` |
| The arithmetic of 3.1: the readings of a certificate, their fold, and the checker of certificates | `arith`, `read_form`, `certificate` |
| A `decided` term is compared by its goal | `conv` |
| Arrays: `n` cells at consecutive addresses, and an erased array as the list of its contents with its length | `cells` |
| `layout` and `rep` | `size` |
| The forms of memory | `forms` |
| The rules on `main`, on cells of static memory and on an open invariant | `held`, `statics`, `atomic` |
| The orders each atomic instruction admits | `order` |
| The strict evaluator of `constant`, with its memory and the allocators of `memory.lus` | `strict`, `memory` |

A verdict taken from the store (section 3.10) is trusted as the kernel's
own: the kernel accepted that global, in that state of what it read, in
an earlier run of this compiler. The store is written only by this user's
processes, and a store of another machine is read only. `LUS_CACHE=verify`
checks again.

The kernel computes `layout` and `rep` (`size`), and many externs speak
of what they give. Those `lang.md` 0 names as trusted of bytes are
`layout_apart`, that the parts of a whole layout lie apart; `held` and
`held_bounded`, that a value in hand is filled and has every address
bounded, which the kernel checks only by whether the value is in hand;
`low_byte`, `from_numbers` and `address_as` with their laws;
`from_to_bytes`; and `value_piece`, the order of the bytes of an address
(`lang.md` 0, 3.5). The others speak of `layout` or `rep` too, and the
model proves them over its own reading of the two (`model/README.md`):
`value_number`; `as_bytes`, `as_full_bytes`, `as_value` and `as_uninitialized`,
the access to a cell as the access to its bytes; `pack_unpack` and
`unpack_pack`, through which `rep` reads an `Unaligned`; `retype` and
its laws; and `resolve` of `prophecy.lus`, which takes `Filled` and
`Valid`. `copy_bytes` and `freeze_bytes` are what LLVM says of `memcpy`
and `freeze`.

## 5. Errors

The codes are the table of `lang.md` section 8: 121 rows, 101 codes and 20
retired. `lus_diag::codes` holds each code as a constant with its title,
word for word the "Error" column, and `RETIRED` the numbers the language no
longer has: a retired code keeps its row, marked retired, and no constant
takes its number. The tests of that file read the table of `lang.md` and
fail where the two differ: a title, a constant with no row, a retired code
with no row, a constant on a retired number. A code never changes and is
never used again.

The first digit is the phase: 0 syntax, 1 names and modules, 2 types,
3 holes, 4 usage, 5 recursion, 6 layout, 7 the kernel, 9 the compiler's own
limits and faults.

**A diagnostic** (`lus_diag::diagnostic::Diagnostic`) is a code, a place (a
file and a span of bytes), a message of one line, the named data the row of
`lang.md` 8 says the error shows, in that order, and notes, each a place
and a line. It is made where the names and the places are known: in
`lus_syntax` for syntax; in `lus_elab` for modules, names and types
(`error`, `graph`, `items`), and for the passes over the core and the kernel, whose refusals `passes`
and `kernel` turn into codes; in `lus_cli::lowering` for the lowering. `lus_core`, `lus_kernel` and `lus_backend` answer with
data and an origin, which `lus_elab` maps to a place (section 2).
`diagnostic::sort` orders the errors of a run by the order of their files
in the session (`lang.md` 8), then by span and by code. `lus_diag::text`
prints one with its source line and carets under the span, and
`lus_diag::json` as one object on one line, with the fields `code`,
`error`, `file`, `start`, `end`, `message`, `data`, `notes` and `edits`; the writer
is by hand. The edits of an error of spelling are made where the error is
(`lus_elab::edits` finds a binder's declaration by the place its binder
keeps, and writes the entries of a call again), and `lus_cli::fix` applies
them for `--fix`.

**LUS7001 is a refusal of what the checker wrote.** The checker accepted a
definition and the kernel refused a term, a table, a certificate or a level
the checker wrote. The program is not wrong: it is a fault of the compiler.
The error names the definition and the rule the kernel found broken, and a
note says it is a bug in the compiler and that the file that shows it is
worth reporting. A rule of the program that the kernel alone checks is
reported under its own code (section 3.5); the first digit of a code names
the rule, not the crate that checks it.

**LUS9xxx are limits and faults of the compiler**, never a verdict on the
program. Section 6 lists every limit with what meeting it gives.

| Code | When |
|---|---|
| LUS9002 | A limit that decides nothing of the program: a term deeper than 10,000 (`lus_term::error::MAX_DEPTH`), or a definition whose checking evaluates more than 10,000,000 calls; a goal of 3.1 not proved where a limit of what the hole reads cut its reading, which shows no counterexample; a request for a token not answered within the 64 moves of a statement, with the error it would be with no move and a note that says the limit was met; a request whose comparison with a token in scope went past one of these limits, with the error it would be and a note that names the limit; a limit of the kernel (section 3.5), at the definition; in the lowering, types nested more than 256 deep by value |
| LUS9003 | The compiler found its own data wrong: a malformed term or id; a site of the elaborator that no source reaches; a search whose certificate the checker refused, whose model is no solution, or whose work passed its budget (section 6); a type the checker and the backend lay out apart; an erased binder read where a generic body runs |
| LUS9005 | A `constant` that ran more than 10,000,000 steps, nested more than 2,000 deep on the machine stack (a call not in tail position, an argument, a scrutinee; a tail call does not count), or held more than 2^24 cells and elements (`lus_core::strict`) |
| LUS9006 | A read that needs more than eight splits on two indices; a request whose address is stuck on more than eight scrutinees; a request nested in a ninth build; a fact of two tokens the checker could not state in front of a statement |

## 6. Limits of the compiler

A limit is an answer of the compiler, not a verdict on the program. None is
a rule of the language.

| Limit | Value | Where | What happens |
|---|---|---|---|
| Nesting in the parser | 256 levels | `lus_syntax::parser::MAX_DEPTH` | LUS0007, and the statement is given up |
| Size of a source file | 2^32 - 1 bytes, since a span is a `u32` (`lus_diag::span`) | `lus_elab::files::MAX_BYTES` | the file is not read: "too large: a source file is at most 4294967295 bytes" |
| Depth of evaluation, conversion, typing, a pass and a certificate | 10,000 | `lus_term::error::MAX_DEPTH` | LUS9002 |
| Calls evaluated while one definition is checked | 10,000,000 | `lus_elab::ctx` | LUS9002 |
| Values of the checker alive at once, in the regions of the definitions open | 16 GiB of address space on 64-bit Linux and macOS, 1 GiB of memory elsewhere | `lus_core::region::CAGE` | the compiler stops with an internal error |
| Steps of one `constant` | 10,000,000 | `lus_core::strict` | LUS9005 |
| Nesting of calls not in tail position in one `constant` | 2,000 | `lus_core::strict` | LUS9005 |
| Cells and elements alive in the checker's memory | 2^24 | `lus_core::strict::memory` | LUS9005 |
| Turns of one `constant` that see through a definition, a solved unknown or a local before a step | 100,000 | `lus_core::strict` | LUS9005, named as the limit of depth |
| Records on a path into a value, read for hypotheses or for a token | 10,000 deep (`lus_term::error::MAX_DEPTH`), each charged to the work of the definition (`lus_elab::path::Seen`) | `lus_elab::hypotheses`, `lus_elab::tokens` | deeper fields are not read. For hypotheses a note says so, and a goal not proved then is LUS9002, with the note and no counterexample; for a token, as the row below says |
| Equations between constructors one hole takes apart | 64 | `lus_elab::holes` | the rest are not taken apart, and a note says so. A goal not proved then is LUS9002, with the note and no counterexample |
| Work of the Omega search | 100,000,000 facts read | `lus_decide::omega` | LUS9003 |
| Work of the search over rationals | 10,000,000 facts read | `lus_decide::fourier` | LUS9003 |
| Splits on an undecided index in one content | 8 | `lus_decide::contents` | LUS9006 at a read |
| Builds nested in one request for a token | 8 | `lus_elab::tokens` | LUS9006 |
| Fields of a value the search for a token reads into | every field, down to 10,000 deep, and not into a field whose type is the type of a value above it on the path | `lus_elab::tokens` | a request that then finds no token is LUS9002, with a note that says the search did not read every field |
| Moves written for one statement | 64 | `lus_elab::moves` | LUS9002, with the message of the error the request would be with no move and a note that says the checker met the limit. An error that is LUS9006 already, as a fact of two tokens the checker could not state, stays LUS9006 |
| Moves nested in one mend of an array | 64 | `lus_elab::moves` | the same, with a note that names this limit |
| Types nested by value: an array in an array, a variant in a variant, a record in a record | 256 | `lus_backend::rir::MOST_NESTING`, which the lowering, the builder and verifier of the runtime IR and the emitter share | LUS9002, where the lowering meets it |
| Leaves of one struct, and of a value outside a cell | 4,096 | `lus_backend::rir` | an array past it, or a type of several constructors that holds one, or a record whose fields have more, or a type of several constructors whose constructors hold more scalars together, the tag counted, is held in a slot of the frame, or in static data for a constant |
| Binders of the definition a type read in a generic body names, past which their sets are not tried one by one | 8 | `lus_core::check::held` | the type gives one set of all of them, so a call is refused only where it erases all of them |
| Rounds over a cycle of definitions for the sets of `held` | 64 | `lus_core::check::held` | the sets are taken as they stand, and the backend's own check is the last word (LUS9003) |
| Depth of the lowering's walk over a term | 10,000 | `lus_backend::lower`, by `lus_term::error::MAX_DEPTH` | LUS9002 |
| Calls evaluated by one comparison of two types the lowering keys | 100,000 | `lus_backend::lower::types` | the two are two keys: an instance is lowered twice, never wrong |
| Leaves of one type held against the kernel's layout | 4,096 | `lus_cli::layouts` | a longer array is held by its size, its alignment and its first leaves |
| Formers open in one walk over the formation of a type, and formers it reads in all | 256 and 10,000 | `lus_core::walk` | LUS9002; where a field is asked whether it stores a mask, a reach that does not end is no mention |
| Depth of one reading of a layout | 10,000 | `lus_core::layout` | the type has no layout there, and `layout` is stuck |
| Depth of the fields of a fact `Objective` in scope read for what a lambda captures | 3 | `lus_core::check::usage` | deeper fields are not read |
| Cells of a value read for `Filled`, and runs of a layout or stretches of bytes read for `Valid` and `Kept` | 2^16 | `lus_core::filled`, `valid` | the hole is not decided |
| Scrutinees of an address that is a `match` | 8 | `lus_elab::cases` | LUS9006 |
| Steps of one outermost evaluation or conversion in the kernel | 1,000,000 | `lus_kernel::eval` | LUS9002 |
| Depth of evaluation, conversion and typing in the kernel | 10,000 | `lus_kernel::eval` | LUS9002 |
| Variables the kernel makes for the binders inside a value, in one run | 2^31 | `lus_kernel::eval` | LUS9002 |
| Width of a `power_of_two` the kernel computes | 2^16 bits | `lus_kernel::eval` | LUS9002 |
| Steps of one `constant` in the kernel, and nesting of its calls | 10,000,000 and 2,000 | `lus_kernel::strict` | LUS9002 |
| Slots of the cells alive in the kernel's memory | 2^24 | `lus_kernel::memory` | LUS9002 |
| Elements of a literal a type names one by one | 2^16 | `lus_kernel::cells` | LUS9002 |
| Formers open at once in a walk of the kernel over a type, and types it reads in all | 64 and 2^16 | `lus_kernel::formation` | LUS9002; for a field that stores a mask, a reach that does not end is no mention |
| Depth and types of one reading of a layout | 64 and 4,096 | `lus_kernel::size` | the reading stops, and the type has no layout there, as a record that holds itself |
| Binders of the type of a declared former read for its class | 256 | `lus_kernel::size` | LUS9002 |
| Depth of the fields of a local read for facts `Objective(X)` | 4 | `lus_kernel::typing` | deeper fields are not read |
| Depth of a record read for what `main` may leave | 32 | `lus_kernel::marks` | a deeper part is read as one that has to be used |
| Instances of definitions read from one call for the orders of atomic instructions | 65,536 | `lus_kernel::order` | LUS9002 |

**Places no program reaches.** The compiler checks every form of the
language, and LUS9001 is retired. Places of the elaborator that no program
reaches are LUS9003, a fault of the compiler: an expression, a statement or
a pattern the parser could not read, since a file with a syntax error is not
checked (`ElabError::never_reached`), and a block, a `match` or a loop
inside an expression that no statement binds in front of itself.

In the lowering: none. A constructor held in memory is laid out as a
struct of its fields, so an array held in it is in one piece, and a check
that it is is a fault of the compiler (LUS9003).

A library that lacks a name a form stands for is LUS1004: `Pointer` for `.pointer`
and a write through an index, `List` for a list or array literal, and
`cast` for a token found by a proof of its argument (`lang.md` 8).

## 7. Tests

`compiler/check.sh` runs `cargo fmt --all --check`,
`cargo clippy --workspace --all-targets -- -D warnings`,
`cargo nextest run --workspace --cargo-profile checked` and
`cargo test --workspace --doc --profile checked`.

The plain tests of a crate are one test binary: `tests/<crate>/main.rs`
declares one module for each suite, `tests/<crate>/<suite>.rs`, and the
helpers they share. Linking a test binary takes most of a test build, and
cargo makes one binary for each file at the top of `tests/`, so 23 binaries
link where 206 did. A suite with a `main` of its own, `harness = false` in
the crate's `Cargo.toml`, stays a file at the top of `tests/`: the fixture
suites of `lus_cli`, `run` of `lus_backend`, `corpus` of `lus_syntax` and
`mutants` of `lus_kernel`. A test keeps its name, so `cargo nextest run -p
lus_elab -E 'test(name)'` finds it as before; its path in the binary starts
with its suite, `elab_holes::the_second_hole_of_a_definition_reads_its_own_scope`.
On Linux the compiler and its tests link with `lld`, which
`compiler/.cargo/config.toml` asks for and `scripts/cloud-setup.sh`
installs, and the build cache keeps the test binaries.

`compiler/bench.sh` measures `lus check` of `std/` and `examples/` in the
release profile: the instructions the run retires, read from
`/usr/bin/time -l` on macOS and from `perf stat` on Linux, its time, and the
counts of `--timings`. A measurement on Linux without `perf` has the time,
the peak from GNU time and the counts, and no instructions.

On Linux the compiler needs `clang` of LLVM 21 (section 3.8), which Ubuntu
24.04 does not ship: `scripts/cloud-setup.sh` installs it from apt.llvm.org,
with the toolchain of `compiler/rust-toolchain.toml` and cargo-nextest, and is
the setup script of a cloud session's environment. `scripts/build-cache.sh`
downloads the build directory that the workflow
`.github/workflows/build-cache.yml` publishes as the one asset of the release
`build-cache`, one starting state for every session, so a session starts
with the crates compiled; the workflow runs when asked, `gh workflow run
"build cache" --ref BRANCH`, and seldom. `scripts/session-start.sh` runs at
the start of every session, does nothing outside the cloud, and in the cloud
brings that build directory to the published one, links it, dates every file
older than it except those the session's branch changed since the commit it
was built at, and starts a build in the background. `bench.sh save`
keeps a measurement as the baseline, in `compiler/target/bench/`, and
`bench.sh` compares the next one with it, line by line. The instructions
vary by a few tenths of a percent between runs of one binary, where the
time varies by several percent, so a change is read off the instructions
and the counts, and the time is what they cost.

The tests run in the profile `checked` of `compiler/Cargo.toml`: level 2 of
the optimizer, with the debug assertions, the overflow checks and the
incremental builds on, and no debug info. Measured on four cores, it runs
the suite in two thirds of the time of the plain test profile, and rebuilds
the tests after a change to one crate in half a minute.
Level 3 runs no faster. `CARGO_INCREMENTAL=0` in the environment overrides
the profile, turns the incremental builds off and brings back a rebuild of
five minutes, so it has no place in the environment of a run. The
incremental state takes about 4 GB beside a target of 2 GB. When the disk
runs short, deleting `compiler/target/checked/incremental` is safe: the
next build is a cold one and writes it again.

A program a test checks is a `.lus` file under `compiler/tests/`, never a
Rust string, so a tool that edits `.lus` files reaches every program of the
tests. The programs of the test module `SUITE` of the crate `PACKAGE` sit in
`compiler/tests/PACKAGE/SUITE/`, one `NAME.lus` for each, named after its
test, or a folder `NAME/` with a `main.lus` and the files beside it, with
the snapshots of the test beside them. A `roots` file in a directory, or in
the nearest one above, names the library its programs are checked over, as
`--root NAME=DIR` does, and the harness reads the same file. The module
`lus_testkit::programs` states the layout.

A snapshot is a file a test compares what the compiler gives with.
`LUS_BLESS=1` in the environment is the one switch that writes every kind of
them instead (`lus_testkit::snapshot`), and only those whose text changed:
`LUS_BLESS=1 cargo nextest run --workspace --cargo-profile checked
--no-fail-fast` writes them all, and `git diff` is the review. Read each one
before it is committed. It never writes a `//~` mark, what a program of
`build/` or `rir/` prints when it runs, or an expectation written in Rust.
A snapshot with no case beside it fails the suite of its directory.

A failing source file marks the errors it owes on their lines,
`//~ ERROR LUS3001`, and the set found has to be exactly the set marked:
that is what a failing case checks. The text of its run is a snapshot
`NAME.expected` only where the text is what the case tests, the wording, the
data or the notes of `lang.md` 8: where its comment says what its error
shows, and for a case of each code a suite marks. The crate doc of
`lus_testkit` gives the rule and why.

A missing `clang` fails a test and never skips it. On a machine that is
neither target, `backend.rs` returns without building.

**Fixtures in `compiler/tests/`**

| Folder | What it holds | Run by | What it proves |
|---|---|---|---|
| `syntax/ok`, `syntax/fail` | 48 small files, one for each form of the grammar, each with its AST; 57 files that fail, each with its `//~` markers, and the text of its errors (`.expected`) for one file of each code | `snapshots.rs`, `syntax_fail.rs`, `lus_syntax/tests/lus_syntax/fixtures.rs` | Each rule of 2.1, and each syntax error |
| `modules/ok`, `modules/fail`, `modules/lib` | Cases of roots, paths and names, over a small library, the failing ones marked with `//~`, with the text of their errors (`.expected`) where a note or the data is what they test | `modules.rs` | 2.9 and the errors of the top level |
| `elab/ladder` | `std/prelude.lus` cut into eight steps, each a prefix of the one after, each with its core. The last is the whole prelude | `lus_elab/tests/lus_elab/ladder.rs` | The prelude elaborates from its first line up |
| `elab/fail` | Programs the elaborator refuses, each a folder with a `main.lus` marked with `//~`, over the real `std/`, with its output (`.expected`) where the text is what it tests | `elab_fail.rs` | Each error of the elaborator outside the holes: the errors found are exactly the ones marked, and each code of a fixed list, of names, types, recursion and LUS9002, has a case |
| `holes/ok`, `holes/fail` | Programs that check with every hole decided, and programs whose holes fail, marked with `//~`, with their errors (`.expected`) where the goal, the hypotheses or the counterexample is what they test | `holes.rs` | Section 3 |
| `check/fail`, `check/erased.txt` | One folder for each program the passes refuse, over the real `std/`, its errors marked on their lines; and, for every definition of `prelude.lus` and `fixed_integers.lus`, whether it is erased and what it is still refused with | `lus_cli/tests/check_fail.rs`, `lus_elab/tests/lus_elab/passes.rs` | The errors of the passes and of the checks at the end of a definition: usage, recursion, positivity, kinds, actions, what is chosen at compile time, closed computations, the orders; and that every lemma of the library is erased and every function that runs is not |
| `build/` | Programs, each a folder with a `main.lus`, with what they print and their status (`.expected`). `NAME.example` names a file of `examples/`; a `NAME.c` beside a case is linked with it. `build/fail/` holds programs `check` accepts and `build` refuses, marked with `//~`, with the text of the errors of one program of each code | `build.rs` | Each is built once with the facts and once without, by one `lus build --also-no-attributes` that checks it once, and run: the two agree with the expected output. The build writes no warning, and refuses at a LUS7001, so this is also the kernel's test of these programs |
| `rir/` | Programs written by hand in the text form of the runtime IR, with their output, and C files some link with | `lus_backend/tests/run.rs`, and `interp.rs`, `rir_programs.rs`, `facts.rs`, `llvm.rs`, `abi.rs` in `lus_backend/tests/lus_backend/` | The emitter through `clang`, and the interpreter, give the same transcript, with the facts and without them |
| `parity/` | A program around `binary_search` of `examples/`, and the functions cut from the assembly of it and of the C file | `lus_cli/tests/lus_cli/parity.rs` | Parity with C, below |
| `lus_elab/`, `lus_kernel/`, `lus_cli/`, `lus_backend/`, `lus_syntax/` | The programs of the suites of each crate, by suite, beside their snapshots and the libraries they run over | the suite of the same name | What the suite says of it |

**Suites in `compiler/crates/*/tests`**

| Crate | Suites | What they hold |
|---|---|---|
| `lus_diag` | `render`, and the tests of `codes` | The text and JSON of a diagnostic, as snapshots; the table of codes against the table of `lang.md` 8 |
| `lus_syntax` | `rules`, `forms`, `errors`, `fixtures`, `corpus` | Each rule of the parser with what it accepts and refuses (`rules`); the tree of each form, as snapshots (`forms`); recovery after an error and after nesting too deep (`errors`); the syntax fixtures (`fixtures`); the library, up to 400 cuts spread over each of its files, and made-up texts, which no input makes the parser panic or loop on (`corpus`) |
| `lus_core` | by module: `eval`, `conv`, `typing`, `usage`, `recursion`, `positivity`, `ends`, `action`, `erased`, `class`, `objective`, `depth`, `nosize`, `filled`, `strict`, `memory`, `tokens`, `closed`, `translate`, `translate_int`, `index_unify`, `print`, `weaken`, `zonk`; across modules: `decided` and `written`, a form followed through every module that reads it | Core terms built with `lus_core::testing`, and snapshots of what `eval`, `conv`, `print` and `zonk` give. `layout`, `valid`, `order` and `chosen` are tested from source, in `lus_elab` and `lus_cli` |
| `lus_core` | `arith`, `arith_rational`, `count` | The certificates of 3.1, written by hand step by step as the checker reads them, over integers and over rationals; and the tree of uses at the depth limit, on a stack of its own |
| `lus_decide` | `omega`, `rationals`, `parts`, `closure`, `proof`, `computed`, `cells` | Every answer of a search is read back: a certificate through the checker, a counterexample against the problem, a proof term by its type |
| `lus_elab` | `elab`, `elab_*.rs`, `unify`, `rollback`, `ladder`, `passes`, `binder_order` | Source elaborated over a small prelude written by hand (`compiler/tests/lus_elab/lib`, read by `elab_lib`), over two small files for the operators (`compiler/tests/lus_elab/machine_lib/lib`), or over the real `std/` (`std_lib`), with snapshots of the core. A suite over `std/` runs the passes and then the kernel on the program, so each proof the checker writes is typed again by the kernel: `elab_valid`, `elab_bytes` and `elab_in_hand` hold those of `Valid` and `Kept`. `unify` solves equations built by hand; `rollback` holds that a rewind to a checkpoint leaves no trace |
| `lus_kernel` | by rule: `spine`, `matching`, `marks`, `ending`, `positivity`, `levels`, `size`, `cells`, `in_hand`, `memory`, `certificate`, `integers`, `parts`, `same_goal`, `cut_types`, and `strict` and `evidence`, which add programs on source | Each rule on core terms built with `lus_core::testing`: a term it accepts and one it refuses |
| `lus_kernel` | `refuse/` | One program for each rule the kernel checks, built by hand to break exactly that rule, beside the same program with the rule kept. The refusal has to name the term. A wrong core never comes out of the elaborator on purpose, so these are core terms |
| `lus_kernel` | on source, over `std/` or a small library: `source`, `formation`, `computed`, `atomic`, `nested_invariants`, `open_branches`, `statics`, `devices`, `table` | Programs elaborated by the real checker and asked of the kernel: what it accepts, and what it refuses for its reason |
| `lus_kernel` | `action_calls`, `array_lists`, `captures`, `const_steps`, `filled_proofs`, `key_places`, `lengths_given`, `orders`, `tracked_fields` | A rule the checker enforces first: the program it accepts is changed in one term, or in one entry of a table, as a checker that was wrong would give it, and the kernel alone refuses it |
| `lus_kernel` | `agree`, `agree_forms`, `decided` | The kernel beside the checker on the same terms: a type one infers the other infers, what one refuses the other refuses, and a certificate the search finds refutes the problem in the kernel too. A term no elaborator writes is asked of the kernel alone, by the reason its rule gives, with a fixture of `check/fail` or `elab/fail` where it has a source form |
| `lus_kernel` | `mutants` | One small change to the core or to a table of each program of the corpus, which the kernel has to refuse when it breaks a rule |
| `lus_backend` | `text`, `verify`, `interp`, `run`, `rir_programs` | The runtime IR: its text both ways, its verifier, its interpreter, and each program through `clang` |
| `lus_backend` | `floats`, `vectors` | Each instruction on floats and on vectors, on the corners of each type, interpreted and built by `clang` at `-O0` and `-O2`, each held to the integers and floats of Rust |
| `lus_backend` | `layout`, `abi` | The layout against what `clang` does on this machine, and the C ABI on both targets |
| `lus_backend` | `llvm`, `facts` | Snapshots of the LLVM IR, with the facts on and off, each handed to the real `clang` |
| `lus_backend` | `exports` | A program of the runtime IR with exports, linked with a C caller |
| `lus_backend` | `erase`, `leaves`, `instance`, `tracked`, `body_tokens`, `instructions`, `integers`, `widths`, `alias`, `elide`, `inline` | The lowering, on core terms built by hand, on programs of the runtime IR, or on source over a small library |
| `lus_cli` | `cli`, `check` | The command: arguments, output, status |
| `lus_cli` | `backend` | A program from its source through the checker, the lowering and `clang`, with no second check, so it says what the backend makes of what the checker accepts |
| `lus_cli` | `erased_states` | A `loop` state declared `ghost` and `.pointer` of a top-level name, through `lus check` over `std/` |
| `lus_cli` | `reference` | The code blocks of `lang.md`. A block marked `lus` is checked as a whole file, and reports exactly the errors its comments mark, by line and code. A `public` definition in any other block is the text of the definition of that name in `std/` or `examples/` |
| `lus_cli` | `differential` | Programs written from a seed by `lus_testkit::generate`, each built with the facts and without them, run, and interpreted from its runtime IR with the facts checked: a wrong fact or a wrong lowering shows as a run that differs |
| `lus_cli` | `library` | `lus check` over every file of `std/` and `examples/`: each reports no error and exits with 0 |
| `lus_cli` | `kernel` | `lus check` over the library, the examples, the decided holes and the ladder: the kernel refuses nothing the checker accepts. The build cases are the build test's |
| `lus_cli` | `kernel_library` | The kernel over `std/` and `examples/`, file by file, on every declaration the checker accepted, whatever the rest of the file did. Any refusal fails, and so does a file the kernel does not finish in 120 s |
| `lus_cli` | `work` | How many calls the checking of one definition evaluates, which is what LUS9002 limits. It pins five bounds: a statement is checked once whatever the branches before it; a hole costs what it reads and not what the scope holds; nor the facts that share no atom with its goal; `grow`, with some thirty facts in scope, stays within 3,300,000 calls; and reads of a constant do not hold the reads before them |

**The table of mutants.** The `mutants` test makes each mutation that
breaks a rule once in each definition where it applies. Every mutant of
every mutation, those that may give another well-typed program too, takes
hours, so it is the test `the_whole_table` of the same binary, ignored
unless asked for: `cargo test --release -p lus_kernel --test mutants --
--ignored the_whole_table --nocapture` prints the table, refused, accepted
and convertible, accepted and different, for each mutation, and fails after
naming each mutant that breaks a rule and passes.

**Parity with C.** `parity.rs` compares the hot loop of `binary_search` of
`examples/binary_search.lus` with the one of `bsearch` of
`examples/binary_search.c`, in the assembly `clang -O2` makes of each, on
both targets. The Luminus function is built through the program of
`compiler/tests/parity/binary_search/`, and read as its one instance. A
loop is the block from the label a backward conditional branch goes to, up
to that branch; the hot loop is the innermost one, whose label comes last,
and of those the one whose branch comes first, for both functions alike.
The Luminus loop passes when its function has no more backward conditional
branches than the C function, and the loop has no call and no trap, no
instruction of a class the C loop has none of, the same number of loads,
and at most as many instructions; an instruction of no known class fails
it. Nothing is linked, so both targets run on any machine with `clang`. The
functions cut from the assembly are snapshots under `compiler/tests/parity/`
for a reader. The verdict is computed from the cut text: a new `clang`
makes the snapshots differ until they are written again, and leaves the
verdict as it was.

## 8. References

Those of `lang.md` 7, and:

- Kovács, smalltt: glued evaluation, and at most one speculative attempt on
  any path into a term, which the values and the conversion of `lus_core`
  follow (`value`, `conv`). https://github.com/AndrasKovacs/smalltt
- Okasaki, *Purely Functional Data Structures*, 1998, 9.3: the
  skew-binary random-access list that an environment of `lus_core::value`
  is.
- Pratt, *Top Down Operator Precedence*, POPL 1973: the loop of the
  operators in the parser (section 3.1).
- Tarjan, *Depth-First Search and Linear Graph Algorithms*, SIAM Journal on
  Computing, 1972: `lus_core::components`.
- Zhou et al., *Mariposa: Measuring SMT Instability*, FMCAD 2023: why there
  is no SMT solver (section 1).
- nanoda_lib, a second kernel for Lean, in Rust; Carneiro, *Lean4Lean*,
  2024, which proves one: a second checker written apart (section 2).
- Kladov, *Against Query Based Compilers*, 2026: explicit phases (section
  1).
