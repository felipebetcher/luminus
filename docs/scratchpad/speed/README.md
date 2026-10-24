# Speed

What this round starts from. The notes of the round before are deleted;
git keeps them. `git show 8088441a:docs/scratchpad/classes/<file>` reads
any of them, and each `open-<name>.md` is cited below at the commit of its
last version.

## Goal

- `lus check --root std=std --root examples=examples std examples`, built
  in release, reports nothing, the kernel included, in under one second.
  The owner moved it here from the round before (2026-10-21): the language
  came first.
- The check is made fast by the right algorithms, data structures and
  patterns, the ones established projects and papers use: constant-cost
  checkpoints as rustc's undo logs, a context translated once for many
  queries, a quick check before reduction as in Lean's and Coq's
  conversion. A fast path for chosen cases is never written (owner,
  2026-10-19).
- No rule of `lang.md` changes for speed, and no answer changes: a program
  is accepted or refused as before, with the same errors.

## Where it stands

Measured on the trunk at 8088441a, release, a cloud machine of four cores,
three runs: 17.3 to 17.9 s, exit 0, nothing printed. `--timings` of one
run:

| Phase | Time |
|---|---|
| modules and names | 16 ms |
| types and holes | 15.8 s |
| passes over the core | 0.42 s |
| kernel | 1.68 s |

Earlier measures on other machines: 11 to 12 s (`language-left.md:594`),
24 s with the kernel at 2.1 s (`open-model.md`, f2d37ac3). Measure each
change on a quiet machine, median of three, before and after.

Speed work already on the trunk: kernel 6e65b6cd to c376f3e4, b244f33,
6960d4a3, df98a4a; core a6485ce8, cfdea49, 410b7d3; elab 12b3de6c and
eb895aba. Their measures are in `open-walk.md` (1afc4cc0) and
`open-messages.md` (6899653c).

## Measured, not done

**A statement and a hole cost more as the scope grows.** L248a, L254a,
L739b. This is most of "types and holes".
- The own time of a statement, outside `Decide::run`, on c0c7e20:
  widths.main 1 ms at 10 locals, 9 ms at 75, 24 ms at 175, 44 ms at 275;
  vec.grow 4 ms at 25, 15 ms at 75, 40 to 45 ms at 125. Zonking the types of
  the locals once per statement changes less than 10%.
- A hole: widths.main about 0.27 ms a fact, vec.grow about 0.64. In
  vec.grow, 70 of 151 hole decisions fail, most of them
  `memory::same_address`, and each rebuilds the closure of the whole scope.
- Reads of one constant: 54k, 203k and 904k calls at 5, 10 and 20 reads
  (`lus_cli/tests/work.rs`); twenty reads take about 1,157,000 calls. The
  fact of each read names the constant (2.10), so a hole compares its goal
  with the fact of every read before it. Plan: an index of the hypotheses
  in scope by head and closed arguments in `lus_decide/src/contents.rs`,
  `Run::by_hypothesis`.

**A profile of widths.lus** (callgrind, inclusive shares, from
`open-messages.md`):
- `Ctx::site_here` and `hypotheses::in_scope`, 9.5% (`gather` 6.0%,
  `refinements` 2.1%): each hole site gathers every hypothesis of the scope
  again. Plan: a per-local cache in `Reads` (`lus_elab/src/reads.rs`).
- `moves::step_of`, 4.9%: each call scanned every local for an `Eq` of
  addresses. M4 replaced it by `lus_elab/src/address.rs`; measure again
  before planning an index by forced side.
- `apply_spine`, 25%, through forcing and quoting (`unify::mentioned_metas`
  4.0%, `Ctx::rename` 2.5%, `call::Binders::under` 2.8%): an unknown is
  applied to the spine of the whole scope. That is the design of unknowns
  in `lus_core` eval.

**The hole state kept along a body.** Built, tested, not landed.
- `git show 8088441a:docs/scratchpad/classes/hole-state-draft.patch`
  applies on 6684baea: an undo trail on `Closure` and `Terms`
  (`lus_decide` closure.rs, proof.rs), `Reads` keeping the closure of a
  hole's first facts for the next hole, cut to the common prefix, and the
  kept state read under branch definitions by (level, push number).
- `hole-state-option-a-unfinished.patch` in the same folder, on top of the
  first, unfinished and not tested: record-field hypotheses keyed by their
  root local and path.
- Result: no hole decided differently over the whole suite, but types and
  holes of std and examples went from about 23.1 to 21.7 s, and the slopes
  did not move (vec.grow 0.68 to 0.71 ms a fact).
- Left to try: key the record-field hypotheses (`held.self.len_ok`), which
  have no local, so no prefix starts; in `arithmetic_leaves` (about 1.6 s of
  vec.grow), merge the facts' pairs first, as a prefix, which changes the
  decided terms and not the answers (option a). The bar set then: a 20%
  drop of types and holes over std and examples.

**The kernel.**
- `is_type` in matching: about 1.4 s on vec.lus.
- One environment frame per call: about 1M of 10.6M blocks are cells of
  one bound value, an estimated 2 to 3% of the kernel. It touches the users
  of `Env::split`.
- Native integer operations in its strict evaluator, and a cache of "is a
  type" or of inferred types by term and context. Not started.
- No memo of compared pairs in `conv.rs`.

**The core.**
- The walk of what may not end: a seen set made it slower and was reverted
  (98c06cd). Nothing else tried.
- The delayed parts of the strict evaluator keep only the variables their
  term mentions. Not started.

**`const`.** `const count_down(n = 100000)` takes about 1.8 s, half of it
in the kernel (R1857b).

**A loop with no measure forced in a type** runs to the depth limit before
LUS5005 is reported: about 15 s (`open-loops.md`, 799ace7a).

**The test suite.** Under nextest, 7874 tests in 1525 s, the slowest 192 s;
`compiler/.config/nextest.toml` names a test over 60 s as slow. T4 is now
about 8010 tests.

Gone: the profile patch once on `lane/core` is in no branch.

## Limits a large program meets

Named in `language-left.md:597-606`; check each against `compiler.md`
section 6 before taking it up, since some moved this round. A limit is no
missing feature, and raising one is no speed work by itself.
- The 24 atoms compared in a hole drop hypotheses with a note.
- N reads of a local array, one a statement: LUS9002 at 160, since the
  goal of a hole binds every local of its site.
- `mul` of large closed numbers under `const`: LUS9002.
- A local `Array(u64, 100000)` bound to a repeat: LUS7001, a limit of the
  kernel.
- The 64 moves of a statement and the eight builds of a request.

## Moved for another reason

None. Every item the sessions moved to this round is one of speed, above.

## Under discussion

Not rules, and not in `lang.md`; undecided, as the last round left them.

- **Freezing the heap.** A constant that holds addresses: the blocks moved
  into static data and the tokens consumed there (C++ P1974).
- **`rc.lus` and `pool.lus`.** A count of handles tied to the parts given
  out, and an allocator whose state is the access of its block.
- **Lazy iterators.** An `Iterator(I)` record whose `next` carries the
  termination evidence, and `map`, `filter`, `count` as functions over it.
  A cursor holds a part of the access of what it walks, with an index and
  its bound; the part comes back when the cursor is taken apart.
- **A runtime library.** The trait `Runtime`, out of `lang.md` 4.2 since
  `Event` and `Step(S, T)` are not decided; the `threads` instance; I/O
  operations that take a buffer's access into the operation and give it
  back with the completion.
- **Types from data.** `Record(tele)` and `Inductive(ctors)` behind the
  tuple type and `type { }`, a `Tele` in the prelude, `field(r, name)` with
  a closed name, no `match` on `Type`.
- **A typed `print`.** `fmt: const List(Char)` and the fields as keys, the
  `Display` instances passed in a record. Needs the one above, and `Char`.
- **An instance by value as an expansion**: whether a definition compiled
  per key is inlined at the call. For `lang.md` 5.
- **The closure of 3.2 and definitions.** Two calls convertible only after
  unfolding are two leaves. Whether to unfold once, and at what cost.
- **`pop` for `Vec`**, and a lint for `*` on a field that holds a resource.
- **A variable of a thread.** `memory.thread_static` gives a `const
  ThreadCell(T)`, and `memory.here(cell)` the address of this thread's own,
  with the `Mask` of the thread as its evidence: a fact could be sent to
  another thread. Each thread starts with the access of its own. It is what
  `errno` of C needs.
- **Leaving out the branch of D82** where a branch, a dependency or an
  `.Acquire` already follows the load.
