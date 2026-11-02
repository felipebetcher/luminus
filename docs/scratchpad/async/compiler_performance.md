# Compiler performance: what is left

Open, for the round that makes the checker faster and smaller. This round
made the step of an async function linear (defects.md 60). It also kept a
token read past solutions that cannot change it (`3817d97b`). What follows
was measured and not changed.

The programs are in `perf_programs/`. `seqK` awaits K children in sequence;
`loopK` awaits K children in each turn of a loop. `compiler_performance.patch`
holds the counters and the switches used below; apply it to measure:

- `LUS_WORK=1 lus check ...` prints, at the end of each definition:
  - `work`: calls, statements, hole sites and hypotheses read;
  - `tok`: kept token reads used, missing, invalidated and why;
  - `reads`: which field of the kept scope read's stamp moved;
  - `events`: moves, cuts, mends and token requests.
- `LUS_MEM=1` prints the resident size, the metas, the hole sites and the
  store's size at the end of each definition.
- `LUS_X_NOKERNEL`, `LUS_X_LAYOUTS`, `LUS_X_METAS` and `LUS_X_READ` turn off
  the kernel's thread, the layout cache, the types and solutions of released
  metas, and the kept scope read.

Callgrind: `valgrind --tool=callgrind lus check --root std=std P`, once per
program, since the count does not vary between runs. Use
`callgrind_annotate`, with `--inclusive=yes` for inclusive costs.

## A loop's part still grows faster than its children

The part of the step for a loop that awaits K children a turn (`echo#loop0`
in `loopK`), after `3817d97b`:

| K | calls | moves | cuts | mends | token requests | hypotheses per goal, before `3817d97b` |
|--:|--:|--:|--:|--:|--:|--:|
| 1 | 0.39 M | 10 | 6 | 12 | 106 | 46 |
| 2 | 1.26 M | 20 | 12 | 24 | 186 | 136 |
| 3 | 2.40 M | 30 | 18 | 36 | 264 | 239 |

The work done is linear in K; the cost of each step is not. Each step reads a
scope that grows with K. Callgrind of the whole check, `loop1` against
`loop3`, gives 55.4 G and 75.4 G instructions. The 19.5 G of self cost
between them is spread over evaluation (`eval_at`, value clones and drops,
`quote_in`, `Env::lookup`), with no function that owns it. Inclusive growth
from 1 to 3 children:

| function | growth |
|--|--:|
| `tokens::ask`, `settle_call` | +8.0 G |
| `Decide::decide` | +6.2 G |
| of which `equality_reading`, absent with 1 child | +4.1 G |
| `tokens::scope::read_from` | +3.7 G |

`moves::cut`, `mend` and `write_move` also grow by 12 to 14 G inclusive.
They wrap the statements after them, so that figure counts the rest of the
body and says little.

What was ruled out:

- Keeping the previous site's scope read and adding only the new locals. In
  `echo#loop0` of `loop3` the scope is read 70 times, and every read follows
  an overwrite of the store, so the stamp never allows it.
- A table of token reads that survives rewinds. It hit 14 times.

What is left to try:

- **Each step costs what changed.** Today a token request, a goal and a move
  read the scope as it stands. A likely shape is an index keyed by what a
  request asks, the token's former and address, updated when a local is
  pushed or the store is overwritten.
  - Before choosing, study Lean 4's persistent `LocalContext` and the
    discrimination trees and caches it uses for instances and `simp`
    lemmas, Iris proofmode's hypothesis lookup, and smalltt's or Agda's
    contexts.
- **The closure over equations.** `equality_reading` and `closing` close over
  every equation in scope: 4.1 G and 2.3 G in `loop3`. Close only over the
  equations connected to the goal through shared atoms, transitively, so
  that `a = b`, `b = c` with a goal on `a` and `c` keeps `b = c`.
  - A set of equations apart from the goal that is contradictory (`0 = 1`)
    proves any goal today. Check such sets once per scope to keep that, or
    state in lang.md 3.1 that the search ignores them.

## The peak of `lus check std/driver.lus`

169 MB resident. Without the kernel's thread it is 147 MB, so the kernel
checking the modules before it adds about 23 MB.

One definition makes most of it. `next` takes the resident size from
80 MB to 142 MB. It has only 29 hole sites, holding 4,662 copies of locals,
and makes 2,214 metas. So it is working memory while `next` is elaborated,
not something kept across definitions.

What was ruled out, by turning each off and measuring the peak:

| turned off | peak |
|--|--:|
| the layout cache, emptied at each definition | −0.3 MB |
| the types and solutions of released metas | −4.7 MB |
| the kept scope read | +4 MB |

The global values, the quote memo and `apart` are emptied at every
checkpoint already.

The heap at the peak, with dhat (`--features heap-profile`, stacks cut at 40
frames, no kernel thread), is 121 MB:

| what | size |
|--|--:|
| term store, vectors grown by doubling (`TermStore::add` 15.0 MB, `add_terms` 4.2 MB, `add_telescope` 2.6 MB) | 22 MB |
| metas: one vector of 13.1 MB (`fresh_in`), and `push_scope` 4.7 MB | 18 MB |
| evaluated core values (`Spine::push`, `match_value`, `eval_list`, `Lazy::new`, `global_value`) | 40 MB |

28 MB of those values were allocated more than 40 frames deep in the
evaluator, so the stack does not name who holds them. Whole stacks need
more memory than the cloud machine has.

**The `Lazy` hypothesis, not tested.** A glued value (`Unfold`) keeps its
unfolding in a `Lazy` for as long as the value lives. The value lives in a
local's type, a kept token read or a hole site, so every unfolding forced
while `next` is read stays alive with it. To test it, change `Lazy` so the
memo does not keep the unfolding past its use, measure the peak with dhat
once, and keep the change if the peak drops and the instructions do not
grow. Compare with how smalltt's glued values bound the same memo.

Two smaller targets: shrink the store's vectors and the metas' vector to
their length before the kernel copies the store, and drop the entries of
released metas that no later term names.

## Where a statement's cost goes, and what is larger than a small fix

Measured on `std/evented.lus` (82G instructions, 14,560 statements, about
5.6M instructions a statement). No single cause: the elaborator's time is
deciding holes (~30%), the class of types (~12%), the passes per
definition (~10%, legitimate work), checkpoint and rewind (~7%), tokens
(~6%) and unification (~6%), and each repeats when a statement is
elaborated again. The cost is not the length of a definition: small
definitions over `Tasks` with a loop cost 10 to 13 ms a line, against
0.4 ms on average. `touch_bells` (30 lines, 380 ms): its calls outside the
loop cost 2 to 7 ms, an empty loop 60 ms, one call with an implicit
`below` inside it 50 ms more.

Ruled out by measurement: the allocator (a never-free bump allocator gives
−1.6% instructions and is slower on the clock); the global value cache
kept across solved metas (no gain); the passes over each loop body (1.5
passes a loop, the discarded first pass is 2.4%).

Done on `perf/checker-small` (together −8.6% instructions on
`evented`, −9.4% on `ring`): rings before the content steps; a
checkpoint and a rewind that changed no entry keep the evaluator's
caches; a rewind drops only the origins it cut.

Larger, not done:

- **Reuse a hole's decision across a rewind: measured, not worth it.**
  Deciding holes through `Decide::solve` is 482 ms of 3.95 s of
  elaboration in `evented` (1,479 decided, 21 failed). Keyed by the
  printed closed goal and the definitions in force, 133 of them repeat
  one already decided: about 43 ms, 1% of elaboration. The printing the
  key needs cost more than that (+1.8% instructions); an exact key needs
  a structural hash of terms that ignores origins, for at most 1%. The
  earlier estimate counted failed decisions retried and work around the
  decision.
- **Copies a checkpoint takes: done.** The unifier's announced metas,
  the table bound in front, the deferred casts and the binders whose type
  waits are shared with the checkpoint and copied on change: on
  `evented`, 1.0% fewer instructions, 1.1% fewer allocations, peak 206 MB
  down to 196 MB. What is left around a checkpoint (`go_back`,
  `put_aside`/`put_back`, the locals' undo log dropped at
  `begin_definition`, about 1% each) frees what was made, and freeing and
  allocating are 12% and 13% of the time over every value: that is the
  representation of values.
- **Fewer elaborations of a statement.** A loop is elaborated to find its
  hidden states and again with them; a statement that needs a move or a
  part bound in front is undone and elaborated again. Every hole, class
  and token scan inside repeats. Elaborating once with what the first
  pass finds deferred, as rustc's typeck defers obligations, would remove
  the repeat at its source.
- **Content steps only for the facts a goal reaches.** Rings before the
  steps already skips them when a ring proves the goal; when none does,
  the steps still read every fact of the scope. Running them over the
  ring that failed first, then the whole scope, needs the steps to take a
  subset of the facts.
- **Class formula under `held && known`.** Never kept (23k
  recomputations, ~3%); keeping it is a fourth table beside the three
  kept formulas, and the rewind forgetting every formula is the larger
  half.

## Where the memory of values goes, case by case

Measured on `std/evented.lus` with a sampling allocator (one allocation in
997, with its stack and its lifetime) and a time profile. A check makes
58M allocations, 7.4 GB, while about 200 MB is live: half die before 100
more allocations are made. Freeing a value (the walk of `drop` and
`free`) is about 15% of the time, copying (`clone`) 6.5%, `malloc` 3.5%,
`memmove` 3%. What allocates:

| What | Allocations | Note |
|---|--:|---|
| runs of arguments (`eval_list`, `extend`) | 13% | 1 to 4 values of 48 bytes |
| environment nodes (`cons`) | 8.5% | 112 bytes, one per variable pushed |
| glued cells of calls (`Lazy::new` in `apply_at`) | 7% | 120 bytes; 3.44M made, 1.85M never copied nor read |
| kernel values, environments, context | 17% | |
| everything else | ~45% | hundreds of places, none above 1.5% |

- **Tables hashed by id: done.** Fifteen tables hashed with SipHash; the
  map from a value's identity to its level took 2% alone. With
  `IdMap`/`IdSet` and a hasher that reads eight bytes to a word:
  -4.6% instructions on `evented`, -4.8% on `ring`, -3.1% on `driver`.
  Clippy refuses the standard tables.
- **Runs behind a thin pointer: measured, not taken.** A `ThinRc` (one
  word, the length in the allocation) makes a value 40 bytes and an
  elimination 16: peak 187 MB to 178 MB and 9% fewer bytes, but +0.2%
  instructions and +0.5% cycles, since every read of a length loads it.
  Kept on `perf/thin-runs`.
- **Glued cells: not taken yet.** Of the 1.12M cells forced, 705k are
  read once; 416k are read again, 3.14M times in all, so the sharing a
  cell gives is needed. A cell made only when a value is first copied or
  read changes a value when it is copied, and the identity the caches key
  on with it. A slot in the run of arguments, filled at the first read,
  makes a cycle: the unfolding may hold the run itself (a constructor
  that keeps the arguments), so the run would keep itself alive. A table
  of unfoldings in `Cx`, keyed by the base and the run, has no cycle; it
  needs every reader of an `Unfold` to go through it (about 45 places)
  for an estimated 1% of instructions and 5.7% of allocations.
- **A store with rewind for the kernel's values: measured, not taken.**
  The kernel is a third of the CPU of a check, on a thread beside the
  elaborator, and 28% of the allocations; freeing and allocating are about
  14% of its time, so a store would save about 4% of the instructions and
  none of the time of a check, which the elaborator bounds. Truncated at
  the end of each definition it holds what the definition made: 1.5 GB
  over 1617 definitions, 57 MB in the largest (the median 0.07 MB), above
  a peak of about 187 MB. Truncating sooner leaves the normal forms the
  kernel keeps in older nodes pointing at what was cut. For the core it
  does not fit either: the garbage is made inside an operation, not in an
  attempt undone.
- **A summary of what a fact mentions, for deciding holes: measured, not
  taken.** Deciding holes is 18% of the elaborator; the content steps
  such a summary would skip are 2.7% of that, and the arithmetic reads
  only the facts the rings reach, with what it read kept.

## Work the elaborator does again

On `evented`, a quarter of the allocations of the elaborating thread
(10.8M of 41.9M; `ring` 24%, `driver` 15.5%) are made in attempts that a
rewind then undoes, counted once where attempts nest:

| Where | Undone | Rewinds | What is done again |
|---|--:|--:|---|
| `block.rs` `in_front` | 3.40M | 36 | a loop in front of its statement that changes nothing, elaborated again where it stands |
| `moves.rs` `undo` | 2.55M | 309 | a statement up to the request that asks a move, done again under the move |
| `loops.rs` `loop_term` | 1.95M | 36 | the first pass of a loop, done again with its hidden states |
| `top.rs` `attempts_short` | 1.21M | 11 | a definition done again with the fuel a recursion asked |
| `moves.rs` `holds_every_piece` | 0.70M | 165 | a probe |
| `block.rs` `match_walk` | 0.62M | 30 | a walk of a `match` that was not quiet |

- **A loop in front that changes nothing: done.** The second elaboration
  gave the same term in every case (91 in `evented`, `ring` and `driver`,
  compared term by term), and the core and the hole decisions of every
  file of `std/` dump the same. Kept as a quiet walk of a `match` is:
  -8.2% instructions and -7.6% allocations on `evented`, -7.0% and -6.7%
  on `ring`, -5.7% and -4.9% on `driver`.
- **The others are not repeats.** A move changes the scope the statement
  is elaborated in, the second pass of a loop has its states, and a fuel
  changes the definition. With the loops kept, 16.9% of the elaborating
  thread's allocations on `evented` are still undone (`ring` 16.1%,
  `driver` 8.6%): cuts of a record by field 5.9%, other moves and probes
  3.4%, fuels 3.2%, second passes of loops 2.6%, walks of a `match` 1.5%.
  90% of the places that ask a move ask it once, so remembering moves
  across attempts saves little.
- **Why a statement starts over.** What a move or a fuel binds goes in
  front of the statement, and the terms made so far are held by the
  functions still running, with indices that the new binders would
  shift. Hash-consing makes the same node stand at several depths, so
  they cannot be shifted after the fact either. Lean 4 starts over in the
  same case (an auto-bound implicit restarts the header); Agda and Idris 2
  bind generalized variables at the end, in signatures only; locally
  nameless terms make inserting free but walk the body at every binder
  closed, and Lean memoizes that lift to keep it bounded; nanobruijn (an
  experimental Lean kernel in Rust) puts a lazy shift on every pointer,
  2.5x faster on Mathlib and 22x slower on other tests; co-de Bruijn
  weakens in O(1) and fights hash-consing. None is clearly cheaper than
  the restarts it would remove, so the representation stays.
- **A cut asked before the statement: measured, not taken.** 95% of the
  cuts are asked at the depth where the statement starts, by a read of a
  field through an address (`box.op.file`), and 40% of their cost is in
  ten places of `evented`. But the cut comes out of the token search of
  the call the read makes, so asking it first means elaborating the
  field paths of a statement in a probe: 6236 statements run with tokens
  held, 124 of them cut, so a probe pays only below about 350 allocations
  a statement, less than one read costs.
- **The id hasher mixed as rustc-hash 2: done.** Add and multiply each
  word, rotate at the end: -0.2% instructions on `evented`, -0.16% on
  `ring`. The same mix in the kernel's hasher changed nothing.

## The kernel beside the elaborator

Run after the elaborator instead of beside it, a check of `ring` takes
74.9G instructions instead of 76.0G and peaks at 151 MB instead of 188 MB:
each piece sent to the kernel's thread carries a copy of the signature
and the tables, and the two threads hold their memory at once. That is
the price of the time the thread saves. How far behind the kernel runs
moves the peak too: with the loops above kept, the elaborator runs ahead
and the peak of `ring` beside the kernel is 6 MB higher, while run after
it is 2% lower.

## Where a check of `evented` goes now

Measured with the kernel after the elaborator (`LUS_NOPIPE`), instructions
of `std/evented.lus`, about 57.6G in all:

| Part | Instructions |
|---|--:|
| Elaborating the definitions | ~40G |
| of which deciding holes | ~10.5G |
| Passes over each piece (`erased::check_group` 3.9G, recursion 0.4G) | ~4.7G |
| Kernel (typing ~9.7G, marks 1.3G, atomic 1.1G, the rest ~1.9G) | ~14G |
| Modules and names | 0.4G |

Done since the relevance ring: a token test at an address stops at the
goal `Eq`; atoms of the arithmetic translation carry a print and are not
compared where the prints differ (120,925 comparisons to 54,523); the
kernel's `refine` shares the locals a branch does not change; the kernel
judges a type a lambda captures once per global and context; a decision
parks the tables of the names instead of taking each name back and giving
it again.

Measured and not taken:

- **Keeping the values of globals across solutions.** The shared value of
  a global is dropped whenever any meta is solved (`Stands::changes`).
  Keeping it gives -0.8%, but the value of a global may read another whose
  body still holds a meta, as a `type` being elaborated, so it is not
  exact without knowing what each value read.
- **A class cache in the kernel for types that mention no local.** No
  gain, and 0.7M more allocations: computing the reach of each type costs
  more than the repeats it saves. The kernel's classes are asked first.
- **Printing a goal for the key of an ask.** 0.03G, not worth a change.
- **A lean copy of a ring's scope.** -0.06%.

What the time is, by kind (self time of the elaboration, sampled):
evaluator code 27%, dropping values 12%, cloning values 7%, the allocator
6%, copies 3%. Cloning and dropping `Value`, a 40-byte enum with up to
three counted pointers, is about 16% of the elaboration.

Inside the decisions of holes (about a quarter of the elaboration): the
closure of equations and the steps of the contents 22%, building proof
terms 17%, reading the scope 15%, translating to linear problems 15%, the
search itself 8%. The scope prepared for a goal is never found again
(1,521 preparations on `evented`, no hit): each statement reads its scope
under a new stamp. Yet 81% of the facts a goal reads were in the scope of
the goal before it (31,566 against 7,409 new), and 700 scopes repeat the
one before whole, 503 of them at the same depth. Reading, translating and
closing the facts a scope shares with the one before, once, is the
largest piece of repeated work left in the decisions.

## A local's name apart from its place

Measured on `std/evented.lus` at `acb9048ed`, the elaboration thread throws
away 16% of its work in attempts it rewinds. Of the whole check that is:

| why the attempt is thrown away | evented | ring | driver |
|---|--:|--:|--:|
| a move written in front of the statement | 4.1% | 4.0% | 0.6% |
| a fuel the structural check asks: the whole definition again | 3.1% | 2.6% | 2.9% |
| the passes of `loop_term` | 1.2% | 0.9% | 0.4% |
| the walk of `match_walk` | 1.0% | 1.0% | 1.6% |
| the probe of `holds_every_piece` | 2.0% | 1.9% | 0 |

The first four have one cause. What they learn is a binding that stands
below locals already made: a move in front of a statement found inside a
branch or a lambda, a fuel between the states of a loop and its body. A
local is named by its de Bruijn level, which is also its place, so a
binding put below shifts the level of every local after it, and every
value, hole site and unknown that holds one. The elaborator goes back and
elaborates again instead.

Lean 4 names each local with a fresh `FVarId`, keeps the locals in an
ordered `LocalContext`, and turns a name into a de Bruijn index only when
a term is abstracted. Agda keeps indices and applies a weakening to every
part of its state. A weakening is code for each kind of state, and a kind
it misses is wrong with no error; a name needs none.

Tried and set aside. Naming the locals apart in the values alone
(`Cx::level_at`, `Cx::place_of`, with an audit that offset every name and
stopped where a name was read as a place) showed what it does not reach:
the elaborator writes core terms with de Bruijn indices as it goes, and
the continuations of a statement hold them. A move written in front of the
statement shifts those indices, and nothing reaches them to rename. Lean
avoids this because its terms name their free variables too, and an index
is made only where a binder is closed. Doing the same here means a free
variable in the terms of the store, the scopes of unknowns by name, and
the elaborator writing terms by name throughout: a rewrite of the core of
the elaborator, for about 9% of a check of `evented` (5.5% of `driver`).

Values alone would serve the fuel (3%): the body is one term, renamed
under the new binders. They do not serve the moves. The rules that place a
move in front of its statement are about the tokens one statement leaves
to the next (`rationale.md` 4.6), so moving the binding into the
expression is a change of the language, not of the compiler. The
elaboration done again is what the design asks; it stays until the
elaborator writes its terms by name.

Built on `perf/named-locals`, measured, and not taken: it costs more than
the rewinds it saves. The elaborator names its locals by `LocalId`, writes
`Term::Free`, and closes each binder with `abstract_locals`; unknowns and
hole sites keep their scope by id, and a binding put in front of a
statement joins the scope of those made since it opened. A move whose
writer runs the same in front of the statement is put there: 194 of 798
moves of a check of `std/`. A split by case, a mend that asks a move first,
a move under a read through a `Frozen`, and a request inside a `match` or a
loop of its statement still rewind. Fuels and walks still rewind: the
structural check reads the body with its holes decided, and a walk decides
the type each branch end is checked against.

| | `main` | `perf/named-locals` |
|---|--:|--:|
| `vec.lus`, instructions | 14.77G | 17.16G |
| `arc.lus`, elaborating thread | 4.53G | 5.60G |
| `std/`, types and holes | 29.4 s | 34.5 s |

On `arc.lus` the 1.07G more are the closing of binders (0.45G, a tenth of
the elaboration), the passes and `lus_decide::closed` asked through a scope
read again at levels (0.4G: they read locals by level, and the scope is
quoted and evaluated again for each question), and the closing of each
hole over its scope (0.3G). On `main` the elaboration a move does again is
0.79G of `arc.lus`, and putting the move in front saves only the part of
the statement before the request. 60 of the 114 core and holes dumps of
`std/` and `examples/` still differ from `main`'s.

What would make it pay: a closing that costs a few percent of the
elaboration, the passes and `closed` reading locals by id, and the fuel and
the walk without a second elaboration (the structural check before the
measures are searched, and the end of each branch kept as a node made apart
with its scope). Each is larger than the 9% the rewinds cost.
