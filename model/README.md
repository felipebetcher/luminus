# The model

The library of Luminus assumes facts about memory and about concurrency. Each
one is an `extern` in `std/`. This folder is the model that proves them: a
development in Rocq over Iris where each assumed fact is a lemma.

`theories/ground.v` is the only file so far. It proves one small lemma against
each thing the model stands on: a heap with fractional points-to, an invariant
opened and closed around an update, and a rule of the logic for weak memory
orders. If it builds, the toolchain is whole.

The logical root is `luminus`. A file `theories/a/b.v` is the module
`luminus.a.b`.

## Versions

| | |
|---|---|
| OCaml | `ocaml-variants.4.14.4+options` with `ocaml-option-flambda` |
| Rocq | `rocq-core.9.2.0`, with `rocq-stdlib.9.1.0` |
| Elpi | `elpi.3.7.3`, `rocq-elpi.3.5.1` |
| std++ | `rocq-stdpp.dev.2026-09-17.0.d510b616` |
| Iris | `rocq-iris.dev.2026-09-24.0.8e490959` |
| gpfsl | `coq-gpfsl.dev.2026-09-25.0.48b7183f` |

`luminus-model.opam` states the same versions and is what the switch is made
from.

gpfsl is the constraint. Each of its versions names one version of Iris, and
each Iris names one std++, so the three move together. Rocq 9.2.0 is the
release that gpfsl and Iris both build in their own tests. The opam files
allow Rocq 9.3, but gpfsl is not tested on it.

gpfsl holds the memory model ORC11 in `gpfsl.orc11` and the logic iRC11 in
`gpfsl.base_logic`, `gpfsl.logic` and `gpfsl.gps`. What Compass adds to the
logic is installed too: the view-at modality in `gpfsl.base_logic.vprop`,
objective invariants in `gpfsl.logic.invariants`, atomic points-to in
`gpfsl.logic.atomic_ops`, and logically atomic triples in
`gpfsl.logic.logatom`. The event graphs, the histories and the
specifications of Compass are in the folder `gpfsl-examples` of the same
repository. The opam package does not install that folder. It builds on this
switch: in a copy of the gpfsl sources at the commit `48b7183f`, run
`opam exec --switch=luminus-model -- ./make-package gpfsl-examples -j`.

## Making the switch

These commands need `opam` 2.1 or newer and nothing else. They do not edit
any shell file.

```
opam init --bare --no-setup
opam repo add coq-released https://coq.inria.fr/opam/released --dont-select
opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git --dont-select
opam switch create luminus-model --empty --repos default,coq-released,iris-dev
opam install --switch=luminus-model --deps-only ./model
```

The last line is run from the root of the repository. It compiles OCaml,
Rocq, std++, Iris and gpfsl, and takes a while.

On macOS, `zarith` needs `gmp` and `pkgconf` from Homebrew first:
`brew install gmp pkgconf`.

## Building

```
opam exec --switch=luminus-model -- make -C model -j
```

`make -C model clean` removes everything the build wrote.

## Changing a version

Change it in `luminus-model.opam` and in the table above, then run the
`opam install` line again. Move std++, Iris and gpfsl together: take a
version of gpfsl, read the Iris it names in its opam file, and the std++ that
Iris names.

## Invariants by level

The library, `std/invariant.lus`, opens an invariant to its content itself.
Iris opens one to its content under a later. The folder
`theories/invariants/` builds invariants that open with no later, over Iris,
and proves the rules of the library for them.

| File | What is in it |
|---|---|
| `world.v` | The construction, and the rules as lemmas. |
| `logic.v` | The program logic, and its soundness. |
| `props.v` | A syntax for the content of an invariant. |
| `paradox.v` | Why `create` asks for the depth. |
| `machine.v`, `mutex.v` | A small machine, and the `Mutex` proved safe on it. |
| `weak.v` | The same logic over the machine of gpfsl, in `iProp`. |

### The construction

Iris needs the later because its invariant holds any proposition, so the
type of propositions is stored inside itself. Two moves avoid that.

An invariant holds a code. A code is a value of a type that is fixed before
the logic is. Ghost state stores it as plain data, so two owners of a name
agree on the code itself, now. A `Universe` says what a code means,
`interp`, and when the depth of a code is below a level, `below`. Its one
law is that the meaning of a code depends on the masks it reaches and on no
other.

The meaning is found by recursion on levels. `mask b` owns the contents of
every invariant of a level below `b`, all closed. The content of an
invariant of level `l` may speak of `mask b` only for `b` below `l`. So
`mask (S b)` is `mask b` and one more level, and nothing is circular.

`Mask(thread, bound)` is `mask bound`. `open` is then a plain entailment:
the mask is cut at the level of the invariant, the content is taken out, and
what is left of the upper part is `Opened`. No update, no step, no later.
An invariant is not opened twice because the mask that is left does not
reach its level.

Between two steps of the machine the whole world is kept beside the state of
the machine, with every invariant closed. A step takes it, hands the mask of
any bound, and takes it back. The logic of the machine is not changed: `lwp`
is the weakest precondition of Iris with the world added to the state, over
any language. The construction lives in `iProp` of any signature, beside
Iris's own invariants, which the logics of weak memory use.

### The rules

| The library | The lemma |
|---|---|
| `Invariant(name, P, .Atomic, level)` | `invariant n c`, with `level n` |
| `Stake(name, part)`, `Permanent(name)` | `stake n (DfracOwn part)`, `stake n DfracDiscarded` |
| `Mask(thread, bound)`, `Opened(name, kind)` | `mask bound`, `opened n c bound` |
| `Lt(depth(P), level)` | `below c (level n)` |
| `create` | `create` |
| `open`, `close` | `open`, `close` |
| `cancel`, `make_permanent` | `cancel`, `make_permanent` |
| a `Stake` cut and joined by part | `stake_split`, `stake_whole_exclusive` |
| the `Mask` going down and up | `mask_split`, `mask_lower`, `mask_S` |
| the `Mask` of a thread | `world_mask` |
| one atomic instruction while open | `lwp_atomic` |
| tracked moves with no instruction | `lwp_tracked`, `lwp_tracked_post` |
| a proof of the machine is a proof here | `lwp_base` |

Soundness is `lwp_adequacy`: a program proved with `lwp` never has a stuck
thread, and its result satisfies what was proved. `client_safe` in `mutex.v`
is that theorem used: two threads add two to a cell in two writes under the
mutex, a third locks and checks that the cell is even, and no thread is ever
stuck.

Three rules differ from the signatures of the library. `create` and `cancel`
take a mask whose bound is above the level and give it back, because the
content goes into, or comes out of, the world. `Opened` carries the bound the
mask goes back to. A tracked move is tied to a step of the thread: before an
expression that still has a step to take, or after its last one.

### What it gives up

Against the invariants of Iris:

- The content is a code, not any proposition. In `props.v` no code binds a
  code: the type bound by `PExist` is smaller than the type of codes.
- A content reaches only masks below its level. So a function kept in an
  invariant never opens that invariant, nor one of its level or above.
- Two invariants of one level are never open together, and invariants are
  opened from the higher level to the lower.
- The logic is affine: a `Stake` that is dropped is not seen here. The
  checker of the language sees it.

What it does not give up: an invariant may hold the fact of an invariant of
any level, its own and above (`create_holds_invariant`). The fact holds a
code and not its meaning, so it reaches no mask. This is the rule of
`lang.md` 3.6. The stratified logic of PulseCore stores the meaning, one
universe down, and so cannot store the fact of an invariant in an invariant
of the same level.

### How it escapes the counterexamples

`iris.bi.lib.counterexamples` proves `False` from an invariant that opens
with no later. It assumes `inv_alloc` for every proposition `P`, under a mask
that `P` itself may speak of. Both of its paradoxes store, in an invariant, a
function that opens under the mask of that invariant: `□ (P -∗ fupd M1
False)` in the first, `□ fupd M1 False` in the second. Here such a content
has a depth that is not below the level, and `create` refuses it
(`bad_not_below`). The first paradox also binds every proposition inside a
proposition, and no code does that.

`paradox.v` is the second paradox in the shape of the rules of the library:
with `create`, `open` and `close` as stated, and no premise on depth, `False`
follows. So the premise is needed, and not only enough.

### What was tried

A tower of signatures, where the signature of level `n+1` holds the
propositions of level `n` by agreement. The signatures and the agreement
with no later are accepted by Rocq. The world of level `n+1` then needs a
proposition of level `n` read at level `n+1`, and that needs every ghost
state of the signature to be independent of the logic. Iris's own invariants
are not, and the logics of weak memory are built on them. It would also
refuse an invariant that holds the fact of an invariant of its own level.

Later credits, with the level as the bound on credits. An `open` would cost
a credit, and credits come from steps. The library opens and closes any
number of times with no instruction between, so no bound holds.

Storing a code in place of a proposition is the way of Nola (Matsushita and
Tsukada, PLDI 2025), a library over Iris for propositions kept with no
later. Nola is not in the switch, so nothing here is taken from it. The
levels are what this construction adds: they let a content keep a function
that takes a mask.
