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
