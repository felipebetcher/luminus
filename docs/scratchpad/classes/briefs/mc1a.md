# MC1a: the core's memory terms

Your WP is `c3.md` MC1a. Read `docs/scratchpad/classes/c3.md` section 1
(1.1 to 1.5: the representation you build as data) and section MC1a, and
skim MC1b, ME1a and MK1a (who reads what you build). Read `plan.md`
sections 3.2 and 3.3 entire, and `lang.md` 2.10 (cells and paths), 1.3
(rule 5), 4.6 (lends) and the `Cell` part of `std/prelude.lus` (around
line 680) and `std/memory.lus`.

## Start

1. `git merge --ff-only main` in your worktree. Confirm `git log -1` is
   the commit that added this brief or later.
2. Several agents share this machine (4 cores, 15 GB, little disk). Run
   every cargo command, `check.sh` included, with this environment, in the
   same shell command: `export CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
   CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`.
3. Known state: `compiler/check.sh` passes. `lus_core/src/term.rs` has
   today's terms and a `Term` of 16 bytes (a test asserts it); the old
   memory terms (`Term::Join`, `JoinData`, `CellPerm`, `ArrayPerm`) stay
   until MC1b deletes them.

## What to build

Sections 1.1 to 1.3 of `c3.md` as data, nothing that the elaborator
builds yet:

- `Place` (`Cell(idx)`, `Abstract(idx)`, `Val(Place)`, `Proj(Place,
  field)`, `Index(Place, term)`): a small structure stored in the
  `TermStore` beside terms, not a term. De Bruijn indices in it shift
  and substitute like a term's.
- The terms of 1.2: `Array(T, n)`, `Ref(T, place)`, `Mut(T, place)`,
  `Lend(kind, place)`, `Read(place)`, `Write(place, value)`, `Val(p)`,
  `List(elems)`, `Repeat(value, n)`. `Term` stays 16 bytes.
- `LetData.twin_of: Option<Place>` and `Binder.twin_of: Option<Place>`
  (by id into the store if that keeps the sizes).
- `Ptr`'s fourth parameter `alloc: Place` through `Builtins.ptr`: the
  core's `Ptr` takes four arguments; nothing makes the fourth yet.
- `Builtins` for `place`, `array_len`, `static`, `heap`, `stack`, `cell`,
  `uninit`, `init` (of `Cell` now, not of the old `CellState`), `cells`,
  `cell_at`, `update`, `take`, `drop`, `append`, `replicate`, `set_nth`,
  `length`, found in the prelude and `memory.lus` as the other builtins
  are. Keep the old fields that other code still reads until MC1b.
- Evaluation: `Val(p)` by the twin map (the innermost twin of the place
  in the environment), stuck without; `Read`, `Write`, `Lend` stuck in
  erased evaluation, and `Read` of a full twin in an erased position
  reduces to the value inside `.Init`; `List` and `Repeat` as the
  prelude's `List` constructors and `replicate`.
- Conversion: places structurally; `Ptr`'s fourth parameter like any
  index.
- Quoting, zonking and printing: the printer hides twins (it prints the
  place, `p.val`), `.Init` and `cells` when they are coercions, the
  fourth parameter of `Ptr`, and the hidden `Place` parameters.
- `class_of` extended by `plan.md` 3.2: `Array` is the class of `T`,
  `Many` for `[T; 0]`; `Ref` is `Many`; `Mut` is `One`; `Ptr(T, static)`
  is `Many`; `Str` is `Many`. `PiClass::Runs` on a function type with a
  `mut` parameter.
- The `Builder` of `testing.rs` gains a constructor for every new term
  and for places.
- Every other crate keeps compiling with the least edit: an arm that
  refuses the new terms as not built yet (the passes of
  `lus_core/src/check/*`, which MC1b replaces, the kernel, which MK1a
  replaces, the backend, which MB1 replaces) with the ordinary internal
  error of that crate, never a panic. Keep each such edit to the arm
  alone.

## Tests

- `lus_core/tests/{eval,conv,print}.rs`: `Val` under a twin and stuck
  without; `Read` of a full twin in an erased position; `List` and
  `Repeat` evaluate to the prelude's lists; conversion of places and of
  `Ptr` with two identities (equal and different); printing hides what
  1.1 says; `class_of` of each new type former; the size of `Term`.
- Acceptance: `compiler/check.sh` passes, and
  `cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
  from `compiler/` reports the same counts as before your work (paste
  both).

## Owns

`lus_core/src/{term,store,eval,conv,quote,zonk,print,class,testing,signature,value}.rs`,
`lus_core/tests/{eval,conv,print}.rs`; the least edits (a refusing arm, a
new field in a literal) in `lus_core/src/check/*`, `lus_elab`,
`lus_kernel`, `lus_backend` and their tests. Other agents work at the
same time on `lus_core/src/check/{recursion,usage,mod}.rs`,
`lus_elab/src/{fix,loops,measure,measure_search,passes,top}.rs`,
`lus_kernel/src/ending.rs` and `lus_backend/src/lower/*`: in those files
make only the arm or the field, nothing else, so that the diffs merge.

## Budget

About 350k tokens. If you will not finish, stop where `check.sh` passes
(rule 15): the terms, places and fields first, then evaluation and
conversion, then quoting and printing, then `class_of`, then `Builtins`.
