# ML1: the lends pass

Your WP is ML1 of `c3.md`, read with `c5.md` section 3.2 (its ML1 item
replaces `c3.md`'s liveness list): the pass over the core that applies
the rule of lends of `lang.md` 4.6 ("Alive", "The rule", "Loops and
threads"), `places.md` P7. Read `lang.md` 2.7 (a lend bound in a block
dies at its last mention), 2.10 and 4.6 whole, `c5.md` 3.1 and 3.2, the
rows ME1a1 to ME1a1d, MK2, MK2b and MK2c of `plan.md` section 7,
`reviews/mk2.md`, and
`lus_core/src/check/{mod,usage}.rs` before you write the pass.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to build

`lus_core/src/check/lends.rs`, a pass after usage, hooked in
`check/mod.rs`:

- **Alive**: a value is alive on a path from where it is made to its last
  runtime mention on that path, in any order with the others; a mention
  in a type or a proof does not count; the free runtime variables of each
  statement are memoized per `TermId`.
- **Cites**: a type cites the cell every `Ref e` or `Mut e` in it names
  (the place of its `Ref`/`Mut` term, `Place::Term` by each of its
  branches, never `Place::Static`) and every cell the types of the
  variables it mentions cite, transitively. `Ptr`'s allocation identity
  names an allocation, not a lend: it cites nothing.
- **The rule**: at each statement, for each cell a live value cites,
  that cell and every overlapping cell are not written (`Write`), moved
  (a `1` read), consumed, or freed by anyone else, and not read either
  when the value is a writer: LUS4012 "`buf` is lent to `r`, still used
  at line N". Overlap by prefix; `x[i]` and `x[j]` apart only when a
  `Decided` term the elaborator recorded, or a proof of `Not(Eq(nat(i),
  nat(j)))` in scope, decides them apart. At `free` and at `}` a cell
  that a live value cites is LUS4012 "is still alive".
- **Loops**: a loop is one statement; a lend made outside and used
  inside dies after the loop; one made inside dies inside unless a state
  stores it.
- **Calls**: two lends of one cell in one call beside a `mut` is LUS4009;
  a `mut` is unique: stored or returned at most once whole
  (`AtMostOne` in `usage.rs`, a second is LUS4001 "unique").
- **Scope**: a lend of a local that outlives it, returned, stored in
  what leaves, carried out of the body by a `self`, or passed to a tail
  call, is LUS4013.

- **The kernel's decisions hold here too** (rows MK2, MK2b, MK2c,
  `reviews/mk2.md`; read the decisions, not the kernel's code): a
  parameter held by value is a local of the frame; a move or a
  consumption of a value frees every cell behind every `Ptr` among its
  runtime fields at any depth, pointees of pointees included; a field a
  branch binds from a path names that path's field; a stuck `Place::Term`
  cites every branch's place; a body applied where it stands is walked;
  a write whose cell is not a local of the block checks its value as a
  value that leaves; a write, a `mut` or a move-out through a reader is
  LUS4010; a type cites through the runtime fields of its constructors
  and tuple types.

Gone from `c3.md`'s list: "alive in every branch of a statement", "a
returned lend only from a function with one lend parameter of its
kind", the hidden `Place` parameters of a type.

## Tests

`lus_core/tests/lends.rs`: one accept and one refuse per bullet;
`compiler/tests/check/fail/lends_*` and `holes/ok/lends_*`: the examples
of `lang.md` 4.6 (a write after the last use of a reader accepted,
before it refused; two readers then `fill` refused; `Writer` over
`p.deref`; a branch that does not mention a lend again), a lend in a
loop state, a `mut` returned, a `mut` stored twice, `buf[i]` beside
`buf[j]` with and without a proof. Acceptance: `compiler/check.sh`
passes, and `lus check` on `std` and `examples` reports no LUS4009,
LUS4012 or LUS4013 (paste it).

## Owns

`lus_core/src/check/lends.rs` (new), `lus_core/src/check/{mod,usage}.rs`
for the hook and `AtMostOne`, `lus_core/tests/lends.rs`,
`compiler/tests/check/fail/lends_*`, `compiler/tests/holes/ok/lends_*`.
Nothing else.

## Budget

About 250k tokens, a hard limit: past two thirds of it, finish the item
you are on and stop where `check.sh` passes, in the order alive and
cites, the rule, calls, scope, loops, the kernel's decisions. Fixtures
that need `Ptr` wait for `std.memory` (refused by LUS9001 "a lend"
today): write them as `lus_core/tests/lends.rs` core terms instead.
