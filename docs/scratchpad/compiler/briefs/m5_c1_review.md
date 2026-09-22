# Review of WP M5.C1: leaves and layout of a closed type

You are the reviewer of one work package of the Luminus compiler. You did not
write it and you have no contact with whoever did. You work in a git
worktree. FIRST: run `git reset --hard worktree-agent-acb431d228ebca220` in your worktree; that branch
is a state of the branch `compiler` plus the one commit under review,
`49114b4`. The diff to read is `git show 49114b4`. Then `cd compiler && cargo
build`.

You write no file in the repository. Probes go in your scratchpad or `/tmp`.
You edit nothing; you report.

## Rules of the code you check against

- `CLAUDE.md` and `docs/scratchpad/compiler/README.md` section 2 (the ten
  rules): rule 5, rule 6, rule 7.
- `docs/lang.md` 5 in full (the layout of inductives; the three shapes with
  no layout as they read now: a type stuck on an erased value, a runtime
  field whose type mentions a `Type` the same constructor binds, a type that
  holds itself by value; an `extern` type the backend does not know; `Ptr(T)`
  one word), 3.3, 2.10 (which fields have a cell), 1.2 and 1.3;
  `docs/rationale.md` 5.
- `docs/scratchpad/compiler/m5.md` part A (A2, A3) and part C (C3, C5, C7).
- Code before the change (at `2654118`, the parent): `lower.rs`,
  `lower/types.rs`, `rir/build.rs`, `lus_core/src/check/nosize.rs`,
  `check/memory.rs`.

## What the implementer reports, as claims for you to verify

1. `Leaves` owns the `TypeKeys` and the `Builder`; `leaves_of`, `lay_of`,
   `field_index` take `names`; `info` is not taken (nothing in `CheckInfo`
   decides a layout: the marks come from the telescopes).
2. `u64` is `[I64]`; `Str` and `Ptr(T)` are `[Ptr]`; a function type is
   `[Code]`; a record or tuple is the leaves of its fields that exist; a
   type of two or more constructors is one variant leaf; a type with no
   size is `[]`; `NoLayout::NoSize` for `lay_of` of such a type.
3. Names: any run of characters that are not ASCII letters, digits or `_`
   becomes one `_`, trimmed; `t_` in front of an empty name or one that
   starts with a digit; `_` after `i64`, `ptr`, `code`, `int`; `_N` (the
   key's index) until free. Variants are named after the whole printed
   type, so `Dec` of one proposition and `Dec` of another are two keys and
   two identical variants.
4. `HoldsItself` is detected by `TypeKey` (a key met again on the stack),
   not by the former, so `Option(Option(u64))` is fine; a type that grows
   at each step (`Nest(T)` holding `Nest(Pair(T))`) is caught by a limit
   of 64 appearances of one former on the stack (`MAX_SAME_FORMER`), and
   there is a total nesting limit of 256 (`MAX_NESTING`).
5. Any field of type `Type` refuses the layout, read from the old text of
   `lang.md` 5; the text now says "a runtime field whose type mentions a
   `Type` the same constructor binds", so `tagged(T: Type, * n: u64)` must
   be `[I64]` (this is a known finding for the round, verify the rest).
6. A stuck type is refused before its size is asked, as a workaround for a
   defect of `nosize.rs` (a `match` waiting on an axiom value was judged
   to have no size); that defect is fixed on `compiler` since (commit
   "a type stuck on an axiom value has a size"), so the workaround can go.
7. Open types (a field whose type mentions an earlier field; `Dec(Lt(nat(a),
   nat(b)))` with `a`, `b` runtime variables) have no `TypeKey`: nothing is
   cached and their variant or struct is kept by the name of the former
   plus its contents.
8. `TypeKeys::key` quotes in unfolded mode and does not end on a stuck call
   of a recursive definition (`half(nat(x))` in the result of `half_u64`
   gives `TooDeep`); such a type is treated as open, with weak names
   (`Option`, `Option_12`).
9. An `extern` type the backend does not know gives `Internal`; the text
   now says it has no layout (LUS6002).
10. `lus_elab` is a dev-dependency of `lus_backend`; 17 tests in
    `tests/leaves.rs`; an acceptance walk over every type former and every
    extern of `std/` finds no internal error and only `Nat` and `List`
    refused.

## What to look for, in this order

1. **Soundness of "exists".** A field exists when its mark is `One` or
   `Many`, its type is not `Type`, and its type has a size at this
   instance. Construct: a field of type `Eq(..)` (no leaf), a field of a
   type with no size only by a hypothesis (does the walk take hypotheses?
   It must not: C3 says "with no hypothesis"), a `0` field of type `u64`
   (no leaf), a `*` field of type `Ptr(T)` for any `T`. Check that
   `field_index` agrees with the order `leaves_of` gives, so that
   `FieldAddr` will address the right leaf: write a record with erased
   fields between runtime ones and compare.
2. **`HoldsItself` and the limits.** Is a key met again on the stack the
   right test, and only through fields by value (a `Ptr` to itself breaks
   the chain: `Node` of `chain.lus`)? Construct `Pair(T)` with a field of
   `Pair(T)`; `Box(u64)` holding `Box(Box(u64))` (finite, fine); `Nest(T)`
   holding `Nest(Pair(T))` (infinite: what error, and is 64 the right
   place to stop, or should it be `HoldsItself` by the former as
   `lang.md` 5 says: "a type that holds a value of itself, or of a type of
   its cycle"? Say what the text decides).
3. **Variants per key.** `Dec` of two propositions are two variants with
   the same leaves (claim 3). What does A2 want: a `VariantDef` is a
   runtime shape; two types with the same former and the same constructor
   leaves can share it. Say what the round should key a `VariantDef` by
   (the former and the leaves of each constructor is the candidate) and
   what name it then gets.
4. **Open types (claim 7).** Is a variant or struct kept "by the name of
   the former plus its contents" deterministic and collision-free (two
   different open types with the same former and different leaves)? Is it
   right that they are not cached (cost), and what does the body package
   need: an entry with a depth?
5. **`TypeKeys::key` (claim 8).** Reproduce `TooDeep` on `half_u64`'s result
   type. Decide with the text: `lang.md` says nothing about quoting; the
   key must be a normal form that ends; folded quoting with unfolding
   only where it terminates, or a bound, is a fix for the round. Say which
   you would take and why.
6. **Rule 5 over the diff** (`unwrap`, `expect`, indexing, `panic!`); rule 6
   (every table a `BTreeMap`, every walk in a fixed order); rule 7 (no
   plan vocabulary; doc comments); the commit message.
7. **Tests**: read the 17 tests and the acceptance walk; which of your
   findings would they have caught.

## Report

Each finding with the file and line, why it is wrong by `lang.md` or
`m5.md`, a program or a type that shows it when one exists, and what
fixes it; ranked by severity, soundness first. Then what you verified as
correct, briefly. Then a verdict: merge as is, or not, and the least that
has to change before a merge. Say what you could not check and why.
