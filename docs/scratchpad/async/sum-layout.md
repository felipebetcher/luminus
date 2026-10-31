# Sum layout: niches and narrow tags

The decisions, from `sum-layout-research.md`. The rule goes to `lang.md` 5
and `rationale.md` 5; this file lists what is decided and what is left.

## Decided

- **The niche of a scalar** is the values its type rules out, one range
  that wraps: an integer and a byte have none; a `Ref` and a `Thread` rule
  out 0; a tag of `n` constructors rules out `n ..= 2^(8w) - 1`. A record's
  niche is the largest niche among its fields, the first on a tie; an
  `Unaligned` keeps the niche of what it holds; an array, a type that needs
  no tag, and a code address have none.
- **Taking values from a niche** takes the ones just below the lowest valid
  value, counting down and wrapping: a `Ref` gives 0 first, a tag gives
  `2^(8w) - 1` first. The valid range of the scalar grows by what it gave.
  One rule for every scalar, with no direction to choose.
- **The niche shape.** A type that needs a tag, where every constructor but
  one has no byte, may put the others in the niche of that one, the
  untagged constructor. The `j`-th of the others, in declaration order, is
  the value `low + j`, where `low` is the lowest value taken; the untagged
  one is every other value of the scalar. All records are at offset 0. This
  is Swift's single-payload rule and Rust's niche before 1.65.
- **The tag shape.** The tag is the smallest of 1, 2, 4 and 8 bytes that
  holds the number of the last constructor, at offset 0. Every record starts
  at the first offset after it that the largest alignment of the records
  divides; the bytes between are padding. Not widened as Rust does: the
  backend reads and writes a tag through the variant of the same
  constructors with no field, whose tag is the smallest. A type whose
  constructors have no byte is the tag alone.
- **The choice.** Both shapes are built where the niche shape applies; the
  smaller wins, and the tag shape on a tie.
- **`.OneWord` goes.** `Option(Ref(T))` is the niche shape: `.Some`
  untagged, `.None` is 0. Same bytes as today.
- **A `match` on a niche shape** loads the niche scalar and compares it with
  the values taken: a `switch` with the untagged constructor as default. A
  field's address is the cell plus a constant, the same in every branch.
- **C** reads the layout as `lang.md` 5 states it, as today ("what crosses is
  laid out as above"). No C-facing form.

## Second stage: proof niches

A field of an integer type with an erased field next to it whose type is
`Lt(nat(f), c)`, `Le(nat(f), c)` or `Lt(c, nat(f))`, with `c` a closed
numeral in the declaration, has the values the proof rules out as its niche.
Conditions from the research (4.2, 4.3): closed in the declaration, never
from an erased parameter; never inside an array; no LLVM range on the
field's own loads; such a type is never `whole`, so it has no `Valid`.

## Rejected for now

- A niche in several constructors (Rust 1.65): per-constructor offsets in
  `Layout` for a gain the async types do not need; measure first.
- The values of a `Ref` above `2^64 - size(T)`: ties the layout of `Ref(T)`
  to `size(T)`, which is not closed where it waits on an erased value.
- Swift's spare bits: a store of a field would clear the tag bits.

## Left

- The layout primitive (`Layout` of the prelude), its readers in `bytes.lus`
  and their proofs, the core (`layout.rs`, `valid.rs`), the kernel
  (`size.rs`), the backend (`layout.rs`, LLVM moves, `match`), the Rocq model.
- Fail tests: a write through a field of the untagged constructor, `Valid`
  of bytes holding a taken value.
- Measures: the yield mail, a task cell, bytes per operation.
