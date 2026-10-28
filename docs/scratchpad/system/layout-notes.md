# The layout of a sum over a variable

## The rule as written

`lang.md` 2.10. A `type` of several constructors is laid out where three
answers are the same whatever the variables its parameters name:

1. the tag, pair by pair: the unification of their result types, with
   only the fields as unknowns, clashes, ends with nothing open, or stops
   at an equation that names no variable but the fields;
2. the layout of every field, as for a record;
3. whether each constructor is built: each field's type, held at `0` or
   not, has a former at its head or names no variable but the fields.

In (1) and (3) every part of a value counts, indices included, and a
closure names what it was made under. The rationale entry is edited in
place under the same heading. 3.1 says `Filled` is read field by field
only at a type whose layout computes.

## The case that shaped condition 3

```
W = type (T: Type) { A(x: 0 T), B(n: u64) };
```

Both result types are `Self(T)`, and both fields are known. At a `T` of
no constructor it is `B` alone, 8 bytes. Elsewhere it has a tag, 16
bytes. With only (1) and (2) a generic function proves
`Eq(size(W(T)), 16)`, which is false at that `T`. It is now
`check/fail/filled_at_a_sum_whose_built_constructors_wait_on_a_variable`
and a kernel test.

The example first asked for, `type (T: Type) { A(x: Ref(T)): Self(T), B:
Self(u64) }`, is no Luminus: `T` is then an index and is not in scope in
the fields. And a type against a type is left open at every instance, so
it always has a tag. The shape whose tag a parameter decides is
`type (n: Nat, k: Nat) { A(x: u64): Self(n, n), B(y: u64): Self(n, 0) }`:
16 bytes at `n = 0`, 8 at `n = 1`.

## Choices both checkers make the same way

- Every pair is asked, and every field. One stuck pair, or one stuck
  field, leaves the type stuck, even where another pair already says
  there is a tag.
- A frame mark type is not in the list of formers, so a field of it
  passes only where it names no variable but the fields.
- The class of the type is read before the three questions. A type of
  class `0` or `tracked` is erased whatever they answer.
- The rule holds out of conversion too: `laid`, `no_byte` and
  `size_align` under locals give no layout where a local changes an
  answer.

## What it reaches

- `Option(Ref(T))`: one word for every `T`.
- `Result(Ref(T), E)` of an `E` that is laid out.
- `Option` of a record laid out for every parameter, as `Vec`.
- `Step(Later)`, `Request`, `Raced`, `Reply` and `Wake` of `driver.lus`:
  not reached. `rest: Later(kept)` is a field in the program whose layout
  a variable gives. That is the record rule's own limit.

## Follow-ups

- `cargo test -p lus_elab --lib` fails two tests that read the library
  from disk, on LUS1002 in `std/system.lus`. That is module resolution,
  before any layout. It is not from this change; it was not traced.
- The kernel's `record_layout` puts fields at `cx.depth()..`. Under the
  empty context of `closed_laid` that level can be the level of a
  variable a parameter names, when a field's class or layout is read.
  Nothing found breaks on it. Condition 3 uses fresh placeholders and
  does not share the problem.
- The kernel reads a closure by its reach, an upper bound on what it
  names. The core reads the closure's environment. Both count a variable
  held but not read as named, so they agree, but both refuse a little
  more than the rule asks.
