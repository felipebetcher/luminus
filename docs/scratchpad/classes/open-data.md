# Open items of data

Items of group A and of the constants and arrays of the elaborator, each
closed with its commit or moved to the next round with why. L<n> is the
line of an entry of `findings.md` at `12e2a18`, and a letter one claim of
it.

## Open

- L471b: a definition whose only action is a call through a parameter or a
  field of a key, whose type takes or gives a value used once, is no
  action (rule 6 of 1.3). Rule 6 needs a clause on the callee's type, not
  "a call that is no term": `twice(succ, 1)` calls through a parameter and
  stays a term. The core fills the table by an untyped walk of the body
  right after each definition is elaborated; the kernel reads mentions
  untyped too. The elaborator knows each callee's type at each call, so
  one way is for it to mark the action. Needs elab, backend, walk and
  kernel to agree.
- L644e: a top-level constant kept folded in a type (2.10). The core's
  side is on the branch `folded`; it lands with the kernel's
  (`Form::ConstantFrozen`, the kernel's unfolding of a constant).
- L651b: the `Frozen` fact of a constant names only the outer array. A
  nested array, or a record holding one, gives LUS7001 or LUS4005; a read
  `r = m[1]; r[1]` of a nested top-level constant gives LUS9003. Sites:
  the kernel's `Form::ConstantFrozen`, the core's `At::constant` and
  `At::closed_value`. A read at a runtime index of a nested array is
  LUS4005 even for a plain local, `c: Array(Array(u64, 2), 2)`. It follows
  L644e, whose naming reaches any depth.
- L547d, L644a: `.ref` of a key works at one level; `pair.rest[1].ref`
  gives LUS9002 after 64 moves, in `lus_elab/src/memory.rs` (`bind`,
  `in_constant`, `frozen_fact`, `bind_address`). That is the backend's
  code; to settle with it.
- L564b, from model on `09e7d2c`: `quote_bound` reads a bound call back as
  `{ name = call; name }` under a fresh `LetId`, so evaluating the term again
  gives another `Head::Bound`, which `conv` does not equate with the first.
  It loses an equality and makes none, and no program reaches it yet: the
  elaborator keeps such a local as a variable. A fix needs a term that names
  the binding it came from under the values it was made in, since a fresh
  id cannot; that is a core term, so the kernel and the printer read it
  too. `lus_elab/src/unify/rename.rs` has the same pattern (elab's).

## Closed

- L837a (eaf7dab), L471a at one level (6421505), R1857b in the core
  (9c73ec8).
- L471a nested: the value form drops the casts of the items, and a `const`
  where an array is expected is checked against the array (see the commit
  `fix(kernel): check a const literal against the array it is given to`).
- Closed on `049876a` before any change here, each tried again: L208b
  (`.ref` of a constant that is not top level), L208c (a top-level array
  constant copied to a local), L208d (an erased local array as a plain
  binding), L224a (a static cell with an array literal), L224b (a key given
  an array literal), L1032 (a top-level array constant in an erased
  position).
- L51 is no defect: 2.11 now makes a literal at a key's sign or width one
  literal per copy, checked against every type the keys can give, and
  `rationale.md` 2.11 rejects the goal of 3.1 the entry asked for. `0`,
  `1` and `255` at `Integer(.Unsigned, width)` pass; `256` is LUS2015.
