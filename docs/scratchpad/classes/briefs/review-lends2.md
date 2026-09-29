# Review of the rule of lends in both checkers

The WPs are ML1b (commit `7f65c37`, the core), MK2d (`a2b0177`) and
MK2e (`4583b7b`, the kernel). Read the rows ML1, ML1b, MK2c, MK2d, MK2e
of `plan.md` section 7, `reviews/ml1.md`, `reviews/mk2.md`, `c5.md`
3.2, `lang.md` 2.10 and 4.6.

The two checkers are written apart and must agree: a program one
accepts and the other refuses is a defect in one of them, and one both
accept that `lang.md` refuses is the worst defect there is. No `.lus`
program reaches either yet, so write each case twice, as a core term
(`lus_core/tests/lends.rs`' kit) and as a kernel term
(`lus_kernel/tests/refuse/lends.rs`' kit), run both, and compare.

Look hardest at:

- lending on: a chain of lend variables, a lend lent on from a
  parameter, a lend lent on and returned, a use of the root while the
  lend lives, a lend lent on across a call;
- a lend passed bare, and a lend inside a record passed whole;
- citing through runtime fields of constructors and tuples, and a type
  former's arguments citing nothing: can a lend hide in an argument that
  a field does not mention and still be read at runtime?
- P10: a record lending into an inline field, behind a `Ptr`, moved;
- LUS4010 through a reader anywhere, and a `Mut` parameter's cell freed
  or stored;
- a `match` on a path moving nothing, and a move of a whole value.
