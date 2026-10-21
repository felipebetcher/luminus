# The pass over findings.md

Every claim of `findings.md` and of "Reported, not confirmed" in the
README, tried on `12e2a18` with a release build or by reading the code.
L<n> is the first line of an entry of `findings.md`, R<n> a line of the
README; a letter is one claim of an entry that holds several. 334 claims
are closed. An item goes from this file when it is closed or settled.

## Not a defect by lang.md

L235d L318g L388h L478d L483a L483d L535a L552c L552f L637a L654a L657a
L716b L723b-e L760a L785a L807a L807b L824 R1845a R1853b L17c L59j L162
L875c L940 L1081 L1089 L1123b L1123g

## Not settled by what could be run or read

L195e L224f L235a L235c L248b L265c L284c L284d L420 L497c-e L504d L514d
L521f L529a-c L564a L564b L570 L575 L627c L627j L716d L716e L732b L785b
L785g L812a L832b L837b R1851b R1857a L1143c

## Still reproduces, by owner

`lus_elab` (tried before 8f30f4dd, which closed some):
L208b `.ref` of a constant that is not top level, LUS2038; L208c a
top-level array constant copied to a local; L208d an erased local array as
a plain binding, LUS4001; L224a a static cell with an array literal; L224b
a key given an array literal; L248a, L254a, L739b the time of a statement
grows with the scope; L309a, L354a 24 atoms drop hypotheses and a true goal
is refused; L318d, L363.8a LUS2028 names the wrong term; L318e, L363.8b
LUS3001 of a division prints `Empty`; L456i 64 moves in a statement;
L456j2 the address of an element; L456k `Not(Eq)` of two addresses; L471c
a constructor through a some-type that fixes no parameter says `?1`; L478b,
L17b LUS4026 has no constant and no row; L547d, L644a `.ref` of a key;
L552g a local rebound in a loop carried as hidden state; L552h a loop in
tail position of a branch; L566 a field a pattern binds held by its
declared class; L578b `as` keeps a left-out tracked field; L582a two forms
of name for a call bound in front; L637b `cells[0]` without importing
`Ref`; L640 no test for the stale unknown behind `clone`'s LUS9003; L644e
the whole list in the type of each read of an array constant; L651b an
array given to a key; L657c no test of two nested sequential invariants;
L663a a write over bytes not held whole; R1842 nested branches each
filling a cell; R1847 an array with updates of stuck contents; R1851a
goals print without module paths; R1853a a tuple index against a tuple
index; L51 a literal under open keys; L148b a count spelled another way;
L1032 a top-level array constant in an erased position; L1059 the number
of byte k of an address; L1077a a `Device` cut by range; L1077c LUS4022 of
a `Device`; L1083 rule 3 of the search; L1123d a read whose two sides give
two values; L1143a a mend of a cut of a range based at an `at_offset`.

`lus_core`, tried again on `603ce1b`:
- L471a, nested: a key given `[[1, 2], [3, 4]]` at
  `Array(Array(u32, n), 2)` under `Eq(n, 2)` is still LUS7001. The value
  form the elaborator writes holds the casts of the items, over lists of
  contents made for an erased place, and is no value form (2.15). It is
  the elaborator's: the value form should be the bare literal, as it is
  for one level (6421505).
- L471b, moved to the next round: a definition whose only action is a call
  through a parameter or a field of a key, whose type takes or gives a
  value used once, is no action. Rule 6 of 1.3 needs a clause for it: the
  callee's type, not "a call that is no term", since `twice(succ, 1)`
  calls through a parameter and must stay a term. The kernel can read it
  as typing meets each call; the core fills the table by an untyped walk
  of the body right after each definition is elaborated, and would need
  the types of every binder there, the fields of a branch among them, or
  the two disagree. That is the core's walk, the elaborator's order and
  the kernel together.
- R1857b, the kernel's half: `const count_down(n = 100000)` spends about
  half its time in the kernel's strict evaluator, on integer operations
  through the general evaluator; the core's half went from about 5.8 s to
  2.5 s (9c73ec8).
- New: `x = const { memory.index(at = table.ref, i = 1) };` at the top
  level is LUS9003, "an id that this store does not hold".

Closed on `603ce1b` or after: L431 (40276d8), L471a at one level
(6421505), L448c (d88db21), L483b (3.6 computes `depth`), L497a (by 1.2),
L511a (e9c33ec), L521d (`At::scaled`), L535b (e778c10), L587 (46af37e),
L621 (16143d4), L627a (2.15), L627b/d/e/f/i/m and the rest of L837a (the
memory of both evaluators, with tests; the address of a constant as a
`const` result, eaf7dab), L654b (`Laid::size` is a `BigUint`), L812e
(835273e, 757dbce), R1857c
(`the_kernel_counts_the_steps_the_checker_counted`).

`lus_decide`: L284b a field of a call of a definition is one leaf; R1860a
names from before `Content`.

`lus_kernel`: L657d, L785h `objective_by_name`; L760d, L785d, L807c,
L832c, L837e tests built by hand; L795b LUS4028; L827 two calls that
differ by unfolding, at nesting 12; L832a `branch_scope` repeats
`ctor_branch`; L837d the placeholder counter; R1844 arguments that grow at
each nesting.

`lus_backend`: L434a, L434b. `lus_cli`: L624 the `.Error` branch of
`halves.lus` never runs. `std/`: L171a `ghost.lus` writes only `Variable`;
L1097b no law ties `to_bytes(pack(x))` to `to_bytes(x)`. Docs: L456h, L19g.
Model: L521g L859 L861b L868b L875b L891b L898a L898c L898f L911c L976a
L978a L982 L1143b L1159b.

New: `(out = v)` with `v: 1 u64` is LUS4001; a bare action given to a
binder that holds code is LUS7001; an erased callee's binder with a
default that a later binder mentions cannot be left out.
