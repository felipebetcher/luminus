# Review of the content discipline phase, in both checkers

One review for the whole phase. The WPs are, in the core, MC3
(`d22fc5f`) and MC4 (`0443fd4`); in the kernel, MK1b/MK1b2 (`150cff3`),
MK3 (`b3de3d1`) and MK4 (`8535584`); the elaborator's twins they check
are ME1a1d to ME1a1j and ME1a2. Read their rows in `plan.md` section 7,
`c3.md` 1.1 and 1.4, `c5.md` 3.1, `lang.md` 2.10, 4.2 and 4.6.

The two checkers are written apart and must agree; one both accept
that `lang.md` refuses is the worst defect. Write cases as `.lus`
programs run with `lus check` (both checkers run; `lus_elab` passes can
be switched off in tests, as `lus_kernel/tests/contents.rs` does) and
as core terms in each crate's kit. Look hardest at:

- a read of an empty cell, a write over a full owned cell, a cell that
  dies full, through a branch, a loop, a nested block, a call with a
  `mut`, an array cell at an index decided or not;
- a twin bound to anything but what its operation prescribes;
- a stack pointer leaving its frame;
- where the core and the kernel disagree.

Report defects in order of weight, each with a case you ran in both.
