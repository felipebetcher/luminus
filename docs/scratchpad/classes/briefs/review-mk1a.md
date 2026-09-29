# Review of the kernel's memory terms and the core's places

The WPs are MK1a (commit `ff29b43`, `briefs/mk1a.md`) and MC2 (commit
`5962e18`, `briefs/mc2.md`). Read their rows in `plan.md` section 7:
they record what the implementers chose where the briefs were unclear
(the kernel resolves `Val` of a lend by the type note first, the core by
the value; the twin layout check; index apartness by any local of type
`Not(Eq(Nat, i, j))`). Read `c3.md` section 1, `c5.md` 3.1 and 3.2,
`lang.md` 2.10, 3.2 and 4.6, and `docs/scratchpad/compiler/m7.md` "Why a
second checker".

The kernel is the trusted base: a program it accepts that `lang.md`
refuses is the worst defect there is. Look hardest at:

- the kernel's twin map (`Env::twin`, `Env::resolve`, `push_binder`,
  `open_call`, `extend_twins`): can a read find the twin of another cell,
  a stale twin, or the twin of an index that is not decided apart? Can
  two places that name different cells convert, or one cell under two
  spellings fail to convert where the core converts them?
- `Read` of a full twin reducing to its value in an erased position: can
  it reduce where the content is not `.Init`, or at the wrong index?
- the resolution of the cell of a lend by type first and by value second:
  can the two disagree in a way that lets the kernel accept a term whose
  twin names another cell than the one written?
- `same_layout`, the class rules of `Array`, `Ref`, `Mut`, `Ref(T,
  Static)`, and the size rules against `lang.md` 2.10, 4.6 and 5.
- counting in `marks.rs`: a `Mut` used twice whole, a `Read` of an erased
  head at runtime, a `Write` whose value is used twice.
- the core side of MC2: `Place::Term` and `Place::Static` in evaluation,
  conversion, typing (`check_place_term`), and `same_cell`/`is_under` for
  them; `deref_place` resolving a lend by value.

Write cases as hand-built core terms (the kernel's tests show how) or as
`.lus` programs where the elaborator builds the terms already (places
and twins of `Ptr` parameters, reads and writes: row ME1a1).
