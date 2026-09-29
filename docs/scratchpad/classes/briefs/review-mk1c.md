# Review of the kernel's cells

The WPs are MK1c (commit `e591440`, the fixes of `reviews/mk1a.md`),
MK1d (commit `afefbf9`, list and repeat literals as array values) and
MK1e (commit `33afd38`, the `u64` index of a place that runs). Read the
rows MK1a, MK1c, MK1d, MK1e of `plan.md` section 7, `reviews/mk1a.md`
(each finding's decision is what MK1c owed), `reviews/me1a1.md` 3 (what
MK1e owed), `c5.md` 3.1, `lang.md` 2.10 and 4.6, and
`docs/scratchpad/compiler/m7.md` "Why a second checker".

The kernel is the trusted base: a program it accepts that `lang.md`
refuses is the worst defect there is. Look hardest at:

- each decision of `reviews/mk1a.md` 1 to 9: is it done, whole, and does
  a test pin it? Try a variant of each finding's case that the fix may
  miss (a twin under a field under an index, a key spelled through a
  `Term` place or a lend variable, a nested erased field in a layout).
- bounds: can a read, a write, a lend or a twin key with an `Index` step
  that runs escape the `Lt(nat(i), n)` check (an index under a pointer
  step, an index in a key built by a stuck term, an array length known
  only by an `Eq`)? Is the erased `Nat` index ever let into a place that
  runs?
- apartness: two indices are apart only by two closed numbers that
  differ or a `Not(Eq(Nat, nat(i), nat(j)))` in scope.
- the list and repeat literals: length, element type, class of `[v; n]`
  with a `1` element (copies), an empty list.
- `lus_kernel` must not read `lus_core/src/check` or `lus_elab`.

Write cases as hand-built core terms (`lus_kernel/tests/refuse/cells.rs`
and its fixture show how) and run them. Do not report the raw-index
`Lends::apart` of `lus_kernel/src/lends.rs`: it is owed.
