# Review of MK2 (`3c1460b`) with MK1c (`e591440`): the kernel's lends

The probes are hand-built core terms in
`/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/probes_mk2/probe*.rs`,
written as files of `lus_kernel/tests/refuse/` (they use its fixture).
Line numbers are in `lus_kernel/src/lends.rs`. Each finding ends with
the orchestrator's decision.

1. **A lend of a by-value parameter in the result is accepted.**
   `function()` (l.1130) takes `base` after the parameters are opened, so
   `local_cell` never sees a parameter as a local of the frame: `f =
   function (x: u64) -> Ref(u64, x) { ref x }` is accepted (probe.rs).
   `tests/refuse/lends.rs:546` `a_lend_of_a_parameter_in_the_value_that_leaves_passes`
   and `tests/refuse/cells.rs` `a_lend_has_the_type_that_names_its_cell`
   assert it. **Decided** (row MK2 already): a parameter held by value is
   a local of the frame, LUS4013; a parameter of lend type names the
   caller's cell, which is not the frame's. Both tests are turned around.

2. **A `Ptr` moved inside a record, or taken out by a `match`, is never
   counted as freed** (`use_path` l.640 adds `Free` only when the moved
   value is itself a `Ptr`; `go_match` and `open_branch` have no such
   step). `r = ref s.p.deref; _ = consume(s); read r.deref` with `s: Box`,
   `Box(p: Ptr(u64))`, is accepted (probe.rs p2), and so is the `match s
   { Box(b) => { consume(b); read r.deref } }` form (probe7.rs).
   **Decided**: a move or a consumption of a value frees, for the rule,
   every cell behind every `Ptr` among its runtime fields at any depth; a
   field a branch binds from a scrutinee that is a path names the same
   cells as that path's field (`b` is `s.p` for overlap); a `1` read of a
   `Ptr` out of memory is a move of it.

3. **A stuck `Ref match ..` place cites nothing** (`Collector::spine`
   l.228 skips `Elim::Match`): a write to `a` under a reader of `match
   flag { yes => a, no => c }` that the tail returns is accepted
   (probe6.rs). **Decided** (row MK2 already): such a place cites every
   place its branches name.

4. **A body applied where it stands is never walked** (`go_app`
   l.1215-1245 walks the head only when it is a `Var`): `(function (y:
   u64) -> u64 { r = ref y; write y = 5; read r.deref })(x)` is accepted
   (probe9.rs). **Decided**: a `Lam` or a `Fix` in head position is
   walked as a function is.

5. **A lend of a local stored into a cell that outlives it is accepted**
   (`Term::Write` l.795 does not run `leaves` on its value): `x = 5;
   write p.deref = ref x; p` with `p: Ptr(Ref(u64, c))` returns a reader
   of the dead `x` (probe8.rs). **Decided**: a write whose cell is not a
   local of the block (a pointee, a parameter's cell, a cell of an outer
   block) checks its value as a value that leaves: LUS4013.

6. **Tests**: finding 1's test asserts the wrong thing; none covers
   findings 2 to 4. **Decided**: each finding gets its pair.

Weaker, not probed, owed with the rest of the kernel's lends (MK2c):
`Collector::telescope` (l.247) reads a tuple type's dependent lend field
with fresh variables and cites a phantom cell; `Collector::value` on a
`TypeCon` visits its arguments only, never its fields' types, so a lend
into the same value (P10) cites nothing; the `via` skip (`access`,
l.509) lets a write through a `Ref` pass (LUS4010, owed).

Found right: the backward walk's set of later mentions through
branches, defaults, let values, call arguments and loop bodies; a
branch that does not mention a reader may write; two `Ref` lends in a
call pass, a `Mut` beside another lend conflicts; a tail call whose
state cites a local cell refused; a lambda captures no lend; citing
through variable types, tuples and type arguments; overlap by prefix
and apartness; the free of a bare `Ptr`; place normalization; no
`unwrap` or hash iteration; no plan words.
