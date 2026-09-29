# Review of ML1 (`aeaafce`): the core's lends pass

The probes are core-term tests in the orchestrator's scratchpad,
`/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/rv_ml1/`
(`head.rs` is lines 1-135 of `lus_core/tests/lends.rs`; `probes*.rs`
follow it; `cat` them into `lus_core/tests/rv_probe.rs` to run). Line
numbers are in `lus_core/src/check/lends.rs`. Each finding ends with the
orchestrator's decision.

1. **Soundness: a `match`'s branches are not on the rest of the path
   while its scrutinee runs** (`match_on`, l.403-424, pushes only the
   default): a write in the scrutinee under a reader only a branch reads
   is accepted (p1). **Decided**: while the scrutinee walks, every
   branch body is on the rest, with its fields.

2. **Wrong behaviour, blocking: an access through a `Mut` parameter
   used again is LUS4012** (`except: None` for read, write and lend,
   l.1347-1391): `write w.deref = 5; write w.deref = 6; w` (p20).
   **Decided** (`lang.md` 4.6 "The body"): an access whose place goes
   through a lend variable is not in conflict with that variable; it
   still is with every other live value citing the cell.

3. **Soundness: a writer passed bare is no access to the cell it
   lends** (`use_path`, l.1271-1296): `g(c, w); r2.deref` with `r2:
   Ref(u64, c)` live is accepted (p37). **Decided** (`lang.md` 4.6
   "Passing a lend on"): a runtime use of a variable of `Mut` type is a
   write of the cells its type lends, and of `Ref` type a read of them.

4. **Soundness: a body with no `Read`, `Write` or `Lend` is skipped**
   (l.57, `touches_memory`): `drop(a, p); r` with `r: Ref(u64,
   p.deref)` is accepted (p8). **Decided**: the shortcut goes; every
   body is walked.

5. **Missing check: LUS4010 through a reader held in a field, bound by
   a `match`, or in an array** (`pointee`, l.697-711): `write s.r.deref
   = 1` with `s: (r: Ref(u64, c))` is accepted (p11). **Decided**:
   "through a reader" is decided by the type held at the outer place (a
   `Ref`), not by the place's shape.

6. **False refusal: a `match` on a path of class `1` that holds a `Ptr`
   frees the cells behind it** (p2). **Decided** (as the kernel's
   decision, `reviews/mk2.md` 2): a `match` on a path moves nothing by
   itself; each field it binds names that path's field, and the move or
   the free is where the bound field is used. A move of a whole value
   elsewhere (`y = x`, an argument) still frees behind its `Ptr`s.

7. **Missing tests**: each finding gets its pair, and the list of the
   review (a `Mut` parameter written and read, a scrutinee that writes,
   a default, a let value, a call argument, an applied lambda, `mut
   r.deref` and a move-out through a reader, a write out of the frame,
   a `Ref` of a `Ref`, `Place::Term` cites, a branch field, a free behind
   a `Ptr` in a record, a lend in a loop state, a `mut` returned, `f(mut
   x, x)`).

8. **Minor**: LUS4012 says what was done ("written", "moved",
   "freed", "read") and LUS4013 where the lend goes (a result, a field,
   a loop state, a tail call), as `lang.md` 6; a nested `match` of places
   and a stuck `match` in a type cite every place their branches name;
   `one_call` also sees a `Read` argument beside a `mut` of the same cell
   (LUS4009).

Found right: let values, call arguments, tuples, defaults, loop bodies
and applied bodies on the path; a by-value parameter a local of the
frame; LUS4013 for a local written into a pointee and a call result
carrying a local's lend; LUS4010 for `mut` through a reader; a free
through a branch field; a ghost mention not a runtime one; index
apartness; no panics, no hash iteration, no plan words; lend errors
kept by `erased.rs`.
