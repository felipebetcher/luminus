# Review of MC1a: the core's memory terms

The WP is `c3.md` MC1a, landed in commit `0bdef7f`, with `Term::Const`
added at the orchestrator's request (`plan.md` 3.1, the rows "review of
K7"). Read the row MC1a of `plan.md` section 7 and the rows of 3.1 that
cite MC1a: they record what the implementer chose where `c3.md` was
unclear.

Read `c3.md` section 1 entire and section MC1a, and skim MC1b, ME1a and
MK1a (who will read these terms); `plan.md` 3.2 and 3.3; `lang.md` 2.10,
4.6 and 1.3.

Look hardest at:

- the twin map in evaluation: `Env::push_twin`/`Env::twin`, every place
  a binder is pushed; can `Val(p)` find the twin of another cell, or an
  outer twin where an inner one stands? De Bruijn shifting of places
  under binders, in evaluation, quoting and zonking.
- `Read` of a full twin reducing to the value: can it reduce where the
  twin is not `.Init`, or at an index that is not the one read?
- conversion of places and of `Ptr` with two identities: two different
  allocations must never convert.
- `class_of` of the new types against `plan.md` 3.2.
- the printer: hides twins, `.Init`, `cells`, `Ptr`'s fourth argument and
  `Place` parameters, and nothing else.
- the not-built arms in the passes, the kernel and the backend: a
  refusal, never a silent acceptance and never a panic; the walkers that
  go through `flat_parts` instead of refusing (`passes.rs`,
  `pub_signature.rs`, `unify.rs`, the kernel's `ending.rs`): can one of
  them let a new term through a check that should have refused it?
