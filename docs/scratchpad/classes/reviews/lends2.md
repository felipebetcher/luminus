# Review of the rule of lends in both checkers: ML1b (`7f65c37`), MK2d (`a2b0177`), MK2e (`4583b7b`)

The probes are in the orchestrator's scratchpad,
`/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/rv_lends2/`:
core `core1..core12.rs` (appended to a copy of `lus_core/tests/lends.rs`
by `run_core.sh`), kernel `k_head.rs`, `k1..k7.rs` (`run_k.sh`). Each
finding ends with the orchestrator's decision.

1. **Soundness, both checkers: a lend inside a type former nested in
   the same type former is never cited** (core `lends.rs:1175`
   `ctor_fields`, kernel `lends.rs:426` `fields`: the guard against a
   type that holds itself is keyed by the type alone). `s:
   Wrap(Wrap(Ref(u64, c)))` live while `w.deref` is written is accepted
   by both. **Decided**: the guard is keyed by the type and its
   arguments (after `whnf`); a type met again with the same arguments
   is the one type that holds itself, and it cites what its first
   opening cites. A test at depth 2 in both.

2. **Core false refusal, the kernel accepts: a chain of lends lent on
   at depth 2** (`t = mut s.deref` evaluates `t`'s type to `w.deref`,
   losing `s`). **Decided** (row MK2d): the chain is kept by the lend
   variables a lend was made through, not read back from its type.

3. **Core soundness hole, the kernel refuses: a lend or a move in an
   argument is not alive while the later arguments of the same call
   run** (`app`, `runtime_args`, `one_call`): `h(b, mut b, { write b =
   5; 0 })` and `g3(a, mut p.deref, p)` are accepted. **Decided**
   (`lang.md` 4.6, LUS4009): an argument, a tuple field and a
   constructor field already evaluated is alive until the call or the
   value is made, for the rule, as a temporary that cites what its type
   cites.

4. **Kernel: no LUS4010 for a `Mut` parameter's cell freed or stored**
   (the core has it). **Decided**: the kernel gets it (`lang.md` 4.6
   "The body"), with its own `Why`.

5. **Core looser on a whole read of a record that lends into itself**
   (P10) as a scrutinee or an argument (only a let is checked).
   **Decided**: any whole-value read of it, as the kernel.

6. **Minor**: `Name(0)` for a branch field's name in a message.
   **Decided**: the field's name.

Found right: lending on at depth 1, returned, across a call; a use of
the root while a lend lives; a call's result reader keeping its cell;
LUS4010 through a reader bound by a `match`, behind a `Ptr`, in an
array; a stuck type citing its branches; the core's LUS4010 for a
`Mut` parameter's cell; no hash output, no plan words, no new panics.
