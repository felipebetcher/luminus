# MK4: the kernel and a writer's content at a call

Read the rows MK1b, MK1b2, MK3, ME1a2 and MC3 of `plan.md` section 7,
`c3.md` 1.1, `c5.md` 3.1 ("Every lend has a twin, a token's too"),
`lang.md` 2.3, 2.10, 4.6, and `lus_kernel/src/contents.rs`. The
elaborator is being taught the same forms at the same time (ME1a3);
build the kernel's side from the rules, not from its output.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build

1. **The twin after a call with a writer** (`c3.md` 1.1): after a call
   with `m = mut place`, the caller's twin of that place is bound to the
   callee's `m_out` (the field of the call's result the callee's type
   gives), and nothing else; at the end of a body with a `mut`
   parameter, `m_out` is what the body's last twin of that cell holds.
   Today `handed_out` covers blocks, `match` and loops only.
2. **A lend of a token has a twin**, as a lend of a type whose size is
   not known (the decision above): accept it and check it like any.
3. **MC3 found the kernel accepting a read after a move and a write over
   a full `1` cell** in `lus check` output with the core's pass off.
   Find why (is `contents.rs` run by `lus check`, on every body?), and
   fix it. Use `compiler/tests/check/fail/cells_a_read_after_a_move` and
   `cells_a_write_over_a_full_cell` as the cases.

## Tests

`lus_kernel/tests/refuse/contents.rs` and `tests/contents.rs`: a refusal
and a control per item. Acceptance: `compiler/check.sh` passes.

## Owns

`lus_kernel/**`, and `lus_cli/src/**` only if item 3 is there (say what).
Nothing else.
