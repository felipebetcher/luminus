# MB2: the backend's memory (MB2a and MB2b)

Your WP is MB2a and MB2b of `c4.md` together, read with `c5.md` 3.2
(its MB2a item adds `.deref`, a lend of a variable that holds a lend,
a write to a local as the rebinding it is, and `Ref Const Str`). Read
`c4.md` MB1, MB2a, MB2b, `c3.md` 1.1 to 1.5, `c5.md` 3.1, the rows MB1,
B3, MC2, MK1a, ME1a1 to ME1a1i of `plan.md` section 7, `lang.md` 2.10,
4.2, 4.6 and 5, and `lus_backend/src/lower/` before you add to it.

The elaborator does not build lends yet (every `ref`/`mut` is LUS9001
"a lend"), so the build programs that need one cannot run: write the
backend's tests on core terms (`lus_backend/tests/body.rs` shows how),
and write each build program of `c4.md` MB2a with its `.expected` and
`.rir` as a `LATER` entry "waits for lends (lang.md 2.10)" where it
needs a lend; the ones that need none (a local array, a pointer
written and read, `[e; n]`) run now.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build

`c4.md` MB2a, then MB2b, as written there and in `c5.md` 3.2, and the
row MB1's owed LUS6002 wording (a `NoLayout` for a length that runs and
for a bare `Str`, its message in `lus_cli/src/lowering.rs`).

## Owns

`lus_backend/src/lower/**`, `lus_backend/tests/**`,
`lus_cli/src/lowering.rs` for the message, `compiler/tests/build/*` for
the memory programs, the `LATER` list of the build harness for the
entries you add (say which). Nothing else.
