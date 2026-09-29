# PS3: the printers in the spelling of places

The swap to the spelling of `places.md` left three printed spellings of
the old grammar (rows PF1 and MC2 of `plan.md` section 7). Read
`lang.md` 2.1, 2.15 and 4.6 ("The types"), and `places.md` P6 and P12.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Other agents build at the same time: run cargo with
   `export CARGO_BUILD_JOBS=2`.

## What to change

- The core printer (`lus_core/src/print.rs`) prints a key binder as
  `n: Const T`, not `n: const T`; the assertions that read the old text
  (`lus_elab/tests/elab_forms.rs` `a_key_is_left_out_by_a_runtime_callee`
  and any other a search for `: const ` in test assertions finds) follow.
- `MAIN_TYPE` in `lus_cli/src/lowering.rs` is `function (host: Ref
  Host)`, and the three `cli.rs` assertions that print it follow.
- Every other printed form of the old spelling that a search of the
  printers of `lus_core`, `lus_elab` and `lus_cli` finds (`ref T` or
  `mut T` as a type, `[T; n]` as a type, `.val`, `Cell`), each changed
  with its assertions, or listed in the report when it belongs to a
  memory term not built yet.

## Tests

The assertions above, and one printer test per changed form.
Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports the same codes as before (paste both).

## Owns

`lus_core/src/print.rs` for the key, `lus_cli/src/lowering.rs` for
`MAIN_TYPE`, the printers named above for the old forms, and the tests
whose assertions read them. Nothing else. Other agents work now in
`lus_elab/src` and `lus_kernel`: in `lus_elab/src` change only printed
text.

## Budget

About 100k tokens; this WP is small.
