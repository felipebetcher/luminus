# MB3: the backend's memory, finished

Read the row MB2 of `plan.md` section 7 (what is owed), `c4.md` MB2a
and MB2b, `lang.md` 4.2 and 5, and `lus_backend/src/lower/`.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build

1. Consume-and-return on a path passes the path's address in place
   (`lang.md` 5), as a name does.
2. `resize_array` to 0 bytes: what `lang.md` 4.2 says (a size-0
   allocation calls `malloc(0)`, a null is `.None`); make `resize` agree.
3. The interpreter (`lus_backend/src/rir/interp.rs`) runs `realloc`,
   and `resize` gets a test that runs.
4. `CType` carries `const`, so LUS6006 prints the two signatures apart.
5. A test of a loop state that lives in a slot.
6. The B3 row's owed build of a whole program (`lends_host`, `main`
   taking `Ref Host`) as far as the backend's side goes, on core terms.

## Tests

`lus_backend/tests/**`: a test per item. Acceptance: `compiler/check.sh`
passes.

## Owns

`lus_backend/**`, `lus_cli/src/lowering.rs` for messages. Nothing else.
