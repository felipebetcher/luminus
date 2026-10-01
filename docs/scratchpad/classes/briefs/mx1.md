# MX1: the content phase brought together in all three

ME1b (the elaborator's content discipline, `briefs/me1b.md`) is staged
in `/home/user/luminus/.claude/worktrees/agent-a5f905c23996bc199`, but
taken onto the branch (which now has MC5b in the core and MK6 in the
kernel) six tests fail, and its new shapes need both checkers. Your WP
brings the three together. Read the rows MC5b, MK6 and ME1b of
`plan.md` section 7 (ME1b's is below), `reviews/contents.md`, `c5.md`
3.1, `lang.md` 2.10, 2.14, 4.6, and `docs/scratchpad/compiler/m7.md`
"Why a second checker" (fix each checker by the rule, not by copying the
other).

ME1b built: a loop carries nested changes; a full cell carried as its
value (a state `v: 0 T` with `twin_of`, `lus_core/src/{value,eval}.rs`
and `check/typing.rs` taught it); patterns on lends (`lent_pattern.rs`);
a `1` field moved out of a cell as a twin keyed at `Proj(.., f)` =
`.Uninit`; the record forget (a record whose `1` fields were moved out
and the rest `*` set to `.Uninit` before a statement that asks it);
`Read(p.f)` evaluates to `Read(p.deref).f` in the core; LUS4005, 4007,
4008, 4014, 4016 in the elaborator.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree,
   then `sh docs/scratchpad/classes/briefs/take.sh
   /home/user/luminus/.claude/worktrees/agent-a5f905c23996bc199`.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build, in this order

1. **Soundness**: the kernel accepts the next turn's read of a twin state
   with no fact (`lus_kernel/tests/contents.rs`
   `a_loop_turn_that_leaves_a_cell_from_outside_changed_and_not_carried_is_refused`;
   the core refuses it with LUS4005). Fix the kernel.
2. **The six failing tests**: `lus_core/tests/contents.rs`
   `a_cell_carried_as_the_value_it_holds_passes` (the core's carried
   shape after ME1b's `value.rs`/`eval.rs`: one mapping, in `eval` and
   in `contents.rs`); `elab_cells.rs`
   `a_field_of_class_one_moved_out_of_a_cell_is_not_built` (built now:
   turn it around) and `a_twin_a_loop_changes_has_no_fact_after_it_until_a_write`;
   `lus_kernel/tests/contents.rs` `a_loop_that_carries_the_twin_it_changes_passes`,
   the soundness one above, and `a_move_in_a_nested_block_that_its_block_does_not_hand_out_is_refused`
   (the elaborator refuses that program now: write it as a kernel term).
3. **Both checkers take ME1b's shapes**: a field moved out (twin keyed at
   `Proj(.., f)` `.Uninit`); the record forget; `Read(p.f)` as
   `Read(p.deref).f` in the kernel too; the kernel refusing a pointer
   given back after a field moved out (ME1b's probe `m`).
4. **Owed by the core** (rows MK6, MC5b): a record given back with an
   emptied pointer, and one branch of a block leaving a cell empty then
   the pointer given back, accepted by the core; the false LUS4005 with
   an empty message on branches nested in a block that each fill the
   cell (un-ignore `branches_that_each_fill_the_cell_inside_a_block_leave_it_full`).
5. `std/chain.lus:133` (the writer `state` passed to `pop` in `drain`'s
   loop: carried now?) and the `match`-twin that does not convert with
   itself (the ignored test of row MC5b).

## Tests and acceptance

A refusal and a control per item in each crate it touches.
`compiler/check.sh` passes; `lus check` on `std` and `examples`: paste
what is left.

## Owns

`lus_elab/**`, `lus_core/**`, `lus_kernel/**`, `compiler/tests/**` for
the fixtures these change (say which). Nothing else.
