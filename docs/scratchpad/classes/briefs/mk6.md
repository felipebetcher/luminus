# MK6: the kernel and a writer's call as the elaborator makes it

Read the rows ME1a3, MK4, MK5 of `plan.md` section 7, `c5.md` 3.1 ("A
writer's content at the end", "Every lend has a twin, a token's too"),
`lang.md` 2.3, 2.10 and 4.6, and `lus_elab/src/writers.rs` for the shape
it makes (read the shape, then check it by the rules).

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## What to build

1. The kernel accepts a lawful writer call as ME1a3 makes it: the
   result tuple `(m_out, [v: 0 U, Eq(m_out, .Init(v))], …, value)`, the
   call bound in front, the caller's twin rebound from `t.i`. Today
   `examples/hello.lus` and any writer call are LUS7001 ("a twin holds
   what no operation on its cell prescribes"); a string literal given to
   `puts` is LUS7001 on its static read. Check each shape by the rule,
   and refuse the unlawful variants.
2. `a_writer_parameter_left_empty_is_refused` in `tests/contents.rs` is
   ignored (the elaborator refuses the program first): write it as a
   kernel term in `tests/refuse/contents.rs`.
3. The row MK5's left items: a lambda's exits checked; pointers inside
   records in a result walked; settled decisions kept through `exits()`.

## Tests and acceptance

A refusal and a control per item. `compiler/check.sh` passes, and `lus
check` on each file of `examples` gives no LUS7001.

## Owns

`lus_kernel/**`. Nothing else.
