# PS1: the grammar of places

Your WP is PS1 of `docs/scratchpad/classes/c5.md`: the parser reads the
grammar of `lang.md` 2.1 as it reads now, as a superset that still reads
the old spellings the tree writes. Read `c5.md` sections 1, 2 and PS1,
`c1.md` section 1 (the grammar the parser implements today, with its
eighteen rules), `lang.md` 2.1, and `places.md` P1, P4, P6, P12, P16,
P17 and P19. Then read `compiler/crates/lus_syntax` whole before you
change it.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
   Confirm `git log -1` is the commit that added this brief or later.
2. Up to three agents share this machine (4 cores, 15 GB). Run every
   cargo command, `check.sh` included, with `export CARGO_BUILD_JOBS=2`
   in the same shell command.

## What to build

`c5.md` sections 1 and 2, points 1 to 7, in `lus_syntax`: tokens and
the lexer's reserved words, the AST variants with their builder, the
generic `children` walk and the printer (S-expressions:
`(Ref ...)`, `(Mut ... (to ...))`, `(Const ...)`, `(deref ...)`,
`(write target value)`), and the parser rules. The old forms stay
readable, each marked "the old spelling, read until the library moves":
`mut operand -> operand` as a type, `x.f = e;` as a write through
`Pat::Path`, a mark before `[`, `ref`, `mut` or `const`. Where an old and
a new rule meet (a statement that starts with `mut`), the new one wins.

In `lus_elab`, each new variant gets the arms it needs to compile: it
elaborates to LUS9001 in the words of the language ("a lend type is not
built yet", "`.deref` is not built yet", "a write through `mut` is not
built yet", "`Const` as a type is not built yet"), and every walker of
the AST in the crate (`function.rs`, `measure_search.rs` and the others
a search for `Expr::Ref` finds) covers them. No other change of
behaviour.

The fixture `compiler/tests/elab/fail/an_argument_after_a_result_type_with_an_unknown`
names a definition `Const`, now reserved: rename it `Constant` in the
program and its expected output.

## Tests

One test per point of `c5.md` section 1, accept and refuse, in
`lus_syntax/tests/rules.rs` and `errors.rs`; a snapshot per new form;
the size tests; `syntax/ok` fixtures for `Ref`, `Mut ... ->`, `Const`,
`.deref`, a write, a tuple type of one field; `syntax/fail` fixtures for
a path as a pattern nested in a tuple, `deref` as a name, `()` and `(e)`.
Run `lus dump ast` over every `.lus` file of
`docs/scratchpad/classes/lib/` and paste the count of files and errors
(zero errors expected; report a failure as the parser's or the text's,
and do not edit `lib/`). No test or fixture names that folder.

Acceptance: `compiler/check.sh` passes, and
`cargo run -q -p lus_cli -- check --root std=../std --root examples=../examples ../std ../examples`
from `compiler/` reports what it reported before (20 LUS9001, 2 LUS2011,
1 LUS2013, 1 LUS2024; paste both).

## Owns

`compiler/crates/lus_syntax/**`; in `lus_elab`, only the arms and
walkers for the new variants; `lus_cli` where it prints tokens or the
AST; new files under `compiler/tests/syntax/`; the one renamed fixture.
Nothing else. Other agents work now in `lus_elab/src/{fix,loops,measure,measure_search,passes,top,holes,print}.rs`,
`lus_core`, `lus_kernel` and `lus_backend`: in `measure_search.rs` add
only the arms for the new variants.

## Budget

About 350k tokens.
