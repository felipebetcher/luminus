# PF1, PF2: the fixtures respelled in the spelling of places

Your WP is PF1 or PF2 of `docs/scratchpad/classes/c5.md` (the prompt
says which). The swap to the spelling of `places.md` is done (row PS2b of
`plan.md` section 7): `std/` and `examples/` are in it, the parser reads
it alone, and every fixture or test the swap broke waits on a `LATER`
list with the comment "waits for its program respelled". You respell
them. Read `c5.md` PF1/PF2 and sections 1 and 3.1, `places.md` P1 to
P6, P12, P16 to P18, `lang.md` 2.1, 2.7 and 2.10, and `std/vec.lus` and
`std/memory.lus` as models of the spelling.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Two agents build at once: run cargo with `export CARGO_BUILD_JOBS=2`.

## What to do

Your directories, and nothing else:

- PF1: `compiler/tests/{syntax,elab,modules}/**` and the source strings
  of the tests of `lus_syntax`, `lus_elab` and `lus_cli`.
- PF2: `compiler/tests/{check,holes,build,parity}/**` and the source
  strings of the tests of `lus_core`, `lus_kernel`, `lus_decide` and
  `lus_backend`.

The respelling, mechanical where it is (a script in your scratchpad,
never committed), by hand where not:

- `ref T` and `mut T -> U` as types become `Ref T` and `Mut T -> U`;
- a key `n: const T` becomes `n: Const T`;
- `[T; n]` as a type becomes `Array(T, n)`;
- `.val` becomes `.deref` (and `p.val.f` becomes `p.f`);
- `Cell`, `cells`, `cell_at`, `cell_at_*` become `Content`, `contents`,
  `content_at`, `content_at_*`;
- a write `x.f = e;` becomes `mut x.f = e;`, and `x = e;` over a name in
  scope becomes `mut x = e;` when it is a change, or a new name when the
  program means a second value;
- a lend the caller holds is passed bare (`puts(host, text = ..)`).

A fixture whose subject is a rule `places.md` changed is not bent to
pass: report it with the rule, and leave it on its list with the reason
in the words of the language. Every entry "waits for its program
respelled" of your directories leaves its list when its fixture passes;
an entry that still fails after the respelling gets the reason it waits
for, a feature named as `lang.md` names it.

## Tests

The harnesses of your directories. Acceptance: `compiler/check.sh`
passes; no entry "waits for its program respelled" is left in your
directories; the report lists every entry that changed its reason.

## Owns

The directories and test files of your part, and the `LATER` entries of
their harnesses. Nothing else.

## Budget

About 250k tokens. If you will not finish, stop where `check.sh` passes,
and report the entries left.
