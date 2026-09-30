# MK5: the kernel's content discipline, after its phase review

Fix `reviews/contents.md` 1 to 6, 9 and 10 in the kernel, as each one's
decision says, with finding 12's tests; and 8's acceptance (write it
from the decision, with kernel-term tests). Read `reviews/contents.md`,
the rows MK1b2, MK3, MK4, MC4 of `plan.md` section 7, `c3.md` 1.1 and
1.4, `c5.md` 3.1, `lang.md` 2.10, 2.14 and 4.6, and
`docs/scratchpad/compiler/m7.md` "Why a second checker". The reviewer's
probes are in the path the review gives.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree.
2. Other agents build at the same time: `export CARGO_BUILD_JOBS=2`.

## Owns

`lus_kernel/**`. Nothing else.
