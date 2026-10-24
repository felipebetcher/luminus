# Where the work stopped

Development was paused on 2026-10-21. The trunk `classes-atkt1t` is at
4483c6c2 and passed the full gate. `left.md` lists what the language
still lacks. Each session's own `open-<name>.md`, on its branch, says
what is closed, what is in progress and what comes next. Read that file
on the branch, not the copy on the trunk, which may be older.

## Branches

| Session | Group | Branch | Last commit | Unfinished |
|---|---|---|---|---|
| data #241 | A lead | `classes-atkt1t-3vnbt3` | 44560d49 | `wip` 11bcab3f: the core check of the compile-time rule of 2.15, untested. The core sides of L471b and LUS4026 are not started. |
| walk #242 | D lead, A | `classes-atkt1t-6ga50z` | 6d57a0f4 | Group D's batch 2 (5b923a4e) passed T3 but not T4. |
| kernel #287 | A, under walk | `classes-k16wfw` | 1f0ba675 | `wip` c6991903: the kernel side of L471b. 44a8558d (compile-time rule) is tested alone, not T2. |
| elab #239 | B lead | `classes-atkt1t-g2hjyr` | 6c9af1ef | `wip` 10a04b7a: an address that is a `match` on a call (left.md:23). Its part of the `const`-result rule is not written. |
| layout #240 | B | `classes-atkt1t-tfmz4j` | 49c6acfc | `wip` merges d57b7dde (L1143a) and 8d99b913 (L148b, L1123d, half of left.md:47), not tested in full. |
| messages #289 | B | `classes-51pr6c` | f31f7990 | No `wip`, but T2 has not run on the merged tree. That is the first step. |
| backend #243 | C lead | `classes-atkt1t-hqa7ft` | 8188ea04 | Merges with no T3. `wip` on `fix-rivals` 908947ad (left.md:26) and `fix-meets` 8167377f. |
| loops #288 | C | `classes-t39y0f` | c151a143 | None. T2 passed, not yet fed to backend. |
| model #244 | D | `classes-atkt1t-cf59qc` | 0ba0474b | `wip` abb25d81: the codes of invariant contents (left.md:71), which do not build yet. |

## How work resumes

The groups and the merge train are as in the protocol: A (data), B
(elab), C (backend), D (walk). Tests go by tiers: T1 for the change, T2
before a feed, T3 on a group branch, and T4 (`check.sh`) only on a
candidate for the trunk. The language comes first, with code of good
quality. Speed of the compiler waits for a later round.
