# layout

Items of the layout session, each closed with its commit or moved on with
why. L<n> is an entry of `findings.md` as of 12e2a18.

## Closed

- R1857a, a deep kernel value dropped without recursion: da869555.
- L564b, a binding that runs a call that is no term at any depth is a new
  value (lang.md 2.7): afda1fef.
- L812a, the kernel refuses a computed tuple type where no term reaches
  one: 9b6056f3.
- L224f, `cong` taken at the type an argument position declares: 1b99906a.
- L284c, the hypotheses 3.1 makes are read in a condition of a step:
  e0396c9a.
- The 3.1 reading of a call no rule reads, in the kernel: fa2d4f3f.
- `plain_array`, Plain at an array by the proof at its element:
  ee994258, 30b95171, 78e058be, 8a43e87a.
- lang.md against std and its examples: 522b206c, 8d437d75, 1cdb0a7f.
- rationale.md against lang.md: 4ae13e76, ffc92f87, b9760af9.
- Section 8 against the codes raised: 2aa0a53b, 4b0cff80.
- LUS4016 in the words of the language: bbeda3b0.
- Speed: a waiting equation tried again only when what it read changed,
  82eb518f; a binding with no definition written once in a solution,
  c68ea0a6; a condition of a step holds only the hypotheses it names,
  266b0924.
- Equality goals by pairs of leaves: already model-based (8721d56f); every
  pair asked is proved, nothing to change.

## Handed on

- L235a, L248b, L570: to elab. L570 fixed there, L248b in part, L235a
  reachable and right as it is.
- The kernel's time on std/vec.lus (about 1.4 s, `is_type` in matching):
  to walk as a finding.
- `fn decided` in lus_decide contents.rs, closing over every binder: elab
  owns it.

## Open

- The closure of a hole's first facts kept for the next hole (`Reads`),
  with an undo trail in lus_decide closure.rs: in progress.
- std.arc and examples.widths: after that.
