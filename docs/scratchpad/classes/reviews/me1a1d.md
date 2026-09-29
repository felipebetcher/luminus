# Review of ME1a1c (`ed83b9d`), ME1a1d (`79730b5`) and MC1e (`def99b9`): places and twins in the elaborator and the core

The probes are `.lus` programs in the orchestrator's scratchpad,
`/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/rv_me1a1d`
(`c.txt`, `w.txt`, `l2.txt`, `l3.txt`, `s.txt`, `r.txt`, `a2.txt`,
`f.txt`, `d.txt`, `e.txt`, `m.txt`; `go.sh <file>` runs them with a
cut-down `std` in `rv_me1a1d/std`). Each finding ends with the
orchestrator's decision.

1. **Soundness: a change a block inside an expression makes reaches a
   later part of the same statement stale.** Rebinds are bound at the
   next statement: `r = take2(a = { mut q.deref = 5; 0 }, b = { wrong:
   Eq(q.deref, .Init(3)) = .Refl; 1 })` after `mut q.deref = 3` is
   accepted, kernel included (`c.txt` e3c). **Decided**: a change that a
   block inside an expression makes to a cell or to an outer local,
   when a later part of the same statement mentions that cell or local,
   is LUS9001 "a change inside an expression that a later part of the
   statement reads"; otherwise it reaches the end of the statement as
   now.

2. **Soundness: a write to an outer local inside a nested block is
   lost** (`check_block` drops local rebinds with `truncate_locals`):
   `a: u64 = { mut i = nine; 0 }; buf[i]` with `ok: Lt(nat(i), 4)` is
   accepted (`w.txt` w3, `b3`), and `Eq(i, nine)` after it is refused
   (w1). **Decided** (`lang.md` 2.7): the rebinds of outer locals a block
   makes pass out of it as its twins do, bound at the end of the
   enclosing statement, under 1's rule.

3. **Soundness: a loop body sees an outer local it writes at its entry
   value on every turn** (`l2.txt` l1, `l3.txt` n1 prove `Empty` in a
   reachable branch). **Decided** (`lang.md` 2.14 "Writes": a write to
   an outer variable in the body is a `mut` lend held for the whole
   loop): inside the body, an outer local or a twin of an outer cell
   that the body changes is a fresh erased binder of its type at the
   start of the body, with no fact about it; after the loop, the same
   (the rows ME1a1d and ME1b keep the LUS9001 until the twin after a
   loop is built, where they give one now).

4. **Wrong behaviour, a regression: LUS9001 "a twin after a block that
   names a local of the block" at a function's end** (`s.txt` s3, s4:
   `y = p.deref; mut p.deref = y; p`). **Decided**: at the end of a
   block, each local of the block that a passing twin names is replaced
   in it by a fresh erased binder of its type, bound in the outer block
   (its facts are lost; the twin keeps its shape, so a cell written
   whole stays full). A twin of a cell that is a local of the block is
   dropped as now.

5. **Wrong behaviour: LUS4005 on every field write into an array of
   records** (`a2.txt` q1, q3, q5; `places.rs:776-802`). **Decided**:
   `record_is_full` decides the element's content from the array twin
   at that index (`contents`, `update`, a parameter's array full on
   entry), and the message says "not decided full" where it is not
   `.Uninit` for sure.

6. **Soundness: no LUS4005 for a record behind two pointers or a
   tuple's `Ptr` field, and a `1` field moved out of a cell is not seen**
   (`f.txt` f2, f3; `r.txt` r1, r2: a double move). **Decided**: a
   stated content at any depth makes a twin of that cell, for a
   parameter and for a `Ptr` field of a call's result (with ME1a1e's
   twins of `Ptr` fields); a cell with no twin is full only when it is a
   parameter's pointee at any depth whose content is not stated,
   otherwise not decided (LUS4005 on a field write, refused on a read);
   a `1` field moved out of a record cell outside a pattern on a writer
   is LUS9001 "a field moved out of a cell" until a twin of a record
   with a field moved out is built (`c3.md` 1.4, `lang.md` 2.10 "A
   pattern on a lend"); a `*` or `0` field read stays a read.

7. **Missing tests**: each finding above gets a pair; a nested block in
   a `match` branch followed by a read; the new "a change in a branch"
   message by a write, not only a `1` read.

8. **LUS9003 on valid programs**: `c = q.deref == 3; match c { .. }`
   after a write (`d.txt` i2, h1; `e.txt` p2), and a loop with a `Ptr`
   state and a fact about `q.deref` in its body (`l2.txt` l3, "an id
   that this store does not hold"). **Decided**: bugs to find and fix.

9. **Minor**: `places.rs:403`'s comment says "owed": say what the
   language does; `matching.rs` `body_of` drops a branch local's rebind
   where it is made; `block.rs` `mentioned_after` with `root: None`
   refuses by the cell, not skips.

Found right: sequential rebinds; a `match` scrutinee's twin in its
branches; branch changes read after (LUS9001, through an alias too);
the bound of an index (LUS3001 without it, an index rebound before or
inside refused); the core: `[p; n]` of a `Ptr` LUS4001, `Buf(8)` into
`Buf(4)` refused (by the elaborator), no twin through a `Ptr` into
`static`, a read past a closed length refused; no `unwrap`; no plan
words but 9's comment.
