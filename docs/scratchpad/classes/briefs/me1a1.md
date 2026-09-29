# ME1a1: places, paths, twins and writes in the elaborator

Your WP is the first half of ME1a (`c3.md` ME1a, read with `c5.md`
sections 3.1 and 3.2): the cells the program names and what it does to
them in straight-line code, with no lend. The second half (ME1a2) is
the lends and the allocators. Read `c3.md` section 1, `c5.md` 3.1 and
3.2, `places.md` P1 to P4 and P16 to P18, `lang.md` 2.7 ("Writes"),
2.10 (all of it) and 2.11, the rows MC1a to MC1d, MC2, PS2a and PS2b of
`plan.md` section 7, and the core's `term.rs`, `value.rs` and `eval.rs`
for places and twins before you write code.

## Start

1. `git merge --ff-only claude/happy-babbage-ke0hq7` in your worktree
   (it may be cut from an older commit). Confirm `git log -1` is the
   commit that added this brief or later.
2. Another agent builds the kernel's side at the same time: run cargo
   with `export CARGO_BUILD_JOBS=2`.

## What to build

- **Places from paths** (`lang.md` 2.10 "Paths"; `c5.md` 3.1): a
  variable, `.f`, `[i]`, `.deref`; a field or an index step goes
  through a `Ptr` at any depth (`pp.f` with `pp: Ptr(Ptr(Node))` is
  `Proj(Val(Val(pp)), f)`); `p.deref.f` is LUS2011 "write `p.f`: the step
  goes through the pointer"; `.deref` on what is not a `Ptr` or a lend
  is LUS2011 "`x` points to nothing". A lend's own steps are ME1a2's:
  here a step through a lend is LUS9001 "a lend is not built yet".
- **Twins** (`c3.md` 1.1): the hidden erased binders and hypotheses of a
  parameter `p: Ptr(T, ..)` and of an `Array(T, n)` parameter, "full on
  entry" unless a fact states the content; the twin of a field `p:
  Ptr(..)` of a constructor or a tuple type, bound with it by a pattern;
  a local bound to a `Ptr` or an array bound with its twin; `p.deref` in
  an erased position is the twin; `x[i]` in an erased position is
  `content_at(twin, nat(i))`; the hidden binders are named `_` or carry
  `twin_of` (the printer's rule, row MC1c).
- **Reads, writes and moves of a cell** (`lang.md` 2.10): a runtime read
  `Read(place)` of a pointee or an array cell; a read of a `1` content
  rebinds the twin to `.Uninit`; `mut path = e;` on such a cell is
  `Write(place, e)` with the twin rebound by an erased `Let` right after
  it, `.Init(e)`, `update(twin, nat(i), .Init(e))`, or the record with
  the field replaced; a write to a field of a record in memory owes the
  later fields well typed (LUS4007 is ME1b's check; build the rebinding
  here). A write to `x[j]` rebinds the twin of the whole array; a twin
  keyed by an index place only where 3.1 decided the index apart
  (`c5.md` 3.1, "Twins of array cells").
- **Writes to a local** (`c5.md` 3.1, first item): `mut x = e;` binds a
  fresh core variable; `mut v.f = e;` on a local record keeps the record
  as its fields until a use of `v` whole, which builds the constructor
  and checks it in one go. Writes in branches and loops are ME1b's (the
  LUS9001 of PS2b stays).
- **Indices**: `x[i]` owes `Lt(nat(i), n)` as a hole; beside another
  index of the same array in scope, the elaborator records the `Decided`
  term that decides the two apart, when 3.1 decides it.
- **Literals** (`lang.md` 2.11): `[a, b]`, `[e; n]` and `[]` typed by
  the expected type, `List(T)` or `Array(T, n)` (LUS2002 with none);
  `[e; n]` needs `e` of class `*` or `.Uninit`; `.Uninit` only where a
  `Content(T)` is expected; a `T` where a `Content(T)` is expected is its
  `.Init`, and a constructor `.C(..)` of `T` there too; a `List(T)` where
  a `List(Content(T))` is expected is `contents(items)`; a ghost
  `Array(T, n)` is its content, so `array_len` types.
- **`Ptr`**: the hidden fourth parameter, the allocation identity
  (`c3.md` 1.2), made fresh by an `extern` that returns a `Ptr`;
  `Ptr(T, static)` is `*` with `T: * Type` (LUS2019), never twinned, its
  content never known; an `extern` value with a size is a value form, and
  so is a constant offset on it.
- **Owed by MC1c**: the usage rule of a read of a twinned cell
  (`plan.md` 3.1, "How a `Read` counts in usage": a runtime mention of
  the head only) in `lus_core/src/check/usage.rs`; `Locals::push` and
  `strict.rs` on twins; the programs of `lus_elab/tests/elab_memory.rs`
  and `lus_backend/tests/facts_lowered.rs` that still write the old
  permissions, rewritten or deleted with the reason.

## Tests

`lus_elab/tests/elab_cells.rs`: one test per item, accept and refuse;
`compiler/tests/holes/ok/cells_*`: a `u64` cell behind a `Ptr` written
and read, a `Vec` slot moved in and out, an array filled by writes and
summed, a pointer to a pointer, a record in memory written by field,
`x[i]` with its `Lt` hole, a local record written by field and used
whole. Acceptance: `compiler/check.sh` passes; `lus check` on `std` and
`examples` reports no error of these items (paste it, with each error
left named by the item it waits for).

## Owns

`lus_elab/src/{places,twins}.rs` (new), `lus_elab/src/{expr,block,call,matching,pattern,function,inductive,tuple,top,path,opened}.rs`
for these parts, `lus_core/src/check/usage.rs` and `lus_core/src/strict.rs`
for the items owed by MC1c, `lus_elab/tests/{elab_cells,elab_memory}.rs`,
`lus_backend/tests/facts_lowered.rs` for its old programs,
`compiler/tests/holes/ok/cells_*`. Nothing else: the kernel is another
agent's.

## Budget

About 300k tokens. If you will not finish, stop where `check.sh` passes,
in the order places and twins, reads and writes of a cell, literals,
indices, writes to a local, `Ptr`, the items owed by MC1c.
