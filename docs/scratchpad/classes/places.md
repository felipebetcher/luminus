# Places: writes, lends that name their cell, `Const`, `Array`, tuples of one

Decided after the second stop, in one discussion with the owner. It
replaces parts of `lends.md`, `cells.md`, `const.md` and `tuples.md`, and
the rows of `plan.md` 3.1 that section 7 below lists. `lang.md` and
`rationale.md` are written from it; the library text is in `lib/`.

## Decision

- **P1. Writes.** A change is `mut path = e;`: the primitive write, the
  cell lent `mut` for one statement and given `e`. The type of the cell may
  change when its layout does not (LUS4016). `x = e;` only creates: when
  `x` is in scope it is LUS2032, "`x` already exists: write `mut x = e`".
  There is no shadowing, no `:=` and no `var`. A move, an argument by name,
  a tuple field and a loop state keep `=`. The layout-changing rebind of
  the old 2.10 goes.
- **P2. Writes in branches and loops.** A write inside a `match` branch
  reaches the enclosing block, with the content known per path: where the
  branches agree, that content, otherwise the `match` of the scrutinee
  over what each left. A write inside a loop body to a variable from
  outside is a `mut` the body holds for the loop: after it the content is
  unknown unless a state carries it. A record may be invalid in the middle
  of a change; a use of it whole is checked in one go.
- **P3. A path names its own cell.** `ref p`, `mut p`, `mut p = e`,
  `Ref p`, `Mut p` act on the cell the path names, a lend held there
  included: there is a lend of a lend (`Ref Ref T`, `Mut Ref T`,
  `Ref Mut T`, `Mut Mut T`). `mut w = e` makes `w` lend another cell.
  Transparency, where a lend's name was its target, is gone: it gave one
  text two meanings, in concrete and in generic code (`Vec(Ref Str)`).
- **P4. `.deref`.** The step `.deref` is the cell a `Ptr` or a lend points
  to, and replaces `.val` everywhere. `deref` is reserved. Field and index
  steps go through a `Ptr` and a lend at any depth, since neither has
  fields, so `.deref` is written only where the whole cell is meant;
  `p.deref.f` is LUS2011 "write `p.f`". In an erased position a lend is its
  value, so a fact about the lent content writes `.deref`:
  `Eq(buf.deref, [value; nat(n)])`, and in a result `.deref` of a `Mut`
  parameter is its exit content.
- **P5. Passing a lend on.** A reader the caller holds is passed bare and
  copied. A writer passed bare to a binder of lend type (a parameter or a
  field) is lent on: untouched while the callee runs or the value lives,
  then back with the promised type. A writer moves only when returned.
  `main`'s `host` is passed bare: `puts(host, text = "hi")`.
- **P6. The type of a lend names its cell.** `Ref e`, `Mut e`,
  `Mut e -> U`. When `e` is a type, the cell is any cell of that content,
  generic per occurrence in a parameter, fixed by the value in a binding.
  Otherwise `e` is a place: a path, `.deref` of an expression of lend type
  (`Ref f(x).deref`, a cell a ghost function computes), or a `match` of
  places. A result and a field name the cell (LUS4017); nothing is read off a body.
  `Ref Const T` needs none. The value `ref x` has the type `Ref x`.
- **P7. One rule.** On every path, while a live value's type cites a cell,
  the overlapping cells are not written, moved, consumed or freed by
  anyone else, and not read either when the value is a writer. A type
  cites every cell its free variables can carry, transitively. Overlap is
  by prefix, or by indices 3.1 cannot separate (a proof is accepted).
  Cells come from a variable, an allocation or a path, never from a
  number. Gone: "alive in every branch of a statement", LUS4009 "one lend
  parameter of its kind", LUS2018 on `Mut` positions. Kept: LUS4009 for
  two lends of one cell in one call with a `mut`. A lend of a local that
  outlives it is LUS4013.
- **P8. `Mut e -> U`.** The type follows the writes, each of the same
  layout; `U` is fixed and holds for every value it can take (LUS4016).
  The promise is kept at the `}` of a parameter, the last mention of a
  local writer, where a value holding it is taken apart, or in a callee
  that takes it over; checked per path (LUS4011). `U` may name the
  arguments, the fields of the result and the exit content. A `Mut` stands
  in any position; a value holding an unkept one is class `1`.
- **P9. Values that hold lends.** The usual form is a type parameter:
  `Token = type (Text: Type) { Token(text: Text, kind: u64) }`, used as
  `Token(Ref source)`, and `Token(Ref Str)` in a parameter. A type that
  speaks of parts of one cell takes a ghost reader and paths through it:
  `Ends = type (src: 0 Ref Array(u64, 4)) { Ends(first: Ref src[0], last:
  Ref src[3]) }`. `Ref src` alone is the ghost's own cell, LUS4015 "write
  `src.deref`". `Ref src.deref` is the singleton of `src`; a mark on a value
  (`* src`) and a value as a type (`text: src`) stay errors. Containers
  carry the cell per element: `Vec((i: 0 u64, t: Token(Ref source[i])))`.
  No subtyping between lend types.
- **P10. A lend into the same value.** A field may lend a cell an earlier
  field owns behind a `Ptr`: `Parser(buf: Ptr(Buf), cur: Ref buf.deref)`.
  The root is the allocation; the record moves whole and never moves the
  cell lent; the lend field alone blocks. An inline field lent by another
  is LUS4013, unless the record is built in place in a heap cell and never
  moved.
- **P11. Limits.** No view types: pass the part. Two writers into one
  container need a proof that the indices differ.
- **P12. `Const`.** `const e` only computes. `Const T` is a `T` the checker
  computed, the modality `□`: `Const T` stands where `T` is expected, and
  never the reverse (LUS2030). Keys are `n: Const u64`. `Ref Const T` is a
  reader of static data, `Const Ref T` a reader whose address the checker
  knows (a symbol and an offset). A string literal is `Ref Const Str`. The
  frozen reader is always `ref const e`, `const` allowed there on a
  `Const`; `ref n` on a `Const` in runtime code is LUS2035. A materialized
  `Const` holds no token and no lend of the checker's memory (LUS2035).
  `Const Mut T` on a function that runs is LUS2018; `Mut Const T` is
  LUS4015.
- **P13. Constants that change.** A local of type `Const T` has no runtime
  cell; `mut n = e` writes it in the checker, `e` closed, on a path the
  checker decides (LUS2034). A local bound to a value form without `Const`
  is an ordinary cell.
- **P14. The checker's memory.** Under `const` and in functions the checker
  runs: cells, `ref`, `mut`, `Ptr`, the allocators of `memory.lus` and
  `alloca` with equations, the target's layouts. `memory.checker_heap` and
  `memory.close_checker_heap` give and close the state of `malloc` there
  (a detail settled while writing `lang.md`). Tokens are free inside; a
  materialized value has none, so nothing leaks. An `extern` with no
  equation, and the number of a checker address, are stuck. Lends of the
  checker's cells stay inside what it runs.
- **P15. Functions the checker runs.** A result `Const U` makes the function
  run in the checker at every call, with no `const` at the call. Each
  runtime binder is `Const` (LUS2033), and may be `Const Mut T`,
  `Const Ref T` or a checker token. A call stands on a decided path
  (LUS2034). A function that only changes what it is lent returns
  `Const Unit`. `const e` stays for calling an ordinary function once.
- **P16. `Array(T, n)`.** The type `[T; n]` becomes `Array(T, n)`, an
  extern former of the prelude that the checker and the backend know, of
  the class of `T`, injective. `[e; n]` and `[a, b, c]` stay values, of
  `List` or `Array` by the expected type. The old form was the one real
  type-or-value ambiguity with two valid readings.
- **P17. Tuples of one field.** `(x: T)`, `(x = e)`, `(x = p)`, always by
  name, on an erased tuple too; the layout of `x`; a type distinct from
  `T`. `(e)` stays the grouping error, `()` does not exist, and a tuple
  generator gives `Unit` for none. A tuple value where a type is expected
  is LUS2036 "a tuple type names its fields".
- **P18. `Content(T)`.** `Cell(T)` becomes `Content(T)`, `cells` and
  `cell_at` become `contents` and `content_at`, and the lemmas
  `cell_at_*` become `content_at_*`. "Cell" is the place only. `Place`
  stays internal.
- **P19. Words.** Reserved: `Const`, `Ref`, `Mut`, `deref`, beside `const`,
  `ref`, `mut`. New codes: LUS2032 to LUS2036 and LUS4017.

## Why

The reasons are in `rationale.md` under the sections of `lang.md`, the
same place every other reason is. In short: type theory under the hood,
with nothing implicit. The cell a lend names is Oxide's provenance and
Mojo's origin, as an erased index; `Mut e -> U` is L3's strong update with
RustHorn's prophecy; `Const` is the staging modality of Davies and
Pfenning and of Kovács's 2LTT; linearity is not uniqueness (Marshall,
Vollmer and Orchard), which is why a copyable `Const` holds no writer;
`Array`, `Ref`, `Mut` and `Const` as names follow the non-punning of GHC
proposals 475 and 378.

## Rejected

A lend that lives only during the call (a copy of Rust, and nothing stored
or returned). `@` for a cell. The cell of a result inferred from the body.
Removing `Ref` and `Mut` for type-directed `ref`/`mut` (a hole at generic
parameters). A region `frozen` beside `static`, and the precise type
`Ref const e` (`Const` covers both). A transparent lend. `.val`, `.*`,
prefix `deref` and `^` for the dereference (a field look; ugly; `(deref
p).f`; clashes with prophecy and a future xor). `* src` and `text: src`.
`[T; n]` as a type. No tuple of one (the old reason was grouping only).

## Pending, for the round's README

- **Address and permission apart.** `Addr(p)` runtime and copyable,
  `Own(p, c)` ghost and linear, `Free(p, id)` ghost and linear, `Ptr` their
  junction. Open: where the `Own`s live (a ghost map), number and address
  conversions, how the content facts move.
- **Freezing the heap.** `ref const` over a result that holds `Ptr`s:
  the blocks moved into static data and the tokens consumed there (C++'s
  non-transient allocation, P1974).
- **A kernel bug.** A `match` on a value whose type a branch refined is
  accepted by the checker and refused by the kernel, LUS7001 "this term is
  malformed".

## What changes in the other files

- `lang.md`: 1.1 to 1.3 (spellings), 2.1 (grammar, words), 2.2, 2.3 (a
  lend passed on), 2.5, 2.6, 2.7 (writes, no shadowing), 2.10 (paths,
  `.deref`, `Content`, `Array`, values that hold lends), 2.11, 2.13, 2.14,
  2.15 (all of it), 3.1, 3.3, 3.4, 4.2 to 4.7 (4.6 all of it), 5, 6, 7, 8.
- `rationale.md`: the same sections.
- The library, in `lib/std/` and `lib/examples/`: `.val` to `.deref`,
  `[T; n]` to `Array(T, n)`, `Cell` to `Content`, `const T` keys to
  `Const T`, `ref T`/`mut T -> U` types to `Ref`/`Mut`, facts on lent
  contents through `.deref`, writes through `mut`, no name bound twice,
  lends passed on bare. `std/` and `examples/` keep the old text until the
  compiler parses the new one, as `c0.md` did.
- `plan.md` 3.1: the rows this file overrides, listed there.
- The compiler: none of it yet. The milestone files and the briefs of
  waves 7 to 12 predate this file and are read with it.
