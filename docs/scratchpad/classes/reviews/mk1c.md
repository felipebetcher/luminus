# Review of MK1c (`e591440`), MK1d (`afefbf9`) and MK1e (`33afd38`): the kernel's cells

The probes are hand-built kernel terms in the orchestrator's scratchpad,
`/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/rv_mk1c`
(`tests/refuse/probes_body.rs`, included at the end of a copy of
`tests/refuse/cells.rs`; `cargo test -q --test refuse probe_ --
--nocapture --test-threads=1`). Each finding ends with the
orchestrator's decision.

1. **Soundness: `[p; n]` counts its item once.** `marks.rs:921` counts
   the item of a `Repeat` at the outer scale: `[p; 2]` and `[p; 0]` with
   `p: Ptr(u64)` are accepted (a double free, a leak); `[p, p]` is
   refused. **Decided** (`lang.md` 2.10 "`[e; n]` at runtime is a loop of
   `n` stores", 6 LUS4001, `plan.md` row 180): the item of `[e; n]` of
   class `1` is LUS4001 "`e` is used `n` times", whatever `n`; an item
   of class `*` or `0` counts as now.

2. **Soundness: `same_layout` skips every parameter whose type is not a
   sort.** `cells.rs:865-884`: `write p.deref = v` with `p: Ptr(Buf(4))`,
   `v: Buf(8)`, `Buf = type (n: Nat) { mk(data: Array(u64, n)) }` is
   accepted (8 words into a 4-word cell). **Decided** (`lang.md` 4.6
   "Layout": every array length not behind a `Ptr` decided equal): a
   parameter of a type is layout-relevant when it occurs in the type of
   a runtime field of one of its constructors outside a `Ptr`, directly
   or through a type that takes it as a layout-relevant parameter; two
   arguments of it are compared, types by the layout, values by 3.1
   (convert, or an `Eq` in scope). `Vec(items) -> Vec(set_nth(..))` and
   `Option(Ptr(Node(id), id))` still pass (`lang.md` 4.6).

3. **Soundness: a stuck read has no time.** `eval.rs:738` leaves
   `Read(cell)` stuck when the twin is not an `.Init` constructor, and
   `conv.rs:374` equates two `Read`s by the cell alone: `a = read
   p.deref; twin p.deref := unk; b = read p.deref; z: Eq(a, b) = refl`
   is accepted, and so is a fact `Eq(read p.deref, 0)` carried past an
   unknown write. **Decided** (`lang.md` 2.10: a cell's content changes
   at each write): a stuck memory head that reads a twin (`Read`, `Val`)
   depends on the twin it waited on; two such heads convert only when
   they name the same cell under the same twin (the same binder, or
   both under none). The core is probed with the same program and gets
   the same fix if it has the hole (MC1f).

4. **Soundness: a twin of a `Ptr(T, static)` cell.** `cells.rs:643`
   refuses only a key rooted at `Place::Static`; a twin of `p.deref`
   with `p: Ptr(u64, static)` is accepted and its read reduces.
   **Decided** (`lang.md` 2.10: no fact is read from it): a twin whose
   key goes through a `Ptr` into `static` is refused.

5. **A `Let` twin holds any value.** Owed by MK1b already (`c3.md`
   MK1b: "a twin rebound to anything but what the operation beside it
   prescribes"). Until MK1b, the kernel trusts the elaborator's twins;
   MK1b is the next kernel WP after MK1f.

6. **False refusal: a field of class 0 by its type, with no `0` mark,
   stays in the layout** (`cells.rs:896`). **Decided**: a field is
   erased for the layout when it is marked `0` or its type is of class
   `0` (`lang.md` 4.6, 2.12).

7. **Missing tests**: the bound of an index in a lend and in a twin
   key; 1 and 2. **Decided**: each gets its pair.

8. **Minor, false refusal**: a length known only by an `Eq(Nat, n, 4)`
   with `Lt(nat(i), 4)` in scope is refused. **Decided**: `in_bounds`
   takes `Lt(nat(i), m)` with `m` decided equal to the length by 3.1, as
   `same_layout` does; done if it fits.

Found right: decisions 1 to 9 of `reviews/mk1a.md` (the read type by
the twin, bounds through `Use::Runs` for read, write, lend and twin
key, a read of an untwinned local as a use, erased `0` fields dropped,
every index step of a key, `Static` names no cell, normalized keys and
stale twins, `index_twins` stopping at a prefix); apartness only by
closed numbers or a `Not(Eq)` in scope; the `u64` index in a place
that runs; list and repeat lengths and element types; no read of the
core's checker or the elaborator; no `unwrap`; no plan words.
