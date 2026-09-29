# Review of MK1a (`ff29b43`) with MC2 (`5962e18`): the kernel's memory terms

Run on `ef59eca`. The probes are hand-built kernel terms in a scratch
crate that reuses `tests/refuse/fixture.rs` and the `Mem` helpers of
`refuse/cells.rs`: `probe_mk1a.rs` in the orchestrator's scratchpad
(`/tmp/claude-0/-home-user-luminus/8b19b44f-cf1d-5e3f-a13b-b7f941d77da9/scratchpad/probe_mk1a.rs`).
Each finding ends with the decision of the orchestrator.

1. **Soundness: a proof of `Eq(u64, 5, 0)` is accepted.**
   `lus_kernel/src/cells.rs` `read_type` (l.299), `val_type` (l.337),
   `field_type` (l.158) type a read and `Val` by the pointer's declared
   pointee `T`; `write_type` accepts a `U` of the same layout (`lang.md`
   2.10), and `twin_layout` (l.432) checks the layout only. With `T =
   (a: u64, h: 0 Eq(u64, a, 0))` and `U = (a: u64, h: 0 Eq(u64, a, a))`,
   `write p.deref = (5, refl)`, a twin `Content(U)`, then `w: 0 T = read
   p.deref; z: 0 Eq(u64, 5, 0) = w.h` is accepted (with `Eq(5, 1)` it is
   refused: `w.h` really has that type). The same from any twin of
   `Content(U)` with no write.
   **Decided**: a read of a cell, and `Val` of it, has the type its twin's
   content holds when it has a twin (the cell's type follows the writes,
   `lang.md` 2.10 and 4.6); without a twin, the declared type. A twin's
   content type is checked `same_layout` with the declared type, as now.

2. **Soundness: an out-of-bounds read is accepted.** `cells.rs:113`, the
   `Place::Index` arm, checks only that the index is a `Nat`: `read
   p.deref[7]` with `p: Ptr(Array(u64, 4))` is accepted.
   **Decided**: a place with an `Index(a, i)` step that runs (read,
   written, lent, or a twin key) needs `Lt(i, n)` of that array's length:
   a local of that type in scope, or both closed and decided. The
   elaborator already binds the proof (`places.rs` `owe_in_bounds`).

3. **Soundness: a read of an untwinned cell copies a `1` value.**
   `marks.rs:896` counts every `Read` as a mention that uses nothing up:
   `q = read p; u = free(p); q` with `p: Ptr(u64)` is accepted (a double
   free); `read m` of a writer copies it.
   **Decided**: `plan.md` 3.1, "How a `Read` counts in usage", as written:
   a read of a cell that has a twin is a runtime mention of its head; a
   read of a cell that has no twin (a local of scalar, record, `Ptr` or
   lend type) is a use of it at the class of its content.

4. **Soundness: `same_layout` calls a ghost field and a runtime field one
   layout.** `cells.rs:638` skips a field only when both are ghost:
   `write x = v` with `x: (a: 0 u64, b: u64)`, `v: (a: u64, b: u64)` is
   accepted. **Decided**: fields are compared after the erased ones are
   removed on each side (`lang.md` 4.6 "Layout", 5).

5. **Soundness: a twin under an index escapes the apartness check.**
   `check_twin_key` (`cells.rs:470`) and `Env::index_twins`
   (`value.rs:363`) look only at a key that is exactly `Index(..)`: twins
   `buf.deref[i].deref` then `buf.deref[j]` with no proof are accepted,
   and the first is found after the second.
   **Decided**: the rule of `c5.md` 3.1, "Twins of array cells", covers
   every key with an `Index(a, i)` step anywhere in it: it is checked
   against, and counted with, every twin whose key has an `Index(a, j)`
   step on the same array.

6. **Soundness risk: `Static` is one cell in the kernel.** `value.rs:458`,
   `same_cell(Static, Static) = true`, so a twin keyed at `Static` from
   one `Ref(T, Static)` is found by a read through another.
   **Decided**: `Static` names no cell and overlaps nothing: never the
   same cell as anything, and a twin keyed at a static place is refused.

7. **Stale twins through keys that spell a cell another way.** A newer
   twin keyed at a stuck `Place::Term`, at `Abstract(c)`, or at `Val(Cell
   r)` where `r`'s type is a lend only after `whnf` (`typing.rs:110`
   `push_noted` reads the type without `whnf`) does not hide an older
   twin of the cell it names. Also `cells.rs:623` treats as layout-
   relevant only parameters whose type is literally `Term::Sort`.
   **Decided**: keys are normalized before they are stored or looked up
   (a `Term` place that reduces, a lend note read after `whnf`); a twin
   keyed at a stuck `Term` place hides every older twin of each place
   its branches name, and of their extensions; `Abstract` places of two
   writers do not alias (the rule of lends at the call, `lang.md` 4.6,
   forbids it); a parameter whose type ends in a sort after its
   parameters (a family, `F: function (Nat) -> Type`) is
   layout-relevant.

8. **Wrong behaviour: false refusals.** `index_twins` does not stop at a
   newer twin of the whole array; the kernel resolves only `Val(Cell)`
   of a lend where the core resolves `Val` of any place that holds one.
   **Decided**: `index_twins` stops at a newer twin of the array or of a
   prefix of it; the kernel resolves `Val` of any place whose type is a
   lend (after `whnf`), by that type.

9. **A test that asserts a doubtful behaviour.** `tests/cells.rs`
   `a_newer_twin_of_a_prefix_hides_an_older_twin_of_a_cell_under_it`
   asserts that an older whole-array twin is still found after a newer
   twin of `buf[1]`, which is stale for cell 1.
   **Decided**, for the core and the kernel alike: a lookup of a place
   finds nothing (stuck) when a twin keyed at an extension of it is newer
   than the twin keyed at it; the test is turned around.

Found right: place conversion by cell only; the classes of `Array`,
`Ref`, `Mut`, `Ref(T, Static)`; `Mut` of `Static` refused; sizes; `Read`
reduces only on an exact twin that holds `.Init` at the same index; a
newer twin of a prefix hides an older one under it; index apartness for
direct index twins with a proof either way; array lengths by an `Eq` in
scope; a `Mut` binder at most once; a `Write` uses its value once; a read
through an erased pointer refused; MC2's `Place::Term` and
`Place::Static` in the core; the backend's not-built arms; no plan words
in code, tests or messages.
