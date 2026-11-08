//! A closed `replicate(n, e)` is kept as that call, `n` copies of `e`, and
//! its `n` cells are never made: `length` of it is `n`, and `content_at` of
//! it at a closed index is `e` below `n` and `.Uninitialized` from `n` on, each in
//! one step (`lang.md` 2.11). A write at a closed index over one, and a
//! write over such a write, is kept as that call too: `length` of it is the
//! count, and `content_at` of it at a closed index is the last content
//! written there, or the copy where nothing was, and `.Uninitialized` from the
//! count on. `contents` of a repeat is the repeat of the copy as `.Initialized`.
//!
//! Each case is one definition:
//!
//! ```text
//! claim: Eq(<type>, <call>, <value>) = .Reflexivity;
//! ```
//!
//! `replicate`, `length`, `content_at`, `update` and `contents` are declared
//! with no body, so no unfolding can give the value: only the rule computes
//! the call. The counts
//! are far past what a list of cells could hold, so a kernel that made the
//! cells would not end.

use lus_term::ids::{CtorId, GlobalId, Mark, TermId};
use lus_term::library::Found;
use lus_term::library::Known;
use lus_term::signature::GlobalKind;

use super::cells::{Mem, RefusedIn};
use crate::fixture::Case;

/// A count no list of cells is as long as.
const LONG: u64 = 1 << 40;

/// The fixture with `length`, `content_at`, `update` and `contents`
/// declared as the prelude declares them, with no body.
struct Repeats {
    m: Mem,
    replicate: GlobalId,
    length: GlobalId,
    content_at: GlobalId,
    update: GlobalId,
    contents: GlobalId,
    init: CtorId,
    refl: CtorId,
}

impl Repeats {
    fn new() -> Repeats {
        let mut m = Mem::new();
        let builtins = *m.fx.b.signature.builtins();
        let (Some(replicate), Some(init), Some(eq)) = (
            builtins.global(Known::PreludeReplicate),
            builtins.ctor(Known::PreludeContentInitialized),
            builtins.type_con(Known::PreludeEqual),
        ) else {
            panic!("the fixture has replicate, Content and Equal");
        };
        let refl = match m.fx.b.signature.type_con(eq) {
            Some(decl) => match decl.ctors.as_slice() {
                [refl] => *refl,
                _ => panic!("Equal has one constructor"),
            },
            None => panic!("the fixture has Equal"),
        };

        // length: function (T: Type, items: List(T)) -> Natural
        let sort = m.fx.sort();
        let t = m.fx.b.implicit(Mark::Erased, "T", sort);
        let elem = m.fx.var(0);
        let items_ty = m.list_of(elem);
        let items = m.fx.many("items", items_ty);
        let nat = m.nat();
        let length_ty = m.fx.b.pi(&[t, items], nat);
        let length =
            m.fx.declare("length", length_ty, None, GlobalKind::Extern, false);

        // content_at: function (T: Type, c: List(Content(T)), i: Natural) -> Content(T)
        let sort = m.fx.sort();
        let t = m.fx.b.implicit(Mark::Erased, "T", sort);
        let elem = m.fx.var(0);
        let cell = m.content_of(elem);
        let cells_ty = m.list_of(cell);
        let cells = m.fx.many("c", cells_ty);
        let nat = m.nat();
        let index = m.fx.many("i", nat);
        let elem = m.fx.var(2);
        let result = m.content_of(elem);
        let content_at_ty = m.fx.b.pi(&[t, cells, index], result);
        let content_at =
            m.fx.declare("content_at", content_at_ty, None, GlobalKind::Extern, false);

        // update: function (T: Type, c: List(Content(T)), i: Natural, value: Content(T))
        //     -> List(Content(T))
        let sort = m.fx.sort();
        let t = m.fx.b.implicit(Mark::Erased, "T", sort);
        let elem = m.fx.var(0);
        let cell = m.content_of(elem);
        let cells_ty = m.list_of(cell);
        let cells = m.fx.many("c", cells_ty);
        let nat = m.nat();
        let index = m.fx.many("i", nat);
        let elem = m.fx.var(2);
        let value_ty = m.content_of(elem);
        let value = m.fx.many("value", value_ty);
        let elem = m.fx.var(3);
        let cell = m.content_of(elem);
        let result = m.list_of(cell);
        let update_ty = m.fx.b.pi(&[t, cells, index, value], result);
        let update =
            m.fx.declare("update", update_ty, None, GlobalKind::Extern, false);

        // contents: function (T: Type, items: List(T)) -> List(Content(T))
        let sort = m.fx.sort();
        let t = m.fx.b.implicit(Mark::Erased, "T", sort);
        let elem = m.fx.var(0);
        let items_ty = m.list_of(elem);
        let items = m.fx.many("items", items_ty);
        let elem = m.fx.var(1);
        let cell = m.content_of(elem);
        let result = m.list_of(cell);
        let contents_ty = m.fx.b.pi(&[t, items], result);
        let contents =
            m.fx.declare("contents", contents_ty, None, GlobalKind::Extern, false);

        let builtins = m.fx.b.signature.builtins_mut();
        builtins.set(Known::PreludeLength, Found::Global(length));
        builtins.set(Known::PreludeContentAt, Found::Global(content_at));
        builtins.set(Known::PreludeUpdate, Found::Global(update));
        builtins.set(Known::PreludeContents, Found::Global(contents));
        Repeats {
            m,
            replicate,
            length,
            content_at,
            update,
            contents,
            init,
            refl,
        }
    }

    /// `.Initialized(7)`, a full cell of `u64`.
    fn seven(&mut self) -> TermId {
        self.full(7)
    }

    /// `.Initialized(value)`, a full cell of `u64`.
    fn full(&mut self, value: u64) -> TermId {
        let word = self.m.word();
        let value = self.m.fx.u64_lit(value);
        self.m.fx.ctor_app(self.init, &[word, value])
    }

    /// `[.Initialized(7); count]` with each `(index, value)` of `writes` written
    /// over it in turn, `update(u64, cells, index, .Initialized(value))`: the last
    /// write is the outermost call.
    fn written(&mut self, count: u64, writes: &[(u64, u64)]) -> TermId {
        let mut cells = self.sevens(count);
        for &(index, value) in writes {
            let word = self.m.word();
            let index = self.m.fx.lit(index);
            let value = self.full(value);
            cells = self.m.fx.call(self.update, &[word, cells, index, value]);
        }
        cells
    }

    /// `List(Content(u64))`.
    fn cells_ty(&mut self) -> TermId {
        let word = self.m.word();
        let cell = self.m.content_of(word);
        self.m.list_of(cell)
    }

    /// `[.Initialized(7); count]`, a list of contents of `u64`.
    fn sevens(&mut self, count: u64) -> TermId {
        let word = self.m.word();
        let cell = self.m.content_of(word);
        let count = self.m.fx.lit(count);
        let seven = self.seven();
        self.m.fx.call(self.replicate, &[cell, count, seven])
    }

    /// `content_at(u64, [.Initialized(7); count], index)`.
    fn content_at(&mut self, count: u64, index: u64) -> TermId {
        let word = self.m.word();
        let cells = self.sevens(count);
        let index = self.m.fx.lit(index);
        self.m.fx.call(self.content_at, &[word, cells, index])
    }

    /// `.Uninitialized`, an empty cell of `u64`.
    fn uninit(&mut self) -> TermId {
        let word = self.m.word();
        self.m.uninit_of(word)
    }

    /// `claim: Equal(ty, call, value) = .Reflexivity`, the `.Reflexivity` of `call`.
    fn claim(mut self, ty: TermId, call: TermId, value: TermId) -> Case {
        let claimed = self.m.fx.eq_of(ty, call, value);
        let refl = self.m.fx.ctor_app(self.refl, &[ty, call]);
        let refl = self.m.fx.here(refl);
        let claim = self.m.fx.define("claim", claimed, refl, true);
        self.m.case(claim)
    }
}

/// `claim: Equal(Natural, length([.Initialized(7); count]), claimed) = .Reflexivity`.
fn length_case(count: u64, claimed: u64) -> Case {
    let mut r = Repeats::new();
    let word = r.m.word();
    let cell = r.m.content_of(word);
    let cells = r.sevens(count);
    let call = r.m.fx.call(r.length, &[cell, cells]);
    let nat = r.m.nat();
    let claimed = r.m.fx.lit(claimed);
    r.claim(nat, call, claimed)
}

#[test]
fn the_length_of_a_long_repeat_is_its_count() {
    length_case(LONG, LONG).accepted();
}

#[test]
fn a_long_repeat_is_not_one_cell_longer_than_its_count() {
    length_case(LONG, LONG + 1).refused_in(lus_kernel::Why::Mismatch);
}

/// `claim: Equal(Content(u64), content_at([.Initialized(7); count], index), value) =
/// .Reflexivity`, with `value` the full cell or the empty one.
fn content_case(count: u64, index: u64, full: bool) -> Case {
    let mut r = Repeats::new();
    let word = r.m.word();
    let ty = r.m.content_of(word);
    let call = r.content_at(count, index);
    let value = if full { r.seven() } else { r.uninit() };
    r.claim(ty, call, value)
}

#[test]
fn a_cell_of_a_long_repeat_below_its_count_is_the_copy() {
    content_case(LONG, 0, true).accepted();
    content_case(LONG, LONG - 1, true).accepted();
}

#[test]
fn a_cell_of_a_long_repeat_from_its_count_on_is_empty() {
    content_case(LONG, LONG, false).accepted();
    content_case(LONG, u64::MAX, false).accepted();
    content_case(0, 0, false).accepted();
}

#[test]
fn a_cell_of_a_long_repeat_at_its_count_is_not_the_copy() {
    content_case(LONG, LONG, true).refused_in(lus_kernel::Why::Mismatch);
}

#[test]
fn a_cell_of_a_long_repeat_below_its_count_is_not_empty() {
    content_case(LONG, LONG - 1, false).refused_in(lus_kernel::Why::Mismatch);
}

// ---- writes over a repeat --------------------------------------------------------

/// `claim: Equal(Content(u64), content_at(<writes over [.Initialized(7); count]>,
/// index), value) = .Reflexivity`, with `value` `.Initialized(claimed)`, or the empty cell
/// for `None`.
fn written_case(count: u64, writes: &[(u64, u64)], index: u64, claimed: Option<u64>) -> Case {
    let mut r = Repeats::new();
    let word = r.m.word();
    let ty = r.m.content_of(word);
    let cells = r.written(count, writes);
    let at = r.m.fx.lit(index);
    let call = r.m.fx.call(r.content_at, &[word, cells, at]);
    let value = match claimed {
        Some(claimed) => r.full(claimed),
        None => r.uninit(),
    };
    r.claim(ty, call, value)
}

#[test]
fn a_cell_written_over_a_long_repeat_is_what_was_written() {
    written_case(LONG, &[(LONG - 1, 3)], LONG - 1, Some(3)).accepted();
    written_case(LONG, &[(0, 3)], 0, Some(3)).accepted();
}

#[test]
fn a_cell_not_written_over_a_long_repeat_is_the_copy() {
    written_case(LONG, &[(LONG - 1, 3)], 0, Some(7)).accepted();
    written_case(LONG, &[(LONG - 1, 3)], LONG - 2, Some(7)).accepted();
}

#[test]
fn a_cell_of_a_write_over_a_long_repeat_from_its_count_on_is_empty() {
    written_case(LONG, &[(LONG - 1, 3)], LONG, None).accepted();
    // A write past the count changes nothing, as `update` of the prelude
    // does not.
    written_case(LONG, &[(LONG, 3)], LONG, None).accepted();
    written_case(LONG, &[(LONG, 3)], LONG, Some(3)).refused_in(lus_kernel::Why::Mismatch);
}

#[test]
fn the_last_of_two_writes_at_one_index_is_the_content() {
    let twice = [(LONG - 1, 3), (LONG - 1, 9)];
    written_case(LONG, &twice, LONG - 1, Some(9)).accepted();
    written_case(LONG, &twice, LONG - 1, Some(3)).refused_in(lus_kernel::Why::Mismatch);
    written_case(LONG, &twice, 5, Some(7)).accepted();
    written_case(LONG, &twice, LONG, None).accepted();
}

#[test]
fn two_writes_at_two_indices_each_keep_their_content() {
    let two = [(LONG - 1, 3), (5, 9)];
    written_case(LONG, &two, LONG - 1, Some(3)).accepted();
    written_case(LONG, &two, 5, Some(9)).accepted();
    written_case(LONG, &two, 6, Some(7)).accepted();
    written_case(LONG, &two, LONG, None).accepted();
    written_case(LONG, &two, 5, Some(3)).refused_in(lus_kernel::Why::Mismatch);
}

#[test]
fn a_cell_that_was_written_is_not_the_old_copy() {
    written_case(LONG, &[(LONG - 1, 3)], LONG - 1, Some(7)).refused_in(lus_kernel::Why::Mismatch);
    written_case(LONG, &[(4, 3), (5, 9)], 4, Some(7)).refused_in(lus_kernel::Why::Mismatch);
}

/// `claim: Equal(Natural, length(<writes over [.Initialized(7); count]>), claimed) =
/// .Reflexivity`.
fn written_length_case(count: u64, writes: &[(u64, u64)], claimed: u64) -> Case {
    let mut r = Repeats::new();
    let word = r.m.word();
    let cell = r.m.content_of(word);
    let cells = r.written(count, writes);
    let call = r.m.fx.call(r.length, &[cell, cells]);
    let nat = r.m.nat();
    let claimed = r.m.fx.lit(claimed);
    r.claim(nat, call, claimed)
}

#[test]
fn the_length_of_writes_over_a_long_repeat_is_its_count() {
    let writes = [(LONG - 1, 3), (5, 9), (LONG + 4, 1)];
    written_length_case(LONG, &writes, LONG).accepted();
    written_length_case(LONG, &writes[..1], LONG).accepted();
    written_length_case(LONG, &writes, LONG + 1).refused_in(lus_kernel::Why::Mismatch);
}

/// `claim: Equal(List(Content(u64)), <one>, <other>) = .Reflexivity`, each side
/// writes over `[.Initialized(7); count]`.
fn same_cells_case(count: u64, one: &[(u64, u64)], other: &[(u64, u64)]) -> Case {
    let mut r = Repeats::new();
    let ty = r.cells_ty();
    let left = r.written(count, one);
    let right = r.written(count, other);
    r.claim(ty, left, right)
}

#[test]
fn two_writes_over_long_repeats_are_equal_cell_by_cell_without_their_cells() {
    // Writes at two indices in either order, and a write of the copy itself,
    // leave the same cells.
    same_cells_case(LONG, &[(1, 3), (LONG - 1, 9)], &[(LONG - 1, 9), (1, 3)]).accepted();
    same_cells_case(LONG, &[(1, 3), (1, 9)], &[(1, 9)]).accepted();
    same_cells_case(LONG, &[(4, 7)], &[]).accepted();
    same_cells_case(LONG, &[(LONG, 3)], &[]).accepted();
    same_cells_case(LONG, &[(1, 3)], &[]).refused_in(lus_kernel::Why::Mismatch);
    same_cells_case(LONG, &[(1, 3), (1, 9)], &[(1, 3)]).refused_in(lus_kernel::Why::Mismatch);
}

#[test]
fn writes_over_every_cell_are_equal_whatever_the_copies_under_them() {
    // Every cell of a list of two is written, so the copies under the
    // writes are never read.
    let mut r = Repeats::new();
    let ty = r.cells_ty();
    let left = r.written(2, &[(0, 3), (1, 4)]);
    let word = r.m.word();
    let cell = r.m.content_of(word);
    let two = r.m.fx.lit(2);
    let eight = r.full(8);
    let mut right = r.m.fx.call(r.replicate, &[cell, two, eight]);
    for (index, value) in [(1, 4), (0, 3)] {
        let word = r.m.word();
        let index = r.m.fx.lit(index);
        let value = r.full(value);
        right = r.m.fx.call(r.update, &[word, right, index, value]);
    }
    r.claim(ty, left, right).accepted();
}

/// `claim: Equal(List(Content(u64)), contents(u64, [7; count]),
/// [.Initialized(copy); count]) = .Reflexivity`.
fn contents_case(count: u64, copy: u64) -> Case {
    let mut r = Repeats::new();
    let ty = r.cells_ty();
    let word = r.m.word();
    let n = r.m.fx.lit(count);
    let seven = r.m.fx.u64_lit(7);
    let items = r.m.fx.call(r.replicate, &[word, n, seven]);
    let word = r.m.word();
    let call = r.m.fx.call(r.contents, &[word, items]);
    let word = r.m.word();
    let cell = r.m.content_of(word);
    let n = r.m.fx.lit(count);
    let full = r.full(copy);
    let value = r.m.fx.call(r.replicate, &[cell, n, full]);
    r.claim(ty, call, value)
}

#[test]
fn the_contents_of_a_long_repeat_is_the_repeat_of_its_copy_full() {
    contents_case(LONG, 7).accepted();
    contents_case(0, 7).accepted();
    contents_case(LONG, 8).refused_in(lus_kernel::Why::Mismatch);
}
