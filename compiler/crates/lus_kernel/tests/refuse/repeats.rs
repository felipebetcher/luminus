//! A closed `replicate(n, e)` is kept as that call, `n` copies of `e`, and
//! its `n` cells are never made: `length` of it is `n`, and `content_at` of
//! it at a closed index is `e` below `n` and `.Uninit` from `n` on, each in
//! one step (`lang.md` 2.11).
//!
//! Each case is one definition:
//!
//! ```text
//! claim: Eq(<type>, <call>, <value>) = .Refl;
//! ```
//!
//! `replicate`, `length` and `content_at` are declared with no body, so no
//! unfolding can give the value: only the rule computes the call. The counts
//! are far past what a list of cells could hold, so a kernel that made the
//! cells would not end.

use lus_core::ids::{CtorId, GlobalId, Mark, TermId};
use lus_core::signature::GlobalKind;

use crate::cells::{Mem, RefusedIn};
use crate::fixture::Case;

/// A count no list of cells is as long as.
const LONG: u64 = 1 << 40;

/// The fixture with `length` and `content_at` declared as the prelude
/// declares them, with no body.
struct Repeats {
    m: Mem,
    replicate: GlobalId,
    length: GlobalId,
    content_at: GlobalId,
    init: CtorId,
    refl: CtorId,
}

impl Repeats {
    fn new() -> Repeats {
        let mut m = Mem::new();
        let builtins = *m.fx.b.signature.builtins();
        let (Some(replicate), Some(init), Some(eq)) =
            (builtins.replicate, builtins.init, builtins.eq)
        else {
            panic!("the fixture has replicate, Content and Eq");
        };
        let refl = match m.fx.b.signature.type_con(eq) {
            Some(decl) => match decl.ctors.as_slice() {
                [refl] => *refl,
                _ => panic!("Eq has one constructor"),
            },
            None => panic!("the fixture has Eq"),
        };

        // length: function (T: Type, items: List(T)) -> Nat
        let sort = m.fx.sort();
        let t = m.fx.b.implicit(Mark::Erased, "T", sort);
        let elem = m.fx.var(0);
        let items_ty = m.list_of(elem);
        let items = m.fx.many("items", items_ty);
        let nat = m.nat();
        let length_ty = m.fx.b.pi(&[t, items], nat);
        let length =
            m.fx.declare("length", length_ty, None, GlobalKind::Extern, false);

        // content_at: function (T: Type, c: List(Content(T)), i: Nat) -> Content(T)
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

        let builtins = m.fx.b.signature.builtins_mut();
        builtins.length = Some(length);
        builtins.content_at = Some(content_at);
        Repeats {
            m,
            replicate,
            length,
            content_at,
            init,
            refl,
        }
    }

    /// `.Init(7)`, a full cell of `u64`.
    fn seven(&mut self) -> TermId {
        let word = self.m.word();
        let seven = self.m.fx.u64_lit(7);
        self.m.fx.ctor_app(self.init, &[word, seven])
    }

    /// `[.Init(7); count]`, a list of contents of `u64`.
    fn sevens(&mut self, count: u64) -> TermId {
        let word = self.m.word();
        let cell = self.m.content_of(word);
        let count = self.m.fx.lit(count);
        let seven = self.seven();
        self.m.fx.call(self.replicate, &[cell, count, seven])
    }

    /// `content_at(u64, [.Init(7); count], index)`.
    fn content_at(&mut self, count: u64, index: u64) -> TermId {
        let word = self.m.word();
        let cells = self.sevens(count);
        let index = self.m.fx.lit(index);
        self.m.fx.call(self.content_at, &[word, cells, index])
    }

    /// `.Uninit`, an empty cell of `u64`.
    fn uninit(&mut self) -> TermId {
        let word = self.m.word();
        self.m.uninit_of(word)
    }

    /// `claim: Eq(ty, call, value) = .Refl`, the `.Refl` of `call`.
    fn claim(mut self, ty: TermId, call: TermId, value: TermId) -> Case {
        let claimed = self.m.fx.eq_of(ty, call, value);
        let refl = self.m.fx.ctor_app(self.refl, &[ty, call]);
        let refl = self.m.fx.here(refl);
        let claim = self.m.fx.define("claim", claimed, refl, true);
        self.m.case(claim)
    }
}

/// `claim: Eq(Nat, length([.Init(7); count]), claimed) = .Refl`.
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

/// `claim: Eq(Content(u64), content_at([.Init(7); count], index), value) =
/// .Refl`, with `value` the full cell or the empty one.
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
