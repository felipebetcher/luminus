//! `weaken`: a copy of a term that stands under more binders, on terms
//! built by hand with `lus_core::testing`.
//!
//! A term open over a scope is printed under lambdas that bind that scope,
//! so the names show which binder each variable reaches: before and after
//! the move, each variable has to reach the same binder.

use lus_core::error::CoreError;
use lus_core::eval::Cx;
use lus_core::ids::{CtorId, Lvl, Mark, TermId, TypeConId};
use lus_core::term::{Binder, Term};
use lus_core::testing::Builder;
use lus_core::weaken::weaken;

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// `Natural`, and `Box(n: Natural)`, a type with a parameter a binder's type can
/// name.
struct Fixture {
    b: Builder,
    nat: TypeConId,
    nat_ty: TermId,
    zero: CtorId,
    succ: CtorId,
    boxed: TypeConId,
}

impl Fixture {
    fn new() -> Fixture {
        let mut b = Builder::new();
        let nat = b.declare_type("Natural", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let pred = b.binder(Mark::Many, "predecessor", nat_ty);
        let succ = b.declare_ctor(nat, "successor", &[pred], &[]);
        let n = b.binder(Mark::Many, "n", nat_ty);
        let boxed = b.declare_type("Box", &[n], &[]);
        Fixture {
            b,
            nat,
            nat_ty,
            zero,
            succ,
            boxed,
        }
    }

    /// `Box(arg)`.
    fn boxed(&mut self, arg: TermId) -> TermId {
        let head = self.b.type_con(self.boxed);
        self.b.app(head, &[arg])
    }

    /// A binder of `Natural`.
    fn nat_binder(&mut self, name: &str) -> Binder {
        let ty = self.nat_ty;
        self.b.binder(Mark::Many, name, ty)
    }
}

/// `term`, open over `scope`, printed under a lambda that binds it.
fn closed(f: &Fixture, cx: &mut Cx, scope: &[Binder], term: TermId) -> String {
    let telescope = cx.store_mut().add_telescope(scope);
    let origin = ok(cx.store().origin(term).ok_or(CoreError::BadId));
    let lam = cx.store_mut().add(Term::Lam(telescope, term), origin);
    f.b.print_in(cx, lam)
}

/// What `term`, open over `scope`, prints as, and what it prints as once it
/// is moved under the binders of `more`, put after `scope`. The two have to
/// print the same body under the same names.
fn before_and_after(
    f: &Fixture,
    cx: &mut Cx,
    (scope, more): (&[Binder], &[Binder]),
    term: TermId,
) -> (String, String) {
    let by = u32::try_from(more.len()).unwrap_or(u32::MAX);
    let depth = Lvl(u32::try_from(scope.len()).unwrap_or(u32::MAX));
    let moved = ok(weaken(cx, term, depth, by));
    let before = closed(f, cx, scope, term);
    let whole: Vec<Binder> = scope.iter().chain(more).copied().collect();
    let after = closed(f, cx, &whole, moved);
    (before, after)
}

/// The body of a printed lambda: what stands after its parameter list.
fn body(printed: &str) -> &str {
    printed.split_once(") ").map_or(printed, |(_, body)| body)
}

#[test]
fn a_term_with_no_variable_of_the_outer_scope_comes_back_as_the_same_id() {
    let mut f = Fixture::new();
    // function (x: Natural) { succ(x) }: x is its own binder.
    let x = f.nat_binder("x");
    let succ = f.b.ctor(f.succ);
    let var = f.b.var(0);
    let call = f.b.app(succ, &[var]);
    let term = f.b.lam(&[x], call);
    let region = lus_core::region::Region::new();
    let mut cx = f.b.take_cx(&region);
    let count = cx.store().term_count();
    assert_eq!(weaken(&mut cx, term, Lvl(0), 3), Ok(term));
    assert_eq!(cx.store().term_count(), count);
}

#[test]
fn a_variable_below_the_cutoff_stays_and_one_at_it_moves() {
    let mut f = Fixture::new();
    // Under `m`: function (x: Natural) { succ(m); x }, as the tuple (m, x).
    let m = f.nat_binder("m");
    let x = f.nat_binder("x");
    let g = f.nat_binder("g");
    let outer = f.b.var(1);
    let own = f.b.var(0);
    let a = f.nat_binder("a");
    let bb = f.nat_binder("b");
    let pair_ty = f.b.tuple_ty(&[a, bb]);
    let pair = f.b.tuple(pair_ty, &[outer, own]);
    let term = f.b.lam(&[x], pair);
    let region = lus_core::region::Region::new();
    let mut cx = f.b.take_cx(&region);
    let (before, after) = before_and_after(&f, &mut cx, (&[m], &[g]), term);
    assert!(before.contains("(m, x)"), "{before}");
    assert_eq!(body(&before), body(&after), "{before}\n{after}");
}

#[test]
fn a_binder_type_under_a_telescope_reads_the_binders_before_it() {
    let mut f = Fixture::new();
    // Under `m`: function (x: Box(m), y: Box(x)) { y }.
    let m = f.nat_binder("m");
    let g = f.nat_binder("g");
    let outer = f.b.var(0);
    let x_ty = f.boxed(outer);
    let x = f.b.binder(Mark::Many, "x", x_ty);
    let first = f.b.var(0);
    let y_ty = f.boxed(first);
    let y = f.b.binder(Mark::Many, "y", y_ty);
    let own = f.b.var(0);
    let term = f.b.lam(&[x, y], own);
    let region = lus_core::region::Region::new();
    let mut cx = f.b.take_cx(&region);
    let (before, after) = before_and_after(&f, &mut cx, (&[m], &[g]), term);
    assert!(before.contains("x: Box(m), y: Box(x)"), "{before}");
    assert_eq!(body(&before), body(&after), "{before}\n{after}");
}

#[test]
fn a_branch_body_reads_its_fields_and_then_the_outer_scope() {
    let mut f = Fixture::new();
    // Under `k, n`: match n { zero => k, succ(pred) => succ(pred) }, and
    // `k` read from inside the branch that binds `predecessor`.
    let k = f.nat_binder("k");
    let n = f.nat_binder("n");
    let g = f.nat_binder("g");
    let h = f.nat_binder("h");
    let scrutinee = f.b.var(0);
    let k_outside = f.b.var(1);
    let succ = f.b.ctor(f.succ);
    let pred = f.b.var(0);
    let k_inside = f.b.var(2);
    let succ_pred = f.b.app(succ, &[pred]);
    let a = f.nat_binder("a");
    let bb = f.nat_binder("b");
    let pair_ty = f.b.tuple_ty(&[a, bb]);
    let pair = f.b.tuple(pair_ty, &[succ_pred, k_inside]);
    let zero = f.b.ctor(f.zero);
    let zero_pair = f.b.tuple(pair_ty, &[k_outside, zero]);
    let motive = pair_ty;
    let term = f.b.match_on(
        scrutinee,
        f.nat,
        motive,
        &[(f.zero, zero_pair), (f.succ, pair)],
    );
    let region = lus_core::region::Region::new();
    let mut cx = f.b.take_cx(&region);
    let (before, after) = before_and_after(&f, &mut cx, (&[k, n], &[g, h]), term);
    assert!(before.contains("(successor(predecessor), k)"), "{before}");
    assert!(before.contains("(k, zero)"), "{before}");
    assert_eq!(body(&before), body(&after), "{before}\n{after}");
}
