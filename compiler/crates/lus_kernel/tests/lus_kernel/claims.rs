//! Claims and the observational equality (`lang.md` 1.3 rule 4, 1.5): two
//! values of a claim, or of a type that is all there is of its values, are
//! one; a function whose type ends in a claim never unfolds; `Eq` stands
//! for what the type of its two sides computes; eta for tuples and
//! records. Each rule has a program the kernel accepts by it, and one
//! beside it that the rule does not reach.

use lus_core::ids::{CtorId, GlobalId, TermId};
use lus_core::library::{Found, Known};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Term};
use lus_kernel::{Kernel, Why};

use crate::fixture::Fx;

/// `refl` of the fixture's `Eq`.
fn refl(fx: &Fx) -> CtorId {
    let eq = fx.b.signature.builtins().type_con(Known::PreludeEq);
    let decl = eq.and_then(|eq| fx.b.signature.type_con(eq));
    match decl.and_then(|decl| decl.ctors.first().copied()) {
        Some(refl) => refl,
        None => panic!("the fixture has Eq and refl"),
    }
}

/// `Refl(ty, value)`, at `HERE`: a proof of `Eq(ty, value, value)`.
fn refl_of(fx: &mut Fx, ty: TermId, value: TermId) -> TermId {
    let refl = refl(fx);
    let made = fx.ctor_app(refl, &[ty, value]);
    fx.here(made)
}

/// The kernel says yes to the program, or refuses `global` for `why`.
fn says(fx: Fx, global: GlobalId, accepted: bool, why: Why) {
    let info = fx.info();
    let case = fx.case(info, global);
    if accepted {
        case.accepted();
    } else {
        case.refused_for(why);
    }
}

/// `f: function (n: Nat, p: <second>) -> Nat`, declared, and `g = function
/// (n: Nat, p: <second>, q: <second>) -> Eq(Nat, f(n, p), f(n, q)) {
/// Refl(Nat, f(n, p)) }`. The proof checks where `p` and `q` are one by
/// the declared type of the binder of `f` they are given to.
fn argument_of(second: impl Fn(&mut Fx) -> TermId) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let ty = second(&mut fx);
    let p = fx.erased("p", ty);
    let nat = fx.nat_ty();
    let f_ty = fx.b.pi(&[n, p], nat);
    let f = fx.declare("f", f_ty, None, GlobalKind::Extern, true);
    // The binders of `g`: `p` under [n], `q` under [n, p], whose `<second>`
    // names `n` one further out.
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let ty = second(&mut fx);
    let p = fx.erased("p", ty);
    let ty = second(&mut fx);
    let ty = shift_one(&mut fx, ty);
    let q = fx.erased("q", ty);
    // Under [n, p, q].
    let (n_at, p_at, q_at) = (fx.var(2), fx.var(1), fx.var(0));
    let left = fx.call(f, &[n_at, p_at]);
    let n_at = fx.var(2);
    let right = fx.call(f, &[n_at, q_at]);
    let nat = fx.nat_ty();
    let result = fx.eq_of(nat, left, right);
    let (n_at, p_at) = (fx.var(2), fx.var(1));
    let value = fx.call(f, &[n_at, p_at]);
    let nat = fx.nat_ty();
    let body = refl_of(&mut fx, nat, value);
    let g_ty = fx.b.pi(&[n, p, q], result);
    let body = fx.b.lam(&[n, p, q], body);
    let g = fx.define("g", g_ty, body, true);
    (fx, g)
}

/// `ty` with every free variable one further out: what a type written under
/// [n] reads under [n, p].
fn shift_one(fx: &mut Fx, ty: TermId) -> TermId {
    crate::fixture::shift(&mut fx.b, ty, 1)
}

#[test]
fn two_proofs_given_to_a_binder_of_a_claim_are_one() {
    // `Eq(Nat, n, n)` is a claim.
    let (fx, g) = argument_of(|fx| {
        let (n, again) = (fx.var(0), fx.var(0));
        let nat = fx.nat_ty();
        fx.eq_of(nat, n, again)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn two_numbers_given_to_a_binder_of_data_are_two() {
    // `Nat` is no claim: `f(n, p)` and `f(n, q)` differ.
    let (fx, g) = argument_of(|fx| fx.nat_ty());
    says(fx, g, false, Why::Mismatch);
}

/// `Box: function (n: Nat) -> <sort>`, declared, a former of `<sort>`, and
/// `use` of a `Box(n)`: `g` proves `Eq(Nat, use(n, a), use(n, b))` by
/// `Refl`.
fn former_of(sort: SortClass) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let level = fx.b.level();
    let sort = fx.b.add(Term::Sort(level, sort));
    let box_ty = fx.b.pi(&[n], sort);
    let boxed = fx.declare("Box", box_ty, None, GlobalKind::Extern, true);
    // `use: function (n: Nat, t: 0 Box(n)) -> Nat`, then `g` over two
    // boxes of one `n`.
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_at = fx.var(0);
    let ty = fx.call(boxed, &[n_at]);
    let t = fx.erased("t", ty);
    let nat = fx.nat_ty();
    let use_ty = fx.b.pi(&[n, t], nat);
    let used = fx.declare("use", use_ty, None, GlobalKind::Extern, true);
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_at = fx.var(0);
    let ty = fx.call(boxed, &[n_at]);
    let a = fx.erased("a", ty);
    let n_at = fx.var(1);
    let ty = fx.call(boxed, &[n_at]);
    let b = fx.erased("b", ty);
    // Under [n, a, b].
    let (n_at, a_at) = (fx.var(2), fx.var(1));
    let left = fx.call(used, &[n_at, a_at]);
    let (n_at, b_at) = (fx.var(2), fx.var(0));
    let right = fx.call(used, &[n_at, b_at]);
    let nat = fx.nat_ty();
    let result = fx.eq_of(nat, left, right);
    let (n_at, a_at) = (fx.var(2), fx.var(1));
    let value = fx.call(used, &[n_at, a_at]);
    let nat = fx.nat_ty();
    let body = refl_of(&mut fx, nat, value);
    let g_ty = fx.b.pi(&[n, a, b], result);
    let body = fx.b.lam(&[n, a, b], body);
    let g = fx.define("g", g_ty, body, true);
    (fx, g)
}

#[test]
fn two_tokens_of_a_former_of_tracked_type_are_one() {
    let (fx, g) = former_of(SortClass::Tracked);
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn two_values_of_a_declared_former_of_data_are_two() {
    // `Name` and `Frozen` are such formers, as `Ref` and the integers are of
    // `* Type`: two names differ.
    let (fx, g) = former_of(SortClass::Zero);
    says(fx, g, false, Why::Mismatch);
}

#[test]
fn a_function_whose_type_ends_in_a_claim_is_a_lemma() {
    let mut fx = Fx::new();
    // `same = function (n: Nat) -> Eq(Nat, n, n) { Refl(Nat, n) }`.
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let (n_at, again) = (fx.var(0), fx.var(0));
    let nat = fx.nat_ty();
    let result = fx.eq_of(nat, n_at, again);
    let n_at = fx.var(0);
    let nat = fx.nat_ty();
    let body = refl_of(&mut fx, nat, n_at);
    let ty = fx.b.pi(&[n], result);
    let body = fx.b.lam(&[n], body);
    let same = fx.define("same", ty, body, true);
    // `twice = function (n: Nat) -> Nat { succ(n) }`.
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_at = fx.var(0);
    let body = fx.succ_of(n_at);
    let nat = fx.nat_ty();
    let ty = fx.b.pi(&[n], nat);
    let body = fx.b.lam(&[n], body);
    let twice = fx.define("twice", ty, body, true);
    let info = fx.info();
    let kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    assert!(kernel.is_lemma(same));
    assert!(!lus_kernel::eval::unfoldable(&kernel, same));
    assert!(!kernel.is_lemma(twice));
    assert!(lus_kernel::eval::unfoldable(&kernel, twice));
}

/// `g = function (<binders>) -> <result> { <body> }`, with `Empty` known to
/// the checker, as the table of `Eq` reads it.
fn proves(
    build: impl Fn(&mut Fx) -> (Vec<lus_core::term::Binder>, TermId, TermId),
) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let empty = fx.empty;
    fx.b.signature
        .builtins_mut()
        .set(Known::PreludeEmpty, Found::Type(empty));
    let (binders, result, body) = build(&mut fx);
    let ty = fx.b.pi(&binders, result);
    let body = fx.b.lam(&binders, body);
    let g = fx.define("g", ty, body, true);
    (fx, g)
}

#[test]
fn two_constructors_that_differ_are_not_equal() {
    // `function (e: Eq(Nat, 0, 1)) -> Empty { e }`.
    let (fx, g) = proves(|fx| {
        let nat = fx.nat_ty();
        let zero = fx.ctor(fx.zero);
        let zero_again = fx.ctor(fx.zero);
        let one = fx.succ_of(zero_again);
        let ty = fx.eq_of(nat, zero, one);
        let e = fx.erased("e", ty);
        let empty = fx.empty;
        let result = fx.b.type_con(empty);
        let at = fx.var(0);
        let body = fx.here(at);
        (vec![e], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn an_equality_of_one_constructor_is_the_tuple_of_its_fields() {
    // `function (m: Nat, n: Nat, e: Eq(Nat, succ(m), succ(n))) -> Eq(Nat, m,
    // n) { e.0 }`.
    let (fx, g) = proves(|fx| {
        let nat = fx.nat_ty();
        let m = fx.erased("m", nat);
        let nat = fx.nat_ty();
        let n = fx.erased("n", nat);
        let (m_at, n_at) = (fx.var(1), fx.var(0));
        let left = fx.succ_of(m_at);
        let right = fx.succ_of(n_at);
        let nat = fx.nat_ty();
        let ty = fx.eq_of(nat, left, right);
        let e = fx.erased("e", ty);
        let (m_at, n_at) = (fx.var(2), fx.var(1));
        let nat = fx.nat_ty();
        let result = fx.eq_of(nat, m_at, n_at);
        let e_at = fx.var(0);
        let name = fx.b.name("pred");
        let projected = fx.b.add(Term::Proj(e_at, 0, name));
        let body = fx.here(projected);
        (vec![m, n, e], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn an_equality_of_two_functions_is_their_equality_at_every_point() {
    // `function (f: function (x: Nat) -> Nat, h: function (x: Nat) -> Nat,
    // all: function (x: Nat) -> Eq(Nat, f(x), h(x))) -> Eq(<function>, f,
    // h) { all }`, and the proof called back at a point.
    let (fx, g) = proves(|fx| {
        let function = |fx: &mut Fx| {
            let nat = fx.nat_ty();
            let x = fx.erased("x", nat);
            let nat = fx.nat_ty();
            fx.b.pi(&[x], nat)
        };
        let ty = function(fx);
        let f = fx.erased("f", ty);
        let ty = function(fx);
        let h = fx.erased("h", ty);
        // Under [f, h, x].
        let nat = fx.nat_ty();
        let x = fx.erased("x", nat);
        let (f_at, h_at) = (fx.var(2), fx.var(1));
        let (x_at, x_again) = (fx.var(0), fx.var(0));
        let left = fx.b.app(f_at, &[x_at]);
        let right = fx.b.app(h_at, &[x_again]);
        let nat = fx.nat_ty();
        let point = fx.eq_of(nat, left, right);
        let all_ty = fx.b.pi(&[x], point);
        let all = fx.erased("all", all_ty);
        // Under [f, h, all].
        let ty = function(fx);
        let (f_at, h_at) = (fx.var(2), fx.var(1));
        let result = fx.eq_of(ty, f_at, h_at);
        let all_at = fx.var(0);
        let body = fx.here(all_at);
        (vec![f, h, all], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}

#[test]
fn an_equality_of_two_numbers_written_out_is_no_function() {
    // `function (e: Eq(Nat, 0, 0)) -> Empty { e }`: two equal constructors
    // with no field give the empty tuple, which is no `Empty`.
    let (fx, g) = proves(|fx| {
        let nat = fx.nat_ty();
        let zero = fx.ctor(fx.zero);
        let zero_again = fx.ctor(fx.zero);
        let ty = fx.eq_of(nat, zero, zero_again);
        let e = fx.erased("e", ty);
        let empty = fx.empty;
        let result = fx.b.type_con(empty);
        let at = fx.var(0);
        let body = fx.here(at);
        (vec![e], result, body)
    });
    says(fx, g, false, Why::Mismatch);
}

#[test]
fn two_values_of_a_type_of_one_constructor_with_no_field_are_one() {
    // `function (a: Unit, b: Unit) -> Eq(Unit, a, b) { Refl(Unit, a) }`.
    let (fx, g) = proves(|fx| {
        let unit = fx.b.signature.builtins().type_con(Known::PreludeUnit);
        let Some(unit) = unit else {
            panic!("the fixture has Unit");
        };
        let ty = fx.b.type_con(unit);
        let a = fx.erased("a", ty);
        let ty = fx.b.type_con(unit);
        let b = fx.erased("b", ty);
        let ty = fx.b.type_con(unit);
        let (a_at, b_at) = (fx.var(1), fx.var(0));
        let result = fx.eq_of(ty, a_at, b_at);
        let ty = fx.b.type_con(unit);
        let a_at = fx.var(1);
        let body = refl_of(fx, ty, a_at);
        (vec![a, b], result, body)
    });
    says(fx, g, true, Why::Mismatch);
}
