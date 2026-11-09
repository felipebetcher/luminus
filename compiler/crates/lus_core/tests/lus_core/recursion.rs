//! `recursion`: structural calls and tail position (`lang.md` 2.8 and 2.14),
//! on terms built by hand with `lus_core::testing`.
//!
//! Every function here is written as the core holds it: a global whose value
//! is a `Fix`, whose body stands under the binders and then the function
//! itself, so in the body the function is index 0 and the last parameter is
//! index 1.

use lus_core::check::recursion::{Unproved, check_globals, check_term, fix_unproved, unproved};
use lus_core::check::{CheckCode, CheckError, Datum};
use lus_core::level::LevelGraph;
use lus_core::testing::{Arm, Prelude};
use lus_term::check::CheckInfo;
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Mark, Origin, TermId, TypeConId};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, FixKind, LetData, Term, Unfold, Written};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The code of each error, in order.
fn codes(errors: &[CheckError]) -> Vec<u16> {
    errors.iter().map(|error| error.code.number()).collect()
}

/// What an error shows under a key.
fn shown<'a>(error: &'a CheckError, key: &str) -> Option<&'a Datum> {
    error
        .data
        .iter()
        .find(|(name, _)| *name == key)
        .map(|(_, datum)| datum)
}

/// The one error of a definition, or a test that fails saying what came
/// instead.
fn only(errors: Vec<CheckError>) -> CheckError {
    match <[CheckError; 1]>::try_from(errors) {
        Ok([error]) => error,
        Err(errors) => panic!(
            "one error was expected and {} came: {errors:?}",
            errors.len()
        ),
    }
}

// ---- writing a function ------------------------------------------------------

/// A binder of type `Natural`.
fn nat(p: &mut Prelude, name: &str) -> Binder {
    let ty = p.nat_ty;
    p.b.binder(Mark::Many, name, ty)
}

/// `match n { zero => on_zero, successor(predecessor) => on_succ }`.
fn on_nat(p: &mut Prelude, scrutinee: TermId, on_zero: TermId, on_succ: TermId) -> TermId {
    let (type_con, zero, succ, motive) = (p.nat, p.zero, p.succ, p.nat_ty);
    p.b.match_on(
        scrutinee,
        type_con,
        motive,
        &[(zero, on_zero), (succ, on_succ)],
    )
}

/// `function name(binders) -> Natural { body }` as a global whose value is a
/// `Fix`. In `body` the scope is the binders and then the function.
fn define(p: &mut Prelude, name: &str, binders: &[Binder], body: TermId) -> GlobalId {
    let result = p.nat_ty;
    let ty = p.b.pi(binders, result);
    let value = p.b.fix(name, binders, result, body, Unfold::Transparent);
    p.b.define(name, ty, value)
}

/// The errors of a definition.
fn check(p: &mut Prelude, global: GlobalId) -> Vec<CheckError> {
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    ok(check_globals(
        &mut cx,
        &mut levels,
        &mut CheckInfo::default(),
        &[global],
    ))
}

/// The errors of a term that no global holds.
fn check_in(p: &mut Prelude, term: TermId) -> Vec<CheckError> {
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    ok(check_term(&mut cx, &mut levels, term))
}

// ---- terms that stand at a place of their own --------------------------------
//
// The builder gives every term the checker origin. These write the store
// by hand so that a test can say which term an error points at.

/// A call that stands at `origin`.
fn app_at(p: &mut Prelude, fun: TermId, args: &[TermId], origin: Origin) -> TermId {
    let range = p.b.store.add_terms(args);
    p.b.add_at(Term::App(fun, range), origin)
}

/// A binding that stands at `origin`.
fn let_at(p: &mut Prelude, text: &str, value: TermId, body: TermId, origin: Origin) -> TermId {
    let name = p.b.name(text);
    let ty = p.nat_ty;
    let id = p.b.store.add_let(LetData {
        name,
        ty,
        written: Written::None,
        value,
        body,
    });
    p.b.add_at(Term::Let(id), origin)
}

/// A lambda that stands at `origin`.
fn lam_at(p: &mut Prelude, binders: &[Binder], body: TermId, origin: Origin) -> TermId {
    let telescope = p.b.telescope(binders);
    p.b.add_at(Term::Lam(telescope, body), origin)
}

// ---- which argument decreases ------------------------------------------------

#[test]
fn a_function_may_recurse_on_its_second_parameter() {
    // `f(a, b) = match b { zero => a, successor(k) => f(a, k) }`: the first
    // parameter never decreases, so the choice rule takes the second.
    let mut p = Prelude::new(false);
    let a = nat(&mut p, "a");
    let b = nat(&mut p, "b");
    let scrutinee = p.b.var(1);
    let on_zero = p.b.var(2);
    let itself = p.b.var(1);
    let a_again = p.b.var(3);
    let k = p.b.var(0);
    let call = p.b.app(itself, &[a_again, k]);
    let body = on_nat(&mut p, scrutinee, on_zero, call);
    let f = define(&mut p, "f", &[a, b], body);
    assert_eq!(check(&mut p, f), Vec::new());
}

#[test]
fn a_call_on_the_parameter_itself_is_not_structural() {
    // `f(a) = f(a)`.
    let mut p = Prelude::new(false);
    let a = nat(&mut p, "a");
    let itself = p.b.var(0);
    let same = p.b.var(1);
    let call = p.b.app(itself, &[same]);
    let f = define(&mut p, "f", &[a], call);
    let error = only(check(&mut p, f));
    assert_eq!(error.code, CheckCode::NotStructural);
    assert_eq!(shown(&error, "call"), Some(&Datum::Term(call)));
    assert_eq!(shown(&error, "argument"), Some(&Datum::Term(same)));
    assert_eq!(error.notes, vec!["write a `fuel` or a `loop`"]);
}

#[test]
fn a_piece_that_went_through_a_constructor_is_not_a_piece() {
    // `f(a) = match a { zero => zero, successor(k) => f(successor(k)) }`.
    let mut p = Prelude::new(false);
    let a = nat(&mut p, "a");
    let scrutinee = p.b.var(1);
    let on_zero = p.b.ctor(p.zero);
    let itself = p.b.var(1);
    let k = p.b.var(0);
    let head = p.b.ctor(p.succ);
    let rebuilt = p.b.app(head, &[k]);
    let call = p.b.app(itself, &[rebuilt]);
    let body = on_nat(&mut p, scrutinee, on_zero, call);
    let f = define(&mut p, "f", &[a], body);
    let error = only(check(&mut p, f));
    assert_eq!(error.code, CheckCode::NotStructural);
    assert_eq!(shown(&error, "argument"), Some(&Datum::Term(rebuilt)));
}

/// `f(a) = match a { zero => zero,
///                   succ(k) => match k { zero => zero, succ(j) => f(passed) } }`,
/// where `passed` is the piece of a piece `j`, or the parameter `a`.
fn two_deep(structural: bool) -> (Prelude, GlobalId) {
    let mut p = Prelude::new(false);
    let a = nat(&mut p, "a");
    let scrutinee = p.b.var(1);
    let on_zero = p.b.ctor(p.zero);
    // In the branch `successor(k)` the scope is [a, f, k]; in `successor(j)` under it,
    // [a, f, k, j].
    let inner_scrutinee = p.b.var(0);
    let inner_zero = p.b.ctor(p.zero);
    let itself = p.b.var(2);
    let passed = if structural { p.b.var(0) } else { p.b.var(3) };
    let call = p.b.app(itself, &[passed]);
    let inner = on_nat(&mut p, inner_scrutinee, inner_zero, call);
    let body = on_nat(&mut p, scrutinee, on_zero, inner);
    let f = define(&mut p, "f", &[a], body);
    (p, f)
}

#[test]
fn a_piece_of_a_piece_is_a_piece() {
    let (mut p, f) = two_deep(true);
    assert_eq!(check(&mut p, f), Vec::new());
}

#[test]
fn the_parameter_under_two_matches_is_still_the_parameter() {
    let (mut p, f) = two_deep(false);
    assert_eq!(codes(&check(&mut p, f)), vec![5001]);
}

/// `f(a) = match a { zero => zero, successor(k) => { y = alias; f(y) } }`, where
/// `alias` is the piece `k` or the parameter `a`.
fn with_alias(of_the_piece: bool) -> (Prelude, GlobalId) {
    let mut p = Prelude::new(false);
    let a = nat(&mut p, "a");
    let scrutinee = p.b.var(1);
    let on_zero = p.b.ctor(p.zero);
    // In the branch the scope is [a, f, k]; under the binding, [a, f, k, y].
    let value = if of_the_piece { p.b.var(0) } else { p.b.var(2) };
    let itself = p.b.var(2);
    let y = p.b.var(0);
    let call = p.b.app(itself, &[y]);
    let ty = p.nat_ty;
    let bound = p.b.let_in("y", ty, value, call);
    let body = on_nat(&mut p, scrutinee, on_zero, bound);
    let f = define(&mut p, "f", &[a], body);
    (p, f)
}

#[test]
fn a_binding_of_a_piece_is_a_piece() {
    let (mut p, f) = with_alias(true);
    assert_eq!(check(&mut p, f), Vec::new());
}

#[test]
fn a_binding_of_the_parameter_is_not_a_piece() {
    let (mut p, f) = with_alias(false);
    assert_eq!(codes(&check(&mut p, f)), vec![5001]);
}

#[test]
fn a_catch_all_over_a_piece_names_a_piece() {
    // `f(a) = match a { zero => zero, successor(k) => match k { c => f(c) } }`. The
    // elaborator writes the name of a catch-all as a `Let` of the scrutinee.
    let mut p = Prelude::new(false);
    let (nat_con, zero, succ, ty) = (p.nat, p.zero, p.succ, p.nat_ty);
    let a = nat(&mut p, "a");
    // In the branch the scope is [a, f, k]; under the name of the catch-all,
    // [a, f, k, c].
    let inner_scrutinee = p.b.var(0);
    let value = p.b.var(0);
    let itself = p.b.var(2);
    let name = p.b.var(0);
    let call = p.b.app(itself, &[name]);
    let default = p.b.let_in("c", ty, value, call);
    let inner =
        p.b.match_full(inner_scrutinee, Some(nat_con), "s", ty, &[], Some(default));
    let scrutinee = p.b.var(1);
    let on_zero = p.b.ctor(zero);
    let body =
        p.b.match_on(scrutinee, nat_con, ty, &[(zero, on_zero), (succ, inner)]);
    let f = define(&mut p, "f", &[a], body);
    assert_eq!(check(&mut p, f), Vec::new());
}

#[test]
fn a_catch_all_over_the_parameter_names_the_parameter() {
    // `f(a) = match a { c => f(c) }`: a catch-all takes the value as it is.
    let mut p = Prelude::new(false);
    let (nat_con, ty) = (p.nat, p.nat_ty);
    let a = nat(&mut p, "a");
    // At the match the scope is [a, f]; under the name, [a, f, c].
    let scrutinee = p.b.var(1);
    let value = p.b.var(1);
    let itself = p.b.var(1);
    let name = p.b.var(0);
    let call = p.b.app(itself, &[name]);
    let default = p.b.let_in("c", ty, value, call);
    let body =
        p.b.match_full(scrutinee, Some(nat_con), "s", ty, &[], Some(default));
    let f = define(&mut p, "f", &[a], body);
    assert_eq!(codes(&check(&mut p, f)), vec![5001]);
}

/// `f(p: Pair(Natural, Natural)) = f(passed)`, where `passed` is the path `p.first`
/// or the record itself.
fn with_a_path(structural: bool) -> (Prelude, GlobalId) {
    let mut p = Prelude::new(false);
    let nat_ty = p.nat_ty;
    let pair = p.b.type_con(p.pair);
    let pair_ty = p.b.app(pair, &[nat_ty, nat_ty]);
    let param = p.b.binder(Mark::Many, "p", pair_ty);
    let itself = p.b.var(0);
    let base = p.b.var(1);
    let passed = if structural {
        p.b.proj(base, 0, "first")
    } else {
        base
    };
    let call = p.b.app(itself, &[passed]);
    let ty = p.b.pi(&[param], nat_ty);
    let value = p.b.fix("f", &[param], nat_ty, call, Unfold::Transparent);
    let f = p.b.define("f", ty, value);
    (p, f)
}

#[test]
fn a_field_of_a_record_parameter_is_a_piece() {
    // A path takes the parameter apart, so what it gives is a piece
    // (`lang.md` 2.8).
    let (mut p, f) = with_a_path(true);
    assert_eq!(check(&mut p, f), Vec::new());
}

#[test]
fn a_record_parameter_passed_whole_is_not_a_piece() {
    let (mut p, f) = with_a_path(false);
    assert_eq!(codes(&check(&mut p, f)), vec![5001]);
}

#[test]
fn two_parameters_in_lexicographic_order_pass() {
    // `f(a, b) = match a { zero => match b { zero => zero, successor(j) => f(a, j) },
    //                      succ(k) => f(k, b) }`.
    // Neither parameter goes down at every call, but `f(a, j)` keeps `a`
    // and passes a piece of `b`, and `f(k, b)` passes a piece of `a`: the
    // function recurses on `(a, b)` in lexicographic order (`lang.md` 2.8).
    let mut p = Prelude::new(false);
    let a = nat(&mut p, "a");
    let b = nat(&mut p, "b");
    let (nat_con, zero, succ, ty) = (p.nat, p.zero, p.succ, p.nat_ty);
    // The zero branch of `a` binds nothing: the scope is [a, b, f] still.
    let inner_scrutinee = p.b.var(1);
    let inner_zero = p.b.ctor(zero);
    // Under `successor(j)`: [a, b, f, j].
    let itself = p.b.var(1);
    let a_again = p.b.var(3);
    let j = p.b.var(0);
    let first = p.b.app(itself, &[a_again, j]);
    let on_zero = p.b.match_on(
        inner_scrutinee,
        nat_con,
        ty,
        &[(zero, inner_zero), (succ, first)],
    );
    // Under `successor(k)`: [a, b, f, k].
    let itself = p.b.var(1);
    let k = p.b.var(0);
    let b_again = p.b.var(2);
    let second = p.b.app(itself, &[k, b_again]);
    let scrutinee = p.b.var(2);
    let body =
        p.b.match_on(scrutinee, nat_con, ty, &[(zero, on_zero), (succ, second)]);
    let f = define(&mut p, "f", &[a, b], body);
    let _ = (first, second, b_again);
    assert_eq!(check(&mut p, f), Vec::new());
}

// ---- a cycle of globals ------------------------------------------------------

/// The body of one half of `even` and `odd`: a lambda that matches its
/// parameter and calls the other name on the piece `k`, or on the parameter.
fn parity_body(p: &mut Prelude, callee: GlobalId, structural: bool) -> TermId {
    // Under the lambda the scope is [n]; in the branch `successor(k)`, [n, k].
    let scrutinee = p.b.var(0);
    let on_zero = p.b.ctor(p.zero);
    let head = p.b.global(callee);
    let passed = if structural { p.b.var(0) } else { p.b.var(1) };
    let call = p.b.app(head, &[passed]);
    let inner = on_nat(p, scrutinee, on_zero, call);
    let n = nat(p, "n");
    p.b.lam(&[n], inner)
}

/// `even` and `odd`, two forward declarations that call each other.
fn parity(structural: bool) -> (Prelude, GlobalId, GlobalId) {
    let mut p = Prelude::new(false);
    let ty = p.nat_ty;
    let n = nat(&mut p, "n");
    let pi = p.b.pi(&[n], ty);
    let even =
        p.b.declare_global("even", pi, None, Unfold::Transparent, GlobalKind::Def);
    let n = nat(&mut p, "n");
    let pi = p.b.pi(&[n], ty);
    let odd =
        p.b.declare_global("odd", pi, None, Unfold::Transparent, GlobalKind::Def);
    let even_body = parity_body(&mut p, odd, structural);
    let odd_body = parity_body(&mut p, even, structural);
    assert!(p.b.signature.set_global_body(even, even_body).is_ok());
    assert!(p.b.signature.set_global_body(odd, odd_body).is_ok());
    (p, even, odd)
}

#[test]
fn a_cycle_of_two_globals_recurses_on_a_piece() {
    let (mut p, even, odd) = parity(true);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    assert_eq!(
        ok(check_globals(
            &mut cx,
            &mut LevelGraph::new(),
            &mut CheckInfo::default(),
            &[even, odd]
        )),
        Vec::new()
    );
}

#[test]
fn a_cycle_that_passes_the_parameter_on_is_refused() {
    let (mut p, even, odd) = parity(false);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let error = only(ok(check_globals(
        &mut cx,
        &mut LevelGraph::new(),
        &mut CheckInfo::default(),
        &[even, odd],
    )));
    assert_eq!(error.code, CheckCode::NotStructural);
}

// ---- the name is no value ----------------------------------------------------

#[test]
fn the_self_name_is_not_a_value() {
    // `f(a) = apply(f)`: the name stands where a value stands.
    let mut p = Prelude::new(false);
    let nat_ty = p.nat_ty;
    let a = nat(&mut p, "a");
    let taker_ty = p.b.pi(&[a], nat_ty);
    let taker_binder = p.b.binder(Mark::Many, "g", taker_ty);
    let taker_pi = p.b.pi(&[taker_binder], nat_ty);
    let taker = p.b.define("apply", taker_pi, nat_ty);
    let a = nat(&mut p, "a");
    let head = p.b.global(taker);
    let itself = p.b.var(0);
    let body = p.b.app(head, &[itself]);
    let f = define(&mut p, "f", &[a], body);
    let error = only(check(&mut p, f));
    assert_eq!(error.code, CheckCode::NotStructural);
    assert_eq!(shown(&error, "occurrence"), Some(&Datum::Term(itself)));
    assert_eq!(
        error.notes,
        vec!["the name of a function is not a value inside it"]
    );
}

#[test]
fn the_self_name_partly_applied_is_not_a_call() {
    // `f(a, b) = f(a)`: a call that leaves an argument out is the name as a
    // value again.
    let mut p = Prelude::new(false);
    let a = nat(&mut p, "a");
    let b = nat(&mut p, "b");
    let itself = p.b.var(0);
    let a_again = p.b.var(2);
    let call = p.b.app(itself, &[a_again]);
    let f = define(&mut p, "f", &[a, b], call);
    let error = only(check(&mut p, f));
    assert_eq!(error.code, CheckCode::NotStructural);
    assert_eq!(shown(&error, "call"), Some(&Datum::Term(call)));
    assert_eq!(
        error.notes,
        vec!["the name of a function is not a value inside it"]
    );
}

// ---- an inner function -------------------------------------------------------

/// `f(a) = match a { zero => zero,
///                   succ(k) => { function g(x) { f(passed) }; g(zero) } }`,
/// where `passed` is the piece `k` or the parameter `a`.
fn with_inner_function(structural: bool) -> (Prelude, GlobalId) {
    let mut p = Prelude::new(false);
    let ty = p.nat_ty;
    let a = nat(&mut p, "a");
    let scrutinee = p.b.var(1);
    let on_zero = p.b.ctor(p.zero);
    // In the branch the scope is [a, f, k]; in the body of `g`, [a, f, k, x, g].
    let outer = p.b.var(3);
    let passed = if structural { p.b.var(2) } else { p.b.var(4) };
    let inner_body = p.b.app(outer, &[passed]);
    let x = nat(&mut p, "x");
    let inner = p.b.fix("g", &[x], ty, inner_body, Unfold::Transparent);
    let zero = p.b.ctor(p.zero);
    let called = p.b.app(inner, &[zero]);
    let body = on_nat(&mut p, scrutinee, on_zero, called);
    let f = define(&mut p, "f", &[a], body);
    (p, f)
}

#[test]
fn an_inner_function_may_call_the_outer_name_on_a_piece() {
    let (mut p, f) = with_inner_function(true);
    assert_eq!(check(&mut p, f), Vec::new());
}

#[test]
fn an_inner_function_that_calls_the_outer_name_on_the_parameter_is_refused() {
    let (mut p, f) = with_inner_function(false);
    let error = only(check(&mut p, f));
    assert_eq!(error.code, CheckCode::NotStructural);
}

// ---- recursion on a measure --------------------------------------------------

/// `Accessible` as the prelude has it, cut down to one order: one constructor whose
/// field gives an `Accessible` for every `Natural` below (`lang.md` 2.8).
fn accessible(p: &mut Prelude) -> (TypeConId, TermId, CtorId) {
    let type_con = p.b.declare_type("Acc", &[], &[]);
    let ty = p.b.type_con(type_con);
    let y = nat(p, "y");
    let below_ty = p.b.pi(&[y], ty);
    let below = p.b.binder(Mark::Erased, "below", below_ty);
    let ctor = p.b.declare_ctor(type_con, "accessible", &[below], &[]);
    (type_con, ty, ctor)
}

/// `f(n, fuel) = match fuel { accessible(below) => f(n, passed) }`, where `passed` is
/// `below(n)`, the piece that comes out of the field, or `fuel` itself.
fn with_fuel(structural: bool) -> (Prelude, GlobalId) {
    let mut p = Prelude::new(false);
    let (acc, acc_ty, acc_of) = accessible(&mut p);
    let nat_ty = p.nat_ty;
    let n = nat(&mut p, "n");
    let fuel = p.b.binder(Mark::Erased, "fuel", acc_ty);
    // In the body the scope is [n, fuel, f]; in the branch, [n, fuel, f, below].
    let scrutinee = p.b.var(1);
    let itself = p.b.var(1);
    let n_again = p.b.var(3);
    let passed = if structural {
        let below = p.b.var(0);
        let argument = p.b.var(3);
        p.b.app(below, &[argument])
    } else {
        p.b.var(2)
    };
    let call = p.b.app(itself, &[n_again, passed]);
    let arms = [Arm {
        ctor: Some(acc_of),
        names: &["below"],
        body: call,
    }];
    let body =
        p.b.match_full(scrutinee, Some(acc), "s", nat_ty, &arms, None);
    let ty = p.b.pi(&[n, fuel], nat_ty);
    let value = p.b.fix("f", &[n, fuel], nat_ty, body, Unfold::Transparent);
    let f = p.b.define("f", ty, value);
    (p, f)
}

#[test]
fn a_function_recurses_on_the_piece_that_comes_out_of_its_fuel() {
    let (mut p, f) = with_fuel(true);
    assert_eq!(check(&mut p, f), Vec::new());
}

#[test]
fn a_function_that_passes_its_fuel_on_whole_is_refused() {
    let (mut p, f) = with_fuel(false);
    let error = only(check(&mut p, f));
    assert_eq!(error.code, CheckCode::NotStructural);
}

// ---- loops -------------------------------------------------------------------

/// `loop l(x) unbounded { body }`, applied to `zero` where it is written.
/// In `body` the scope is [x, l].
fn a_loop(p: &mut Prelude, body: TermId, unfold: Unfold) -> TermId {
    let ty = p.nat_ty;
    let x = nat(p, "x");
    let fix = p.b.fix_of_kind("l", FixKind::Loop, &[x], ty, body, unfold);
    let first = p.b.ctor(p.zero);
    p.b.app(fix, &[first])
}

#[test]
fn a_loop_may_be_called_in_every_tail_position() {
    // `loop l(x) { y = zero; match x { zero => l(y), successor(k) => l(k),
    //                                  other => l(other) } }`.
    let mut p = Prelude::new(false);
    let ty = p.nat_ty;
    let (nat_con, zero, succ) = (p.nat, p.zero, p.succ);
    // Under the binding the scope is [x, l, y].
    let itself = p.b.var(1);
    let y = p.b.var(0);
    let from_zero = p.b.app(itself, &[y]);
    // Under `successor(k)`: [x, l, y, k].
    let itself = p.b.var(2);
    let k = p.b.var(0);
    let from_succ = p.b.app(itself, &[k]);
    // The default stands under no binder: [x, l, y].
    let itself = p.b.var(1);
    let x_again = p.b.var(2);
    let from_default = p.b.app(itself, &[x_again]);
    let scrutinee = p.b.var(2);
    let arms = [
        Arm {
            ctor: Some(zero),
            names: &[],
            body: from_zero,
        },
        Arm {
            ctor: Some(succ),
            names: &["k"],
            body: from_succ,
        },
    ];
    let matched =
        p.b.match_full(scrutinee, Some(nat_con), "s", ty, &arms, Some(from_default));
    let value = p.b.ctor(zero);
    let body = p.b.let_in("y", ty, value, matched);
    let term = a_loop(&mut p, body, Unfold::Opaque);
    assert_eq!(check_in(&mut p, term), Vec::new());
}

#[test]
fn a_loop_called_under_an_argument_is_not_in_tail_position() {
    // `loop l(x) { successor(l(x)) }`: `successor` runs after the call.
    let mut p = Prelude::new(false);
    let itself = p.b.var(0);
    let x = p.b.var(1);
    let call = app_at(&mut p, itself, &[x], Origin(11));
    let head = p.b.ctor(p.succ);
    let body = app_at(&mut p, head, &[call], Origin(12));
    let term = a_loop(&mut p, body, Unfold::Opaque);
    let error = only(check_in(&mut p, term));
    assert_eq!(error.code, CheckCode::NotInTailPosition);
    assert_eq!(error.origin, Origin(11));
    assert_eq!(shown(&error, "call"), Some(&Datum::Term(call)));
    assert_eq!(error.related, vec![(Origin(12), "what runs after it")]);
}

#[test]
fn a_loop_called_before_a_later_statement_is_not_in_tail_position() {
    // `loop l(x) { l(x); zero; }`: the statement before the last one is a
    // binding with no name.
    let mut p = Prelude::new(false);
    let itself = p.b.var(0);
    let x = p.b.var(1);
    let call = app_at(&mut p, itself, &[x], Origin(21));
    let rest = p.b.ctor(p.zero);
    let body = let_at(&mut p, "_", call, rest, Origin(22));
    let term = a_loop(&mut p, body, Unfold::Opaque);
    let error = only(check_in(&mut p, term));
    assert_eq!(error.code, CheckCode::NotInTailPosition);
    assert_eq!(error.origin, Origin(21));
    assert_eq!(error.related, vec![(Origin(22), "what runs after it")]);
}

#[test]
fn a_loop_called_inside_a_lambda_is_not_in_tail_position() {
    // `loop l(x) { function (w) { l(x) } }`.
    let mut p = Prelude::new(false);
    // In the body of the lambda the scope is [x, l, w].
    let itself = p.b.var(1);
    let x = p.b.var(2);
    let call = app_at(&mut p, itself, &[x], Origin(31));
    let w = nat(&mut p, "w");
    let body = lam_at(&mut p, &[w], call, Origin(32));
    let term = a_loop(&mut p, body, Unfold::Opaque);
    let error = only(check_in(&mut p, term));
    assert_eq!(error.code, CheckCode::NotInTailPosition);
    assert_eq!(error.origin, Origin(31));
    assert_eq!(error.related, vec![(Origin(32), "what runs after it")]);
}

/// `loop l(x) { match x { zero => zero, successor(k) => loop m(z) { l(passed) } } }`,
/// with the inner loop the last thing of its branch, or bound to a name
/// first: `successor(k) => { y = loop m(z) { l(passed) }; y }`. `passed` is the
/// piece `k`, or the state `x` itself. Neither loop says `unbounded`, so the
/// jump owes the outer loop its decrease (`lang.md` 2.14).
fn nested_loops(bound: bool, structural: bool) -> (Prelude, TermId, TermId) {
    let mut p = Prelude::new(false);
    let ty = p.nat_ty;
    // In the branch `successor(k)` the scope is [x, l, k]; in the body of `m`
    // under it, [x, l, k, z, m].
    let outer = p.b.var(3);
    let passed = if structural { p.b.var(2) } else { p.b.var(4) };
    let call = app_at(&mut p, outer, &[passed], Origin(41));
    let z = nat(&mut p, "z");
    let inner =
        p.b.fix_of_kind("m", FixKind::Loop, &[z], ty, call, Unfold::Transparent);
    let first = p.b.ctor(p.zero);
    let entered = app_at(&mut p, inner, &[first], Origin(42));
    let on_succ = if bound {
        let y = p.b.var(0);
        p.b.let_in("y", ty, entered, y)
    } else {
        entered
    };
    let scrutinee = p.b.var(1);
    let on_zero = p.b.ctor(p.zero);
    let body = on_nat(&mut p, scrutinee, on_zero, on_succ);
    let term = a_loop(&mut p, body, Unfold::Transparent);
    (p, term, call)
}

#[test]
fn an_inner_loop_in_tail_position_may_jump_to_the_outer_one() {
    // The tail positions of the inner body are tail positions of the outer
    // one, so the call of `l` is a jump, and it passes a piece of `x`
    // (lang.md 2.8 and 2.14).
    let (mut p, term, _) = nested_loops(false, true);
    assert_eq!(check_in(&mut p, term), Vec::new());
}

#[test]
fn a_jump_to_the_outer_loop_owes_the_outer_decrease() {
    // The jump passes `x` itself: it is in tail position, and it is a call of
    // the outer loop that does not go down.
    let (mut p, term, call) = nested_loops(false, false);
    let error = only(check_in(&mut p, term));
    assert_eq!(error.code, CheckCode::NotStructural);
    assert_eq!(error.origin, Origin(41));
    assert_eq!(shown(&error, "call"), Some(&Datum::Term(call)));
    // What the elaborator reads to make a fuel: the outer loop.
    let (mut p, term, _) = nested_loops(false, false);
    let ty = p.nat_ty;
    let global = p.b.define("walk", ty, term);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let found = ok(unproved(&mut cx, &mut LevelGraph::new(), &[global]));
    assert_eq!(found.len(), 1, "{found:?}");
}

#[test]
fn an_inner_loop_bound_to_a_name_may_not_call_the_outer_one() {
    // Code after the inner loop waits for its value, so the call is no jump.
    let (mut p, term, call) = nested_loops(true, true);
    let error = only(check_in(&mut p, term));
    assert_eq!(error.code, CheckCode::NotInTailPosition);
    assert_eq!(error.origin, Origin(41));
    assert_eq!(shown(&error, "call"), Some(&Datum::Term(call)));
}

// ---- recursion in a default and in a declared type ---------------------------

/// `loop l(x) { l(x) }`, applied to `zero` where it is written: a loop that
/// never ends and does not say `unbounded`.
fn endless_loop(p: &mut Prelude) -> TermId {
    let itself = p.b.var(0);
    let x = p.b.var(1);
    let call = app_at(p, itself, &[x], Origin(51));
    a_loop(p, call, Unfold::Transparent)
}

/// `function (x: Natural, k: Natural = LOOP) -> Natural`, with the endless loop as the
/// default of `k`.
fn with_a_default(p: &mut Prelude) -> (TermId, Vec<Binder>) {
    let result = p.nat_ty;
    let x = nat(p, "x");
    let default = endless_loop(p);
    let k = nat(p, "k").with_default(lus_term::term::Default::Given(default));
    let binders = vec![x, k];
    let ty = p.b.pi(&binders, result);
    (ty, binders)
}

#[test]
fn a_loop_in_a_default_owes_its_end() {
    // `f = function (x: Natural, k: Natural = LOOP) -> Natural { x }`: the default is
    // what a call that leaves `k` out gets, and the checker may unfold it
    // (lang.md 2.3 and 2.8).
    let mut p = Prelude::new(false);
    let (ty, binders) = with_a_default(&mut p);
    let x = p.b.var(1);
    let value = p.b.lam(&binders, x);
    let f = p.b.define("f", ty, value);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    let error = only(ok(check_globals(
        &mut cx,
        &mut levels,
        &mut CheckInfo::default(),
        &[f],
    )));
    assert_eq!(error.code, CheckCode::NotStructural);
    assert_eq!(error.origin, Origin(51));
    let found = ok(unproved(&mut cx, &mut levels, &[f]));
    assert!(matches!(found.as_slice(), [Unproved::Fix(_)]), "{found:?}");
}

#[test]
fn a_loop_in_a_declared_type_owes_its_end() {
    // `external g: function (x: Natural, k: Natural = LOOP) -> Natural;`: a declaration has
    // no body, and its type is still read and unfolded (lang.md 2.2 and 2.8).
    let mut p = Prelude::new(false);
    let (ty, _) = with_a_default(&mut p);
    let g = p.b.declare("g", ty);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    let error = only(ok(check_globals(
        &mut cx,
        &mut levels,
        &mut CheckInfo::default(),
        &[g],
    )));
    assert_eq!(error.code, CheckCode::NotStructural);
    assert_eq!(error.origin, Origin(51));
    let found = ok(unproved(&mut cx, &mut levels, &[g]));
    assert!(matches!(found.as_slice(), [Unproved::Fix(_)]), "{found:?}");
}

#[test]
fn a_loop_in_the_type_and_the_body_of_one_function_is_checked_once() {
    // The parameters of a function stand in its type and in the `Lam` of its
    // body, with one default between them: one error, not two.
    let mut p = Prelude::new(false);
    let (ty, binders) = with_a_default(&mut p);
    let x = p.b.var(1);
    let value = p.b.lam(&binders, x);
    let f = p.b.define("f", ty, value);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let errors = ok(check_globals(
        &mut cx,
        &mut LevelGraph::new(),
        &mut CheckInfo::default(),
        &[f],
    ));
    assert_eq!(codes(&errors), vec![5001]);
}

#[test]
fn a_fix_read_alone_is_refused_when_its_calls_pass_no_piece() {
    // What the elaborator asks of an attempt that ran into a limit: each loop
    // it made, with nothing of the scope around it.
    let mut p = Prelude::new(false);
    let term = endless_loop(&mut p);
    let Some(Term::App(fix, _)) = p.b.store.term(term) else {
        panic!("a loop is its `Fix` applied to its first values");
    };
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    assert!(ok(fix_unproved(&mut cx, &mut levels, fix)));
    // A term that is no `Fix` is never refused.
    assert!(!ok(fix_unproved(&mut cx, &mut levels, term)));
    // A structural loop is not refused either.
    let mut p = Prelude::new(false);
    let scrutinee = p.b.var(1);
    let on_zero = p.b.ctor(p.zero);
    let itself = p.b.var(1);
    let k = p.b.var(0);
    let call = p.b.app(itself, &[k]);
    let body = on_nat(&mut p, scrutinee, on_zero, call);
    let term = a_loop(&mut p, body, Unfold::Transparent);
    let Some(Term::App(fix, _)) = p.b.store.term(term) else {
        panic!("a loop is its `Fix` applied to its first values");
    };
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    assert!(!ok(fix_unproved(&mut cx, &mut levels, fix)));
}

#[test]
fn a_call_in_a_lambda_says_to_label_the_function() {
    // `loop l(x) { function (w) { l(x) } }`: inside a lambda `self` is the
    // loop, and the note says how to reach the function around it.
    let mut p = Prelude::new(false);
    let itself = p.b.var(1);
    let x = p.b.var(2);
    let call = app_at(&mut p, itself, &[x], Origin(31));
    let w = nat(&mut p, "w");
    let body = lam_at(&mut p, &[w], call, Origin(32));
    let term = a_loop(&mut p, body, Unfold::Opaque);
    let error = only(check_in(&mut p, term));
    assert!(
        error.notes.iter().any(|note| note.contains("label")),
        "{error:?}"
    );
}

#[test]
fn a_function_that_is_not_structural_is_unproved() {
    // What the elaborator reads to make a fuel: the function, and nothing
    // for one that is structural.
    let (mut p, global) = two_deep(false);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let mut levels = LevelGraph::new();
    let found = ok(unproved(&mut cx, &mut levels, &[global]));
    // The value of the global is its `Fix`, which is what is not structural.
    assert!(matches!(found.as_slice(), [Unproved::Fix(_)]), "{found:?}");
    let (mut p, global) = two_deep(true);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    let found = ok(unproved(&mut cx, &mut levels, &[global]));
    assert_eq!(found, Vec::new());
}

#[test]
fn an_unbounded_loop_is_never_unproved_and_a_loop_that_says_nothing_is() {
    // `loop l(x) { l(x) }`: the call passes the state itself.
    for (unfold, expected) in [(Unfold::Opaque, 0), (Unfold::Transparent, 1)] {
        let mut p = Prelude::new(false);
        let itself = p.b.var(0);
        let x = p.b.var(1);
        let call = p.b.app(itself, &[x]);
        let term = a_loop(&mut p, call, unfold);
        let ty = p.nat_ty;
        let global = p.b.define("walk", ty, term);
        let region = lus_core::region::Region::new();
        let mut cx = p.b.take_cx(&region);
        let mut levels = LevelGraph::new();
        let found = ok(unproved(&mut cx, &mut levels, &[global]));
        assert_eq!(found.len(), expected, "{found:?}");
    }
}

#[test]
fn a_loop_name_that_is_not_called_is_not_a_value() {
    // `loop l(x) { l }`.
    let mut p = Prelude::new(false);
    let itself = p.b.var(0);
    let term = a_loop(&mut p, itself, Unfold::Opaque);
    let error = only(check_in(&mut p, term));
    assert_eq!(error.code, CheckCode::NotInTailPosition);
    assert_eq!(shown(&error, "occurrence"), Some(&Datum::Term(itself)));
    assert_eq!(
        error.notes,
        vec!["the name of a loop is not a value inside it"]
    );
}

/// `loop l(x, fuel) { match fuel { Accessible(below) => call } }`: a loop with a
/// fuel, written or made by the checker, which recurses on it like any other
/// function (`lang.md` 2.14).
fn a_loop_with_fuel(in_tail_position: bool) -> (Prelude, TermId) {
    let mut p = Prelude::new(false);
    let (acc, acc_ty, acc_of) = accessible(&mut p);
    let nat_ty = p.nat_ty;
    let x = nat(&mut p, "x");
    let fuel = p.b.binder(Mark::Erased, "fuel", acc_ty);
    // In the body the scope is [x, fuel, l]; in the branch, [x, fuel, l, below].
    let scrutinee = p.b.var(1);
    let itself = p.b.var(1);
    let x_again = p.b.var(3);
    let below = p.b.var(0);
    let argument = p.b.var(3);
    let smaller = p.b.app(below, &[argument]);
    let call = app_at(&mut p, itself, &[x_again, smaller], Origin(51));
    let branch = if in_tail_position {
        call
    } else {
        let head = p.b.ctor(p.succ);
        app_at(&mut p, head, &[call], Origin(52))
    };
    let arms = [Arm {
        ctor: Some(acc_of),
        names: &["below"],
        body: branch,
    }];
    let body =
        p.b.match_full(scrutinee, Some(acc), "s", nat_ty, &arms, None);
    let fix = p.b.fix_of_kind(
        "l",
        FixKind::Loop,
        &[x, fuel],
        nat_ty,
        body,
        Unfold::Transparent,
    );
    let first = p.b.ctor(p.zero);
    let start = p.b.ctor(acc_of);
    let term = p.b.app(fix, &[first, start]);
    (p, term)
}

#[test]
fn a_loop_with_fuel_recurses_on_it_and_calls_itself_in_tail_position() {
    let (mut p, term) = a_loop_with_fuel(true);
    assert_eq!(check_in(&mut p, term), Vec::new());
}

#[test]
fn a_loop_with_fuel_still_owes_the_tail_position() {
    let (mut p, term) = a_loop_with_fuel(false);
    let error = only(check_in(&mut p, term));
    assert_eq!(error.code, CheckCode::NotInTailPosition);
    assert_eq!(error.origin, Origin(51));
    assert_eq!(error.related, vec![(Origin(52), "what runs after it")]);
}

// ---- what the core refuses to read ------------------------------------------

#[test]
fn a_term_that_is_nested_too_deep_is_an_error_and_not_a_crash() {
    let mut p = Prelude::new(false);
    let mut term = p.b.ctor(p.zero);
    for _ in 0..12_000 {
        term = p.b.proj(term, 0, "first");
    }
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    assert_eq!(
        check_term(&mut cx, &mut LevelGraph::new(), term),
        Err(CoreError::TooDeep)
    );
}

#[test]
fn a_global_the_signature_does_not_hold_is_an_error_and_not_a_crash() {
    let mut p = Prelude::new(false);
    let region = lus_core::region::Region::new();
    let mut cx = p.b.take_cx(&region);
    assert_eq!(
        check_globals(
            &mut cx,
            &mut LevelGraph::new(),
            &mut CheckInfo::default(),
            &[GlobalId::new(99)]
        ),
        Err(CoreError::BadId)
    );
}

// ---- what a branch teaches ---------------------------------------------------

/// `Same(a: Natural)` with the index `b: Natural` and the one constructor
/// `same: Same(a, a)`, which is the shape that makes a branch say that two
/// numbers are one (`lang.md` 2.6).
fn same_type(p: &mut Prelude) -> (TypeConId, CtorId) {
    let nat_ty = p.nat_ty;
    let a = p.b.binder(Mark::Erased, "a", nat_ty);
    let b = p.b.binder(Mark::Erased, "b", nat_ty);
    let id = p.b.declare_type("Same", &[a], &[b]);
    // The result index of `same` is the parameter, which is index 0 there.
    let a_var = p.b.var(0);
    let ctor = p.b.declare_ctor(id, "same", &[], &[a_var]);
    (id, ctor)
}

/// The call `f(m, m, e)` as it stands under `[n, m, e, f, n1]`.
fn call_on_m(p: &mut Prelude) -> TermId {
    let itself = p.b.var(1);
    let first = p.b.var(3);
    let second = p.b.var(3);
    let third = p.b.var(2);
    p.b.app(itself, &[first, second, third])
}

/// `f(n, m, e: Same(successor(m), n))`, which calls itself on `m` inside the branch
/// where the equation says that `m` is the predecessor of `n`.
///
/// When `refines` is false the same call stands where nothing was said, so
/// nothing says it goes down.
fn a_call_on_what_a_branch_taught(refines: bool) -> (Prelude, GlobalId) {
    let mut p = Prelude::new(false);
    let (same, same_of) = same_type(&mut p);
    let nat_ty = p.nat_ty;
    let n = nat(&mut p, "n");
    let m = nat(&mut p, "m");
    // Under [n, m]: `m` is index 0 and `n` is index 1.
    let m_var = p.b.var(0);
    let succ_term = p.b.ctor(p.succ);
    let bound = p.b.app(succ_term, &[m_var]);
    let n_var = p.b.var(1);
    let same_ty = p.b.type_con(same);
    let witness = p.b.app(same_ty, &[bound, n_var]);
    let e = p.b.binder(Mark::Erased, "e", witness);
    let binders = [n, m, e];
    let pi = p.b.pi(&binders, nat_ty);

    let inner = call_on_m(&mut p);
    let scrutinee = p.b.var(2);
    let arms = [Arm {
        ctor: Some(same_of),
        names: &[],
        body: inner,
    }];
    let taught =
        p.b.match_full(scrutinee, Some(same), "w", nat_ty, &arms, None);
    let on_succ = match refines {
        true => taught,
        false => call_on_m(&mut p),
    };
    // Under [n, m, e, f]: `n` is index 3.
    let on_zero = p.b.ctor(p.zero);
    let scrutinee = p.b.var(3);
    let body = on_nat(&mut p, scrutinee, on_zero, on_succ);
    let value = p.b.fix("f", &binders, nat_ty, body, Unfold::Transparent);
    let global = p.b.define("f", pi, value);
    (p, global)
}

#[test]
fn a_call_on_a_variable_a_branch_made_a_piece_goes_down() {
    let (mut p, global) = a_call_on_what_a_branch_taught(true);
    assert_eq!(check(&mut p, global), Vec::new());
}

/// The same, with the call inside a local function that the branch holds:
/// `successor(k) => g(k)` goes down on the parameter of `g`, and the call of `f`
/// goes down on what the branch taught.
fn a_local_function_inside_what_a_branch_taught(structural: bool) -> (Prelude, GlobalId) {
    let mut p = Prelude::new(false);
    let (same, same_of) = same_type(&mut p);
    let nat_ty = p.nat_ty;
    let n = nat(&mut p, "n");
    let m = nat(&mut p, "m");
    // Under [n, m]: `m` is index 0 and `n` is index 1.
    let m_var = p.b.var(0);
    let succ_term = p.b.ctor(p.succ);
    let bound = p.b.app(succ_term, &[m_var]);
    let n_var = p.b.var(1);
    let same_ty = p.b.type_con(same);
    let witness = p.b.app(same_ty, &[bound, n_var]);
    let e = p.b.binder(Mark::Erased, "e", witness);
    let binders = [n, m, e];
    let pi = p.b.pi(&binders, nat_ty);

    // In the body of `g` the scope is [n, m, e, f, n1, k, g], and under the one
    // field of its own `successor` branch each of those is one further out.
    let inner_head = p.b.var(1);
    let piece = if structural { p.b.var(0) } else { p.b.var(6) };
    let on_succ = p.b.app(inner_head, &[piece]);
    let outer_head = p.b.var(3);
    let first = p.b.var(5);
    let second = p.b.var(5);
    let third = p.b.var(4);
    let on_zero = p.b.app(outer_head, &[first, second, third]);
    let scrutinee = p.b.var(1);
    let inner_body = on_nat(&mut p, scrutinee, on_zero, on_succ);
    let k = nat(&mut p, "k");
    let g = p.b.fix("g", &[k], nat_ty, inner_body, Unfold::Transparent);
    let start = p.b.ctor(p.zero);
    let called = p.b.app(g, &[start]);

    // Under [n, m, e, f, n1]: `e` is index 2.
    let scrutinee = p.b.var(2);
    let arms = [Arm {
        ctor: Some(same_of),
        names: &[],
        body: called,
    }];
    let taught =
        p.b.match_full(scrutinee, Some(same), "w", nat_ty, &arms, None);

    // Under [n, m, e, f]: `n` is index 3.
    let on_zero = p.b.ctor(p.zero);
    let scrutinee = p.b.var(3);
    let body = on_nat(&mut p, scrutinee, on_zero, taught);
    let value = p.b.fix("f", &binders, nat_ty, body, Unfold::Transparent);
    let global = p.b.define("f", pi, value);
    (p, global)
}

#[test]
fn a_local_function_inside_a_branch_is_checked_where_the_branch_stands() {
    // The local function calls the outer name on what the branch taught, and
    // itself on a piece of its own parameter. Both go down.
    let (mut p, global) = a_local_function_inside_what_a_branch_taught(true);
    assert_eq!(check(&mut p, global), Vec::new());
}

#[test]
fn a_local_function_that_calls_itself_on_its_parameter_is_refused_there_too() {
    let (mut p, global) = a_local_function_inside_what_a_branch_taught(false);
    let error = only(check(&mut p, global));
    assert_eq!(error.code, CheckCode::NotStructural);
}

#[test]
fn the_same_call_with_no_branch_to_teach_it_is_refused() {
    let (mut p, global) = a_call_on_what_a_branch_taught(false);
    let error = only(check(&mut p, global));
    assert_eq!(error.code, CheckCode::NotStructural);
}

// ---- a hole is no place a name stands ---------------------------------------

#[test]
fn the_name_of_a_loop_in_the_arguments_of_a_hole_is_no_occurrence() {
    // A hole is a goal applied to everything in scope, the loop's own name
    // included. Nothing of that is written in the source.
    let mut p = Prelude::new(false);
    let nat_ty = p.nat_ty;
    let x = nat(&mut p, "x");
    // Under [x, l]: the name is index 0 and `x` is index 1.
    let goal = p.b.ctor(p.zero);
    let hole = p.b.decided(goal);
    let itself = p.b.var(0);
    let carried = p.b.var(1);
    let proof = p.b.app(hole, &[itself, carried]);
    // Under the binding the name is index 1 and `x` is index 2.
    let head = p.b.var(1);
    let passed = p.b.var(2);
    let call = p.b.app(head, &[passed]);
    let body = p.b.let_in("proof", nat_ty, proof, call);
    let fix =
        p.b.fix_of_kind("l", FixKind::Loop, &[x], nat_ty, body, Unfold::Opaque);
    let first = p.b.ctor(p.zero);
    let term = p.b.app(fix, &[first]);
    assert_eq!(check_in(&mut p, term), Vec::new());
}

// ---- a loop with no state ----------------------------------------------------

#[test]
fn a_loop_with_no_state_is_the_fix_itself_and_its_name_is_a_call() {
    // `loop spin() unbounded { spin(); }` is the bare `Fix`, and the name
    // standing alone in its body is that loop called with no argument
    // (`lang.md` 2.14).
    let mut p = Prelude::new(false);
    let nat_ty = p.nat_ty;
    let body = p.b.var(0);
    let term =
        p.b.fix_of_kind("spin", FixKind::Loop, &[], nat_ty, body, Unfold::Opaque);
    assert_eq!(check_in(&mut p, term), Vec::new());
}

#[test]
fn a_loop_with_no_state_still_owes_the_tail_position() {
    let mut p = Prelude::new(false);
    let nat_ty = p.nat_ty;
    let itself = p.b.var(0);
    let succ_term = p.b.ctor(p.succ);
    let body = p.b.app(succ_term, &[itself]);
    let term =
        p.b.fix_of_kind("spin", FixKind::Loop, &[], nat_ty, body, Unfold::Opaque);
    let error = only(check_in(&mut p, term));
    assert_eq!(error.code, CheckCode::NotInTailPosition);
}

// ---- a branch that does not type ---------------------------------------------

#[test]
fn a_branch_that_does_not_type_teaches_nothing_to_the_ones_inside_it() {
    // The scrutinee of the outer `match` is a name the signature does not
    // hold, so its branch cannot be replayed. The field that branch binds is
    // on the ranks all the same, so a scope kept from before it would count
    // one variable where the ranks count another. The walk gives the scope up
    // instead, and the call on that field, which no `match` made a piece of
    // `n`, is refused.
    let mut p = Prelude::new(false);
    let n = nat(&mut p, "n");
    let nothing = p.b.global(GlobalId::new(u32::MAX));
    // Under the one field of the outer `successor` the function is index 1, `n` is
    // index 2 and the field is index 0; under the one field of the inner
    // `successor` each of those is one further out.
    let inner_scrutinee = p.b.var(2);
    let inner_zero = p.b.ctor(p.zero);
    let head = p.b.var(2);
    let carried = p.b.var(1);
    let call = p.b.app(head, &[carried]);
    let inner = on_nat(&mut p, inner_scrutinee, inner_zero, call);
    let outer_zero = p.b.ctor(p.zero);
    let body = on_nat(&mut p, nothing, outer_zero, inner);
    let bad = define(&mut p, "bad", &[n], body);
    let error = only(check(&mut p, bad));
    assert_eq!(error.code, CheckCode::NotStructural);
}
