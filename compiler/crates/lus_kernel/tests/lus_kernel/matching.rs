//! Which constructors fit a `match` and the check of its branches under the
//! definitions the unification learns (`lang.md` 2.6), on core terms written
//! by hand.

use crate::fixture;
use fixture::{Fx, HERE, shift};
use lus_core::testing::Arm;
use lus_kernel::matching::{Fit, fits};
use lus_kernel::typing::{Context, Local, check_global};
use lus_kernel::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use lus_kernel::{Kernel, Refusal, Why};
use lus_term::ids::{CtorId, GlobalId, Lvl, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::{Side, Step};

/// What the kernel says of one global of the fixture.
fn verdict(fx: &Fx, global: GlobalId) -> Result<(), Refusal> {
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    check_global(&mut kernel, global)
}

fn accepted(fx: &Fx, global: GlobalId) {
    assert_eq!(verdict(fx, global), Ok(()));
}

fn refused(fx: &Fx, global: GlobalId, why: Why) {
    let found = verdict(fx, global);
    assert_eq!(
        found.map_err(|refusal| (refusal.origin, refusal.why)),
        Err((Origin(HERE), why))
    );
}

/// `Count = type Count(n: Natural) { at_zero: Count(zero); at_succ(k: Natural):
/// Count(succ(k)); };`
struct Count {
    ty: TypeConId,
    at_zero: CtorId,
    at_succ: CtorId,
}

fn count(fx: &mut Fx) -> Count {
    let nat = fx.nat_ty();
    let index = fx.erased("n", nat);
    let ty = fx.b.declare_type("Count", &[], &[index]);
    let zero = fx.ctor(fx.zero);
    let at_zero = fx.b.declare_ctor(ty, "at_zero", &[], &[zero]);
    let k = fx.erased("k", nat);
    let k_var = fx.var(0);
    let succ_k = fx.succ_of(k_var);
    let at_succ = fx.b.declare_ctor(ty, "at_succ", &[k], &[succ_k]);
    Count {
        ty,
        at_zero,
        at_succ,
    }
}

/// `Twice = type Twice(a: Natural, b: Natural) { twice(k: Natural): Twice(k, successor(k)); };`
fn twice(fx: &mut Fx) -> (TypeConId, CtorId) {
    let nat = fx.nat_ty();
    let a = fx.erased("a", nat);
    let b = fx.erased("b", nat);
    let ty = fx.b.declare_type("Twice", &[], &[a, b]);
    let k = fx.erased("k", nat);
    let k_first = fx.var(0);
    let k_second = fx.var(0);
    let succ_k = fx.succ_of(k_second);
    let ctor = fx.b.declare_ctor(ty, "twice", &[k], &[k_first, succ_k]);
    (ty, ctor)
}

/// A context of `n` variables of type `Natural`.
fn nats(fx: &Fx, n: u32) -> Context {
    let nat = Value::new(ValueKind::type_con(fx.nat, Vec::new().into()));
    let mut cx = Context::new();
    for _ in 0..n {
        cx = cx.push(Local {
            ty: nat.clone(),
            definition: None,
        });
    }
    cx
}

/// What the replay of `trace` says of `ctor` against a scrutinee of type
/// `ty` in `cx`.
fn fit(fx: &Fx, cx: &Context, ty: &Value, ctor: CtorId, trace: &[Step]) -> Fit {
    match replayed(fx, cx, ty, ctor, trace) {
        Ok(fit) => fit,
        Err(refusal) => panic!("the replay refused with {refusal:?}"),
    }
}

fn replayed(
    fx: &Fx,
    cx: &Context,
    ty: &Value,
    ctor: CtorId,
    trace: &[Step],
) -> Result<Fit, Refusal> {
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    fits(&mut kernel, cx, ty, ctor, trace)
}

fn nat_value(n: u32) -> Value {
    Value::new(ValueKind::Nat(n.into()))
}

fn succ_value(fx: &Fx, of: Value) -> Value {
    Value::new(ValueKind::ctor(fx.succ, vec![of].into()))
}

// ---- which constructors fit -------------------------------------------------------

#[test]
fn zero_does_not_fit_succ_and_succ_fits_succ_with_its_field_bound() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    // Under [n]: the scrutinee has the type `Count(successor(n))`.
    let cx = nats(&fx, 1);
    let ty = Value::new(ValueKind::type_con(
        count.ty,
        vec![succ_value(&fx, Value::var(Lvl(0)))].into(),
    ));
    assert!(matches!(
        fit(&fx, &cx, &ty, count.at_zero, &[Step::Clash(0)]),
        Fit::NoFit
    ));
    // `successor(k)` against `successor(n)`: the field `k`, at the level after the
    // context, is `n`.
    let trace = [Step::Inject(0), Step::Solve(1, Side::Right)];
    match fit(&fx, &cx, &ty, count.at_succ, &trace) {
        Fit::Fits(bindings) => {
            let read: Vec<(Lvl, Option<Lvl>)> = bindings
                .iter()
                .map(|(lvl, value)| match value.kind() {
                    ValueKind::Var(bound, spine) if spine.is_empty() => (*lvl, Some(*bound)),
                    _ => (*lvl, None),
                })
                .collect();
            assert_eq!(read, vec![(Lvl(1), Some(Lvl(0)))]);
        }
        Fit::NoFit => panic!("successor(k) fits successor(n)"),
    }
}

#[test]
fn a_literal_counts_as_zero_or_succ() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let cx = Context::new();
    let three = Value::new(ValueKind::type_con(count.ty, vec![nat_value(3)].into()));
    let clash = [Step::Clash(0)];
    let solve = [Step::Inject(0), Step::Solve(1, Side::Right)];
    assert!(matches!(
        fit(&fx, &cx, &three, count.at_zero, &clash),
        Fit::NoFit
    ));
    assert!(matches!(
        fit(&fx, &cx, &three, count.at_succ, &solve),
        Fit::Fits(_)
    ));
    let zero = Value::new(ValueKind::type_con(count.ty, vec![nat_value(0)].into()));
    let same = [Step::Delete(0)];
    assert!(matches!(
        fit(&fx, &cx, &zero, count.at_zero, &same),
        Fit::Fits(_)
    ));
    assert!(matches!(
        fit(&fx, &cx, &zero, count.at_succ, &clash),
        Fit::NoFit
    ));
}

#[test]
fn a_variable_index_fits_every_constructor() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let cx = nats(&fx, 1);
    let ty = Value::new(ValueKind::type_con(
        count.ty,
        vec![Value::var(Lvl(0))].into(),
    ));
    for ctor in [count.at_zero, count.at_succ] {
        match fit(&fx, &cx, &ty, ctor, &[Step::Solve(0, Side::Left)]) {
            // The variable of the context is what the unification binds.
            Fit::Fits(bindings) => {
                assert_eq!(bindings.first().map(|(lvl, _)| *lvl), Some(Lvl(0)));
            }
            Fit::NoFit => panic!("a variable index fits every constructor"),
        }
    }
}

#[test]
fn a_variable_against_a_term_that_holds_it_under_a_constructor_does_not_fit() {
    let mut fx = Fx::new();
    let (ty, ctor) = twice(&mut fx);
    // `Twice(x, x)` against `Twice(k, successor(k))`: `k := x`, then `x = successor(x)`.
    let cx = nats(&fx, 1);
    let x = Value::var(Lvl(0));
    let same = Value::new(ValueKind::type_con(ty, vec![x.clone(), x.clone()].into()));
    let cycle = [Step::Solve(0, Side::Right), Step::Cycle(1, Side::Left)];
    assert!(matches!(fit(&fx, &cx, &same, ctor, &cycle), Fit::NoFit));
    // `Twice(x, successor(x))` fits.
    let next = Value::new(ValueKind::type_con(
        ty,
        vec![x.clone(), succ_value(&fx, x)].into(),
    ));
    let fits_trace = [Step::Solve(0, Side::Right), Step::Delete(1)];
    assert!(matches!(
        fit(&fx, &cx, &next, ctor, &fits_trace),
        Fit::Fits(_)
    ));
    // A trace that says the first equation clashes does not hold.
    assert!(matches!(
        replayed(&fx, &cx, &next, ctor, &[Step::Clash(0)]).map_err(|refusal| refusal.why),
        Err(Why::Coverage(found)) if found == ctor
    ));
}

#[test]
fn an_equation_no_rule_decides_is_left_open_and_fits() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let cx = nats(&fx, 1);
    // `Count(f(n))` for a variable `f` applied: neither a variable nor a
    // constructor, so both constructors are kept.
    let applied = Value::new(ValueKind::Var(
        Lvl(0),
        vec![Elim::App(vec![nat_value(1)].into())].into(),
    ));
    let ty = Value::new(ValueKind::type_con(count.ty, vec![applied].into()));
    for ctor in [count.at_zero, count.at_succ] {
        match fit(&fx, &cx, &ty, ctor, &[]) {
            Fit::Fits(bindings) => assert!(bindings.is_empty()),
            Fit::NoFit => panic!("an open equation keeps the constructor"),
        }
        // No rule fits it, so a step that names it does not hold.
        assert!(replayed(&fx, &cx, &ty, ctor, &[Step::Clash(0)]).is_err());
    }
}

/// `Count(successor(f(function (x: Natural) { body })))` under [f], where the function
/// was written under `f` and the field `k` of `at_succ`, so it holds both.
/// `body` is under them and then `x`.
fn count_of_applied_function(fx: &mut Fx, count: &Count, body: u32) -> Value {
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let telescope = fx.b.telescope(&[x]);
    let term = fx.var(body);
    let held = Env::new().push(Value::var(Lvl(0))).push(Value::var(Lvl(1)));
    let function = Value::new(ValueKind::Lam(
        Telescope::of_term(held.clone(), telescope),
        Closure::Term { env: held, term },
    ));
    let applied = Value::new(ValueKind::Var(
        Lvl(0),
        vec![Elim::App(vec![function].into())].into(),
    ));
    Value::new(ValueKind::type_con(
        count.ty,
        vec![succ_value(fx, applied)].into(),
    ))
}

#[test]
fn a_variable_a_function_holds_and_does_not_read_is_solved() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let cx = nats(&fx, 1);
    // `function (x: Natural) { x }` mentions no variable, whatever was in scope
    // where it was written: `k := f(function (x: Natural) { x })`.
    let ty = count_of_applied_function(&mut fx, &count, 0);
    let trace = [Step::Inject(0), Step::Solve(1, Side::Right)];
    match fit(&fx, &cx, &ty, count.at_succ, &trace) {
        Fit::Fits(bindings) => {
            let bound: Vec<Lvl> = bindings.iter().map(|(lvl, _)| *lvl).collect();
            assert_eq!(bound, vec![Lvl(1)]);
        }
        Fit::NoFit => panic!("the equation is solved"),
    }
}

#[test]
fn a_variable_a_function_reads_is_not_solved() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let cx = nats(&fx, 1);
    // `function (x: Natural) { k }` mentions `k`, so `k` against the call of `f`
    // on it is an equation no rule decides.
    let ty = count_of_applied_function(&mut fx, &count, 1);
    match fit(&fx, &cx, &ty, count.at_succ, &[Step::Inject(0)]) {
        Fit::Fits(bindings) => assert!(bindings.is_empty()),
        Fit::NoFit => panic!("an open equation keeps the constructor"),
    }
    // The variable is read by the function, so it is not solved.
    let solved = [Step::Inject(0), Step::Solve(1, Side::Right)];
    assert!(replayed(&fx, &cx, &ty, count.at_succ, &solved).is_err());
}

// ---- the branches of a match on a vector --------------------------------------------

/// `ArrayList = type ArrayList(T: Type, n: Natural) { nil: ArrayList(T, zero); cons(m: Natural, * head:
/// T, * tail: ArrayList(T, m)): ArrayList(T, succ(m)); };`
struct Vector {
    ty: TypeConId,
    nil: CtorId,
    cons: CtorId,
}

fn vector(fx: &mut Fx) -> Vector {
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let ty = fx.b.declare_type("ArrayList", &[t], &[n]);
    let zero = fx.ctor(fx.zero);
    let nil = fx.b.declare_ctor(ty, "nil", &[], &[zero]);
    // The fields stand under [T]: `m` under [T], `head` under [T, m], `tail`
    // under [T, m, head].
    let nat = fx.nat_ty();
    let m = fx.erased("m", nat);
    let t_in_head = fx.var(1);
    let head = fx.many("head", t_in_head);
    let t_in_tail = fx.var(2);
    let m_in_tail = fx.var(1);
    let tail_ty = fx.type_app(ty, &[t_in_tail, m_in_tail]);
    let tail = fx.many("tail", tail_ty);
    // The result index stands under [T, m, head, tail].
    let m_in_result = fx.var(2);
    let succ_m = fx.succ_of(m_in_result);
    let cons = fx.b.declare_ctor(ty, "cons", &[m, head, tail], &[succ_m]);
    Vector { ty, nil, cons }
}

/// `function (T: Type, n: Natural, free v: ArrayList(T, successor(n))) -> ArrayList(T, n)`, whose body
/// matches `v` and gives the tail of a `cons`, with a `nil` branch when
/// `with_nil` asks for one.
fn tail(with_nil: bool) -> (Fx, GlobalId, CtorId) {
    let mut fx = Fx::new();
    let vec = vector(&mut fx);
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    // `v` stands under [T, n].
    let t_in_v = fx.var(1);
    let n_in_v = fx.var(0);
    let succ_n = fx.succ_of(n_in_v);
    let v_ty = fx.type_app(vec.ty, &[t_in_v, succ_n]);
    let v = fx.many("v", v_ty);
    // The result stands under [T, n, v].
    let t_in_result = fx.var(2);
    let n_in_result = fx.var(1);
    let result = fx.type_app(vec.ty, &[t_in_result, n_in_result]);
    let ty = fx.b.pi(&[t, n, v], result);
    // The motive stands under [T, n, v, scrutinee].
    let t_in_motive = fx.var(3);
    let n_in_motive = fx.var(2);
    let motive = fx.type_app(vec.ty, &[t_in_motive, n_in_motive]);
    let mut arms = Vec::new();
    if with_nil {
        // Under [T, n, v]: there is nothing of the right type to give.
        let body = fx.var(0);
        arms.push((vec.nil, body));
    }
    // Under [T, n, v, m, head, tail]: `tail` has `ArrayList(T, m)`, and `m` is `n`.
    let body = fx.var(0);
    arms.push((vec.cons, body));
    let scrutinee = fx.var(0);
    let matched = fx.b.match_on(scrutinee, vec.ty, motive, &arms);
    let v_ty_there = shift(&mut fx.b, v_ty, 1);
    let matched = fx.with_eq(matched, v_ty_there);
    let matched = fx.here(matched);
    let value = fx.b.lam(&[t, n, v], matched);
    let global = fx.define("tail", ty, value, false);
    (fx, global, vec.nil)
}

#[test]
fn a_branch_for_nil_on_a_vector_of_a_successor_length_is_refused() {
    let (fx, global, nil) = tail(true);
    refused(&fx, global, Why::Coverage(nil));
}

#[test]
fn a_match_on_a_vector_of_a_successor_length_takes_cons_alone() {
    // The tail has the type `ArrayList(T, n)` only because the unification defined
    // the field `m` as `n`.
    let (fx, global, _) = tail(false);
    accepted(&fx, global);
}

// ---- branches under refinement ------------------------------------------------------

/// `function (n: Natural, * c: Count(n)) -> Count(n) { match c { at_zero =>
/// at_zero, at_succ(k) => .. } }`. In the `at_zero` branch `n` is `zero`, so
/// `at_zero` has the type the motive asks for; in the `at_succ` branch `n` is
/// `successor(k)`, and the body is `at_succ(k)`, or `at_zero` when `wrong`.
fn rebuild(wrong: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_in_c = fx.var(0);
    let c_ty = fx.type_app(count.ty, &[n_in_c]);
    let c = fx.many("c", c_ty);
    let n_in_result = fx.var(1);
    let result = fx.type_app(count.ty, &[n_in_result]);
    let ty = fx.b.pi(&[n, c], result);
    // The motive stands under [n, c, scrutinee]; it names `n`, not the
    // scrutinee.
    let n_in_motive = fx.var(2);
    let motive = fx.type_app(count.ty, &[n_in_motive]);
    let zero_body = fx.ctor(count.at_zero);
    // Under [n, c, k].
    let succ_body = if wrong {
        fx.ctor(count.at_zero)
    } else {
        let k = fx.var(0);
        fx.ctor_app(count.at_succ, &[k])
    };
    let succ_body = fx.here(succ_body);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(
        scrutinee,
        count.ty,
        motive,
        &[(count.at_zero, zero_body), (count.at_succ, succ_body)],
    );
    let c_ty_there = shift(&mut fx.b, c_ty, 1);
    let body = fx.with_eq(body, c_ty_there);
    let value = fx.b.lam(&[n, c], body);
    let global = fx.define("rebuild", ty, value, false);
    (fx, global)
}

#[test]
fn a_branch_is_checked_with_the_index_of_the_context_defined() {
    let (fx, global) = rebuild(false);
    accepted(&fx, global);
}

#[test]
fn a_branch_body_of_the_wrong_type_under_refinement_is_refused() {
    let (fx, global) = rebuild(true);
    refused(&fx, global, Why::Mismatch);
}

/// `function (n: Natural, free c: Count(n)) -> Natural`, whose `match c` has the
/// branches `arms` names and a catch-all when `default` asks for one. Every
/// body is `zero`.
fn on_count(arms: &[usize], default: bool) -> (Fx, GlobalId, Count) {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let nat = fx.nat_ty();
    let n = fx.erased("n", nat);
    let n_in_c = fx.var(0);
    let c_ty = fx.type_app(count.ty, &[n_in_c]);
    let c = fx.many("c", c_ty);
    let result = fx.nat_ty();
    let ty = fx.b.pi(&[n, c], result);
    let motive = fx.nat_ty();
    let ctors = [count.at_zero, count.at_succ];
    let branches: Vec<Arm<'_>> = arms
        .iter()
        .filter_map(|&at| ctors.get(at).copied())
        .map(|ctor| {
            let body = fx.b.ctor(fx.zero);
            Arm {
                ctor: Some(ctor),
                names: &[],
                body,
            }
        })
        .collect();
    let catch_all = default.then(|| fx.b.ctor(fx.zero));
    let scrutinee = fx.var(0);
    let body = fx.b.match_full(
        scrutinee,
        Some(count.ty),
        "scrutinee",
        motive,
        &branches,
        catch_all,
    );
    let c_ty_there = shift(&mut fx.b, c_ty, 1);
    let body = fx.with_eq(body, c_ty_there);
    let body = fx.here(body);
    let value = fx.b.lam(&[n, c], body);
    let global = fx.define("on_count", ty, value, false);
    (fx, global, count)
}

#[test]
fn a_missing_branch_for_a_constructor_that_fits_is_refused() {
    let (fx, global, count) = on_count(&[0], false);
    refused(&fx, global, Why::Coverage(count.at_succ));
}

#[test]
fn a_catch_all_stands_for_the_constructors_with_no_branch() {
    let (fx, global, _) = on_count(&[0], true);
    accepted(&fx, global);
    let (fx, global, _) = on_count(&[], true);
    accepted(&fx, global);
}

#[test]
fn branches_out_of_constructor_order_are_refused() {
    let (fx, global, count) = on_count(&[1, 0], false);
    refused(&fx, global, Why::Coverage(count.at_zero));
    let (fx, global, _) = on_count(&[0, 1], false);
    accepted(&fx, global);
}

// ---- the scrutinee is its constructor in its branch --------------------------------

/// `function (free x: Natural) -> Equal(Natural, x, x) { match x as s return Equal(Natural, x, s)
/// { zero => refl(Natural, zero), succ(p) => refl(Natural, x) } }`. The
/// motive at `zero` is `Equal(Natural, x, zero)`, which is `refl`'s type only when
/// `x` is `zero` in that branch. With `wrong` the `successor` branch gives
/// `refl(Natural, p)`, of type `Equal(Natural, p, p)`, where `Equal(Natural, x, successor(p))` is
/// asked; without it, `refl(Natural, x)`, which fits once `x` is `successor(p)`.
fn same_as_itself(wrong: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let eq = fx.b.signature.builtins().type_con(Known::PreludeEqual);
    let Some(eq) = eq else {
        panic!("the fixture has Equal");
    };
    let refl =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied());
    let Some(refl) = refl else {
        panic!("Equal has refl");
    };
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let nat = fx.nat_ty();
    let x_in_result = fx.var(0);
    let result = fx.type_app(eq, &[nat, x_in_result, x_in_result]);
    let ty = fx.b.pi(&[x], result);
    // The motive stands under [x, s].
    let nat = fx.nat_ty();
    let x_in_motive = fx.var(1);
    let s = fx.var(0);
    let motive = fx.type_app(eq, &[nat, x_in_motive, s]);
    let nat = fx.nat_ty();
    let zero = fx.ctor(fx.zero);
    let zero_body = fx.ctor_app(refl, &[nat, zero]);
    // Under [x, p].
    let nat = fx.nat_ty();
    let succ_body = if wrong {
        let p = fx.var(0);
        fx.ctor_app(refl, &[nat, p])
    } else {
        let x_in_branch = fx.var(1);
        fx.ctor_app(refl, &[nat, x_in_branch])
    };
    let succ_body = fx.here(succ_body);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let nat = fx.nat_ty();
    let body = fx.with_eq(body, nat);
    let value = fx.b.lam(&[x], body);
    let global = fx.define("same_as_itself", ty, value, true);
    (fx, global)
}

#[test]
fn a_scrutinee_that_is_a_variable_is_its_constructor_in_the_branch() {
    let (fx, global) = same_as_itself(false);
    accepted(&fx, global);
    let (fx, global) = same_as_itself(true);
    refused(&fx, global, Why::Mismatch);
}

/// `function (free x: Natural) -> Equal(Natural, x, x) { match x as s return Equal(Natural, s, s)
/// { zero => refl(Natural, zero), succ(p) => match x return Eq(Natural, x, succ(p)) {
/// zero => refl(Natural, x), succ(q) => refl(Natural, x) } } }`. The outer branch
/// defines `x` as `successor(p)`, and the inner `match` takes apart that value:
/// `x` stays `successor(p)` in both of its branches (`lang.md` 2.6), so each
/// `refl(Natural, x)` has the type the motive asks for. With `wrong` the inner
/// `successor(q)` branch gives `refl(Natural, q)`, of type `Equal(Natural, q, q)`.
fn matched_twice(wrong: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEqual) else {
        panic!("the fixture has Equal");
    };
    let Some(refl) =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied())
    else {
        panic!("Equal has refl");
    };
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let x_in_result = fx.var(0);
    let result = fx.type_app(eq, &[nat, x_in_result, x_in_result]);
    let ty = fx.b.pi(&[x], result);
    // The inner motive stands under [x, p, s]: `Equal(Natural, x, successor(p))`.
    let x_in_inner = fx.var(2);
    let p_in_inner = fx.var(1);
    let succ_p = fx.succ_of(p_in_inner);
    let inner_motive = fx.type_app(eq, &[nat, x_in_inner, succ_p]);
    // Under [x, p].
    let x_at_zero = fx.var(1);
    let zero_body = fx.ctor_app(refl, &[nat, x_at_zero]);
    // Under [x, p, q].
    let succ_body = if wrong {
        let q = fx.var(0);
        fx.ctor_app(refl, &[nat, q])
    } else {
        let x_at_succ = fx.var(2);
        fx.ctor_app(refl, &[nat, x_at_succ])
    };
    let succ_body = fx.here(succ_body);
    let x_inner = fx.var(1);
    let inner = fx.b.match_on(
        x_inner,
        fx.nat,
        inner_motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let inner = fx.with_eq(inner, nat);
    // The outer motive stands under [x, s].
    let s = fx.var(0);
    let outer_motive = fx.type_app(eq, &[nat, s, s]);
    let zero = fx.ctor(fx.zero);
    let outer_zero = fx.ctor_app(refl, &[nat, zero]);
    let x_outer = fx.var(0);
    let outer = fx.b.match_on(
        x_outer,
        fx.nat,
        outer_motive,
        &[(fx.zero, outer_zero), (fx.succ, inner)],
    );
    let outer = fx.with_eq(outer, nat);
    let value = fx.b.lam(&[x], outer);
    let global = fx.define("matched_twice", ty, value, true);
    (fx, global)
}

#[test]
fn a_second_match_on_a_variable_a_branch_defined_keeps_its_definition() {
    let (fx, global) = matched_twice(false);
    accepted(&fx, global);
    let (fx, global) = matched_twice(true);
    refused(&fx, global, Why::Mismatch);
}

// ---- tuples ---------------------------------------------------------------------

/// `function (free pair: tuple (free a: Natural, free b: Natural)) -> Natural { match pair { (a,
/// b) => b } }`, with the names `names` gives the branch.
fn second(names: &'static [&'static str]) -> (Fx, GlobalId) {
    second_owing(names, true)
}

/// The same, where the branch holds the equation of the tuple it took apart
/// when `owed` says so, and no hypothesis otherwise.
fn second_owing(names: &'static [&'static str], owed: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let a = fx.many("a", nat);
    let nat = fx.nat_ty();
    let b = fx.many("b", nat);
    let pair_ty = fx.b.tuple_ty(&[a, b]);
    let pair = fx.many("pair", pair_ty);
    let result = fx.nat_ty();
    let ty = fx.b.pi(&[pair], result);
    let motive = fx.nat_ty();
    // Under [pair, a, b].
    let body = fx.var(0);
    let scrutinee = fx.var(0);
    let matched = fx.b.match_full(
        scrutinee,
        None,
        "pair",
        motive,
        &[Arm {
            ctor: None,
            names,
            body,
        }],
        None,
    );
    let matched = match owed {
        true => fx.with_eq(matched, pair_ty),
        false => matched,
    };
    let matched = fx.here(matched);
    let value = fx.b.lam(&[pair], matched);
    let global = fx.define("second", ty, value, false);
    (fx, global)
}

#[test]
fn a_tuple_match_binds_every_field() {
    let (fx, global) = second(&["a", "b"]);
    accepted(&fx, global);
    let (fx, global) = second(&["a"]);
    refused(&fx, global, Why::Malformed);
}

/// A tuple branch owes the equation of the tuple it took apart, as a
/// constructor's owes its own (`lang.md` 2.6): with none it is refused.
#[test]
fn a_tuple_branch_owes_the_equation_of_its_tuple() {
    let (fx, global) = second_owing(&["a", "b"], false);
    assert!(verdict(&fx, global).is_err());
}

// ---- a match on a literal ---------------------------------------------------------

#[test]
fn a_match_on_nat_has_a_branch_for_zero_and_for_succ() {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let three = fx.lit(3);
    let zero_body = fx.lit(0);
    let pred = fx.var(0);
    let whole: TermId =
        fx.b.match_on(three, fx.nat, nat, &[(fx.zero, zero_body), (fx.succ, pred)]);
    let whole = fx.with_eq(whole, nat);
    let nat = fx.nat_ty();
    let global = fx.define("pred_of_three", nat, whole, false);
    accepted(&fx, global);
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let value = lus_kernel::eval::eval(&mut kernel, &Env::new(), whole)
        .and_then(|value| lus_kernel::eval::whnf(&mut kernel, &value));
    assert!(matches!(
        value.as_ref().map(Value::kind),
        Ok(ValueKind::Nat(n)) if *n == 2u32.into()
    ));
}

// ---- a scrutinee that is a binding ------------------------------------------------

/// `function (x: Natural) -> Equal(Natural, successor(x), successor(x)) { s: Natural = successor(x); match
/// s as t return Eq(Natural, s, t) { zero => refl(Natural, zero), succ(p) =>
/// refl(Natural, succ(p)) } }`. The binding `s` stands for `succ(x)`, and each
/// branch refines it to the constructor it takes (`lang.md` 2.6), so the
/// motive at `zero` is `Equal(Natural, zero, zero)`.
#[test]
fn a_scrutinee_bound_by_a_let_is_its_constructor_in_the_branch() {
    let mut fx = Fx::new();
    let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEqual) else {
        panic!("the fixture has Equal");
    };
    let Some(refl) =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied())
    else {
        panic!("Equal has refl");
    };
    let nat = fx.nat_ty();
    let x = fx.erased("x", nat);
    // The result stands under [x].
    let x_in_result = fx.var(0);
    let succ_x = fx.succ_of(x_in_result);
    let result = fx.type_app(eq, &[nat, succ_x, succ_x]);
    let ty = fx.b.pi(&[x], result);
    // The motive stands under [x, s, t].
    let s_in_motive = fx.var(1);
    let t = fx.var(0);
    let motive = fx.type_app(eq, &[nat, s_in_motive, t]);
    // Under [x, s].
    let zero = fx.ctor(fx.zero);
    let zero_body = fx.ctor_app(refl, &[nat, zero]);
    let zero_body = fx.here(zero_body);
    // Under [x, s, p].
    let p = fx.var(0);
    let succ_p = fx.succ_of(p);
    let succ_body = fx.ctor_app(refl, &[nat, succ_p]);
    let scrutinee = fx.var(0);
    let matched = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let matched = fx.with_eq(matched, nat);
    // The binding stands under [x].
    let x_in_value = fx.var(0);
    let value = fx.succ_of(x_in_value);
    let body = fx.b.let_in("s", nat, value, matched);
    let lam = fx.b.lam(&[x], body);
    let global = fx.define("bound", ty, lam, true);
    accepted(&fx, global);
}

/// `function (free x: Natural) -> Equal(Natural, successor(x), successor(x)) { let s = successor(x); match
/// s { zero => refl(Natural, zero), succ(p) => match s { zero => refl(Natural, zero),
/// succ(q) => { let w: Eq(Natural, q, x) = refl(Natural, x); refl(Natural, succ(q)) } } }
/// }`. The binding is `succ(x)`, so each branch of the `succ` pattern takes
/// the field to be `x` and defines nothing again (`lang.md` 2.6, 2.7): the
/// inner branch has `q` as `x`. With `wrong` the annotation of `w` is
/// `Equal(Natural, q, successor(x))`, which `refl(Natural, x)` does not have.
fn binding_matched_twice(wrong: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEqual) else {
        panic!("the fixture has Equal");
    };
    let Some(refl) =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied())
    else {
        panic!("Equal has refl");
    };
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let x_in_result = fx.var(0);
    let succ_x = fx.succ_of(x_in_result);
    let result = fx.type_app(eq, &[nat, succ_x, succ_x]);
    let ty = fx.b.pi(&[x], result);
    let zero = fx.ctor(fx.zero);
    // The inner branches stand under [x, s, p] and [x, s, p, q].
    let inner_zero = fx.ctor_app(refl, &[nat, zero]);
    let x_in_let = fx.var(3);
    let q_in_type = fx.var(0);
    let x_in_type = fx.var(3);
    let claimed = if wrong {
        fx.succ_of(x_in_type)
    } else {
        x_in_type
    };
    let annotation = fx.type_app(eq, &[nat, q_in_type, claimed]);
    let proof = fx.ctor_app(refl, &[nat, x_in_let]);
    let proof = fx.here(proof);
    // The body of the binding stands under [x, s, p, q, w].
    let q = fx.var(1);
    let succ_q = fx.succ_of(q);
    let refl_q = fx.ctor_app(refl, &[nat, succ_q]);
    let inner_succ = fx.b.let_in("w", annotation, proof, refl_q);
    // The inner motive stands under [x, s, p, t].
    let t = fx.var(0);
    let inner_motive = fx.type_app(eq, &[nat, t, t]);
    let s_inner = fx.var(1);
    let inner = fx.b.match_on(
        s_inner,
        fx.nat,
        inner_motive,
        &[(fx.zero, inner_zero), (fx.succ, inner_succ)],
    );
    let inner = fx.with_eq(inner, nat);
    // The outer motive stands under [x, s, t].
    let t = fx.var(0);
    let outer_motive = fx.type_app(eq, &[nat, t, t]);
    let outer_zero = fx.ctor_app(refl, &[nat, zero]);
    let s_outer = fx.var(0);
    let outer = fx.b.match_on(
        s_outer,
        fx.nat,
        outer_motive,
        &[(fx.zero, outer_zero), (fx.succ, inner)],
    );
    let outer = fx.with_eq(outer, nat);
    // The binding stands under [x].
    let x_in_value = fx.var(0);
    let value = fx.succ_of(x_in_value);
    let body = fx.b.let_in("s", nat, value, outer);
    let lam = fx.b.lam(&[x], body);
    let global = fx.define("binding_matched_twice", ty, lam, true);
    (fx, global)
}

#[test]
fn a_binding_matched_twice_is_its_value_in_both_matches() {
    let (fx, global) = binding_matched_twice(false);
    accepted(&fx, global);
    let (fx, global) = binding_matched_twice(true);
    refused(&fx, global, Why::Mismatch);
}

/// `function (x: Natural) -> Natural { s: Natural = stuck(x); match s { zero => zero,
/// succ(p) => { w: Eq(Natural, stuck(x), succ(p)) = refl(Natural, succ(p)); zero } }
/// }`, with `stuck = function (n: Natural) -> Natural { match n { zero => zero,
/// succ(m) => n } }`. The value `s` was bound to is the constructor in the
/// branch, so `stuck(x)` is `successor(p)` there (`lang.md` 2.6, 2.7),
/// whether `s` is a name the program bound or the binding the checker makes
/// of a scrutinee that is no name.
fn a_value_read_in_a_branch_on_its_binding() -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEqual) else {
        panic!("the fixture has Equal");
    };
    let Some(refl) =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied())
    else {
        panic!("Equal has refl");
    };
    let nat = fx.nat_ty();
    // `stuck`: its branches stand under [n] and [n, m], its motive under
    // [n, t].
    let n = fx.many("n", nat);
    let stuck_ty = fx.b.pi(&[n], nat);
    let zero = fx.ctor(fx.zero);
    let n_in_succ = fx.var(1);
    let n_scrutinee = fx.var(0);
    let stuck_match = fx.b.match_on(
        n_scrutinee,
        fx.nat,
        nat,
        &[(fx.zero, zero), (fx.succ, n_in_succ)],
    );
    let stuck_match = fx.with_eq(stuck_match, nat);
    let n = fx.many("n", nat);
    let stuck_body = fx.b.lam(&[n], stuck_match);
    let stuck = fx.define("stuck", stuck_ty, stuck_body, false);
    let x = fx.many("x", nat);
    let ty = fx.b.pi(&[x], nat);
    // The body of the `successor` branch stands under [x, s, p], and that of the
    // binding of `w` under [x, s, p, w].
    let x_in_branch = fx.var(2);
    let stuck_x = fx.call(stuck, &[x_in_branch]);
    let p = fx.var(0);
    let succ_p = fx.succ_of(p);
    let annotation = fx.type_app(eq, &[nat, stuck_x, succ_p]);
    let proof = fx.ctor_app(refl, &[nat, succ_p]);
    let proof = fx.here(proof);
    let succ_body = fx.b.let_in("w", annotation, proof, zero);
    let s = fx.var(0);
    let matched =
        fx.b.match_on(s, fx.nat, nat, &[(fx.zero, zero), (fx.succ, succ_body)]);
    let matched = fx.with_eq(matched, nat);
    // The binding stands under [x].
    let x_in_value = fx.var(0);
    let value = fx.call(stuck, &[x_in_value]);
    let body = fx.b.let_in("s", nat, value, matched);
    let lam = fx.b.lam(&[x], body);
    let global = fx.define("read", ty, lam, false);
    (fx, global)
}

#[test]
fn a_branch_on_a_binding_reads_its_value_as_the_constructor() {
    let (fx, global) = a_value_read_in_a_branch_on_its_binding();
    accepted(&fx, global);
}

// ---- the unification stops at the first open equation -------------------------

/// `f: function (x: Natural) -> Natural`, an axiom, and `U = type U(i: Natural, j: Natural) {
/// d1(a: Natural): U(f(a), zero); d2(c: Natural): U(succ(c), 1); }`. The first
/// equation of `d1` against `d2`, `f(a) = successor(c)`, is open, and the clash
/// of `zero` against `1` after it tells the two apart.
struct Stuck {
    f: GlobalId,
    ty: TypeConId,
    d1: CtorId,
    d2: CtorId,
}

fn stuck(fx: &mut Fx) -> Stuck {
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let f_ty = fx.b.pi(&[x], nat);
    let f = fx.b.declare("f", f_ty);
    let i = fx.erased("i", nat);
    let j = fx.erased("j", nat);
    let ty = fx.b.declare_type("U", &[], &[i, j]);
    // The result indices stand under the one field.
    let a = fx.erased("a", nat);
    let a_var = fx.var(0);
    let f_a = fx.call(f, &[a_var]);
    let zero = fx.ctor(fx.zero);
    let d1 = fx.b.declare_ctor(ty, "d1", &[a], &[f_a, zero]);
    let c = fx.erased("c", nat);
    let c_var = fx.var(0);
    let succ_c = fx.succ_of(c_var);
    let one = fx.lit(1);
    let d2 = fx.b.declare_ctor(ty, "d2", &[c], &[succ_c, one]);
    Stuck { f, ty, d1, d2 }
}

#[test]
fn two_constructors_apart_at_an_equation_after_an_open_one_need_no_tag() {
    let mut fx = Fx::new();
    let stuck = stuck(&mut fx);
    let zero = fx.ctor(fx.zero);
    let closed = fx.type_app(stuck.ty, &[zero, zero]);
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let answer = lus_kernel::eval::eval(&mut kernel, &Env::new(), closed)
        .and_then(|ty| lus_kernel::size::untagged(&mut kernel, &ty));
    // `f(a) = successor(c)` is open, and `zero = 1` after it clashes
    // (`lang.md` 2.6, 3.3).
    assert_eq!(answer, Ok(true));
}

#[test]
fn a_clash_after_an_open_equation_omits_the_constructor() {
    let mut fx = Fx::new();
    let stuck = stuck(&mut fx);
    // Under [k]: the scrutinee has the type `U(f(k), zero)`. For `d2`,
    // `f(k) = successor(c)` is open, and `zero = 1` after it clashes, which
    // omits `d2` (`lang.md` 2.6). For `d1`, `f(k) = f(a)` is open and
    // `zero = zero` is dropped.
    let cx = nats(&fx, 1);
    let f_k = Value::new(ValueKind::Global(
        stuck.f,
        vec![lus_kernel::value::Elim::App(
            vec![Value::var(Lvl(0))].into(),
        )]
        .into(),
        None,
    ));
    let ty = Value::new(ValueKind::type_con(
        stuck.ty,
        vec![f_k, nat_value(0)].into(),
    ));
    match fit(&fx, &cx, &ty, stuck.d1, &[Step::Delete(1)]) {
        Fit::Fits(bindings) => assert!(bindings.is_empty()),
        Fit::NoFit => panic!("an open first equation keeps the constructor"),
    }
    assert!(matches!(
        fit(&fx, &cx, &ty, stuck.d2, &[Step::Clash(1)]),
        Fit::NoFit
    ));
}

/// What the branches of the `match` of [`on_stuck`] have as hypotheses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Hyps {
    /// The open equation and the one after it, as the unification left them.
    Open,
    /// The open equation alone: the one after it is dropped.
    FirstOnly,
    /// The open equation with its sides the other way round.
    Swapped,
    /// None at all.
    Nothing,
    /// The equation after the open one first.
    OutOfOrder,
}

/// `function (k: Natural, * u: U(f(k), zero)) -> Natural { match u { d1(a) => zero,
/// d2(c) => zero } }`, or with the `d1` branch alone. The first equation of
/// each is open, so each branch has it and the one after it as hypotheses:
/// `Equal(Natural, f(k), f(a))` and `Equal(Natural, zero, zero)` for `d1`,
/// `Equal(Natural, f(k), successor(c))` and `Equal(Natural, zero, 1)` for `d2` (`lang.md` 2.6).
/// `hyps` says what the `d2` branch has instead; the `d1` branch always has
/// its own.
fn on_stuck(both: bool, hyps: Hyps) -> (Fx, GlobalId, CtorId) {
    let mut fx = Fx::new();
    let stuck = stuck(&mut fx);
    let nat = fx.nat_ty();
    let k = fx.erased("k", nat);
    // `u` stands under [k].
    let k_in_u = fx.var(0);
    let f_k = fx.call(stuck.f, &[k_in_u]);
    let zero = fx.ctor(fx.zero);
    let u_ty = fx.type_app(stuck.ty, &[f_k, zero]);
    let u = fx.many("u", u_ty);
    let ty = fx.b.pi(&[k, u], nat);
    let mut arms = vec![(stuck.d1, zero)];
    if both {
        arms.push((stuck.d2, zero));
    }
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(scrutinee, stuck.ty, nat, &arms);
    // The hypotheses of `d1`: the first under [k, u, a], the second under
    // [k, u, a, h].
    let k_in_first = fx.var(2);
    let f_k_first = fx.call(stuck.f, &[k_in_first]);
    let a = fx.var(0);
    let f_a = fx.call(stuck.f, &[a]);
    let first = fx.eq_of(nat, f_k_first, f_a);
    let first = fx.erased("h", first);
    let second = fx.eq_of(nat, zero, zero);
    let second = fx.erased("same", second);
    let body = fx.b.with_hypotheses(body, 0, &[first, second]);
    let body = if both {
        // The hypotheses of `d2`, under [k, u, c] and then [k, u, c, h].
        let k_in_first = fx.var(2);
        let f_k_first = fx.call(stuck.f, &[k_in_first]);
        let c = fx.var(0);
        let succ_c = fx.succ_of(c);
        let open = if hyps == Hyps::Swapped {
            fx.eq_of(nat, succ_c, f_k_first)
        } else {
            fx.eq_of(nat, f_k_first, succ_c)
        };
        let open = fx.here(open);
        let one = fx.lit(1);
        let after = fx.eq_of(nat, zero, one);
        let after = fx.here(after);
        let list = match hyps {
            Hyps::Open | Hyps::Swapped => vec![fx.erased("h", open), fx.erased("same", after)],
            Hyps::FirstOnly => vec![fx.erased("h", open)],
            Hyps::Nothing => Vec::new(),
            Hyps::OutOfOrder => {
                // `Equal(Natural, zero, 1)` under [k, u, c], and the open one under
                // [k, u, c, h], where `k` is one further out.
                let k_later = fx.var(3);
                let f_k_later = fx.call(stuck.f, &[k_later]);
                let c_later = fx.var(1);
                let succ_later = fx.succ_of(c_later);
                let open_later = fx.eq_of(nat, f_k_later, succ_later);
                vec![fx.erased("same", after), fx.erased("h", open_later)]
            }
        };
        fx.b.with_hypotheses(body, 1, &list)
    } else {
        body
    };
    let body = fx.here(body);
    let value = fx.b.lam(&[k, u], body);
    let global = fx.define("on_stuck", ty, value, false);
    (fx, global, stuck.d2)
}

#[test]
fn a_match_keeps_the_branch_of_a_constructor_whose_first_equation_is_open() {
    let (fx, global, _) = on_stuck(true, Hyps::Open);
    accepted(&fx, global);
    let (fx, global, d2) = on_stuck(false, Hyps::Open);
    refused(&fx, global, Why::Coverage(d2));
}

#[test]
fn the_open_equation_and_the_ones_after_it_are_the_hypotheses_of_the_branch() {
    // One too few, or none, is a list of the wrong length.
    let (fx, global, _) = on_stuck(true, Hyps::FirstOnly);
    refused(&fx, global, Why::Malformed);
    let (fx, global, _) = on_stuck(true, Hyps::Nothing);
    refused(&fx, global, Why::Malformed);
    // The right number, but not the equations the unification left, or not
    // in their order.
    let (fx, global, _) = on_stuck(true, Hyps::Swapped);
    refused(&fx, global, Why::Mismatch);
    let (fx, global, _) = on_stuck(true, Hyps::OutOfOrder);
    refused(&fx, global, Why::Mismatch);
}

/// `function (k: Natural, * u: U(f(k), zero)) -> Equal(U(f(k), zero), u, u) {
/// match u as s return Eq(U(f(k), zero), s, s) { d1(a) => refl(.., u),
/// d2(c) => refl(.., u) } }`. The first equation of each constructor is open,
/// so the scrutinee is not refined in its branch, and each body has the
/// motive at the scrutinee itself (`lang.md` 2.6), which `refl(.., u)` has.
#[test]
fn a_branch_whose_equation_stayed_open_has_the_motive_at_the_scrutinee() {
    let mut fx = Fx::new();
    let stuck = stuck(&mut fx);
    let Some(refl) = refl_of(&fx) else {
        panic!("Equal has refl");
    };
    let nat = fx.nat_ty();
    let k = fx.erased("k", nat);
    let zero = fx.ctor(fx.zero);
    // `u` stands under [k].
    let k_in_u = fx.var(0);
    let f_k = fx.call(stuck.f, &[k_in_u]);
    let u_ty = fx.type_app(stuck.ty, &[f_k, zero]);
    let u = fx.many("u", u_ty);
    // The result stands under [k, u].
    let u_ty_result = shift(&mut fx.b, u_ty, 1);
    let u_in_result = fx.var(0);
    let result = fx.eq_of(u_ty_result, u_in_result, u_in_result);
    let ty = fx.b.pi(&[k, u], result);
    // The motive stands under [k, u, s].
    let u_ty_motive = shift(&mut fx.b, u_ty, 2);
    let s = fx.var(0);
    let motive = fx.eq_of(u_ty_motive, s, s);
    // Each body stands under [k, u, field, h, same].
    let u_ty_body = shift(&mut fx.b, u_ty, 4);
    let u_in_body = fx.var(3);
    let body = fx.ctor_app(refl, &[u_ty_body, u_in_body]);
    let scrutinee = fx.var(0);
    let matched = fx.b.match_on(
        scrutinee,
        stuck.ty,
        motive,
        &[(stuck.d1, body), (stuck.d2, body)],
    );
    // The hypotheses, under [k, u, field] and then [k, u, field, h].
    let k_in_first = fx.var(2);
    let f_k_first = fx.call(stuck.f, &[k_in_first]);
    let field = fx.var(0);
    let f_a = fx.call(stuck.f, &[field]);
    let first = fx.eq_of(nat, f_k_first, f_a);
    let first = fx.erased("h", first);
    let second = fx.eq_of(nat, zero, zero);
    let second = fx.erased("same", second);
    let matched = fx.b.with_hypotheses(matched, 0, &[first, second]);
    let succ_c = fx.succ_of(field);
    let first = fx.eq_of(nat, f_k_first, succ_c);
    let first = fx.erased("h", first);
    let one = fx.lit(1);
    let second = fx.eq_of(nat, zero, one);
    let second = fx.erased("same", second);
    let matched = fx.b.with_hypotheses(matched, 1, &[first, second]);
    let value = fx.b.lam(&[k, u], matched);
    let global = fx.define("at_the_scrutinee", ty, value, true);
    accepted(&fx, global);
}

// ---- the hypothesis of a branch ------------------------------------------------

/// `refl`, the one constructor of `Equal`.
fn refl_of(fx: &Fx) -> Option<CtorId> {
    let eq = fx.b.signature.builtins().type_con(Known::PreludeEqual)?;
    fx.b.signature
        .type_con(eq)
        .and_then(|decl| decl.ctors.first().copied())
}

/// `function (x: Natural) -> Equal(Natural, f(x), f(x)) { match f(x) as s return
/// Eq(Natural, f(x), s) { zero => h, succ(p) => h } }`, where `h` is the
/// hypothesis of each branch, `Equal(Natural, f(x), zero)` and `Equal(Natural, f(x),
/// succ(p))`: the scrutinee is no name, so nothing is refined, and what the
/// branch knows of it is its hypothesis (`lang.md` 2.6).
#[test]
fn a_branch_reads_its_hypothesis() {
    let mut fx = Fx::new();
    let stuck = stuck(&mut fx);
    let nat = fx.nat_ty();
    let x = fx.erased("x", nat);
    // The result stands under [x].
    let x_in_result = fx.var(0);
    let f_x = fx.call(stuck.f, &[x_in_result]);
    let result = fx.eq_of(nat, f_x, f_x);
    let ty = fx.b.pi(&[x], result);
    // The motive stands under [x, s].
    let x_in_motive = fx.var(1);
    let f_x_motive = fx.call(stuck.f, &[x_in_motive]);
    let s = fx.var(0);
    let motive = fx.eq_of(nat, f_x_motive, s);
    // Each body is its hypothesis, the last binder.
    let h = fx.var(0);
    let scrutinee = fx.call(stuck.f, &[x_in_result]);
    let matched =
        fx.b.match_on(scrutinee, fx.nat, motive, &[(fx.zero, h), (fx.succ, h)]);
    // The hypothesis of `zero` under [x], of `successor` under [x, p].
    let zero = fx.ctor(fx.zero);
    let own = fx.eq_of(nat, f_x, zero);
    let own = fx.erased("same", own);
    let matched = fx.b.with_hypotheses(matched, 0, &[own]);
    let x_in_succ = fx.var(1);
    let f_x_succ = fx.call(stuck.f, &[x_in_succ]);
    let p = fx.var(0);
    let succ_p = fx.succ_of(p);
    let own = fx.eq_of(nat, f_x_succ, succ_p);
    let own = fx.erased("same", own);
    let matched = fx.b.with_hypotheses(matched, 1, &[own]);
    let value = fx.b.lam(&[x], matched);
    let global = fx.define("reads", ty, value, true);
    accepted(&fx, global);
}

/// `match 3 as s return Equal(Natural, 3, s) { zero => h, successor(p) => h }`: taken on
/// its constructor, the `match` gives each hypothesis `refl`, since the value
/// it took apart is the constructor.
#[test]
fn a_match_that_computes_gives_its_hypothesis_refl() {
    let mut fx = Fx::new();
    let Some(refl) = refl_of(&fx) else {
        panic!("Equal has refl");
    };
    let nat = fx.nat_ty();
    let three = fx.lit(3);
    let s = fx.var(0);
    let motive = fx.eq_of(nat, three, s);
    let h = fx.var(0);
    let whole =
        fx.b.match_on(three, fx.nat, motive, &[(fx.zero, h), (fx.succ, h)]);
    // The hypothesis of `zero`, and of `successor` under [p].
    let zero = fx.ctor(fx.zero);
    let own = fx.eq_of(nat, three, zero);
    let own = fx.erased("same", own);
    let whole = fx.b.with_hypotheses(whole, 0, &[own]);
    let p = fx.var(0);
    let succ_p = fx.succ_of(p);
    let own = fx.eq_of(nat, three, succ_p);
    let own = fx.erased("same", own);
    let whole = fx.b.with_hypotheses(whole, 1, &[own]);
    let ty = fx.eq_of(nat, three, three);
    let global = fx.define("three_is_three", ty, whole, true);
    accepted(&fx, global);
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let value = lus_kernel::eval::eval(&mut kernel, &Env::new(), whole)
        .and_then(|value| lus_kernel::eval::whnf(&mut kernel, &value));
    match value.as_ref().map(Value::kind) {
        Ok(ValueKind::Ctor(ctor, args, ..)) => {
            assert_eq!(*ctor, refl);
            assert!(
                matches!(args.as_slice(), [_, n] if matches!(n.kind(), ValueKind::Nat(n) if *n == 3u32.into()))
            );
        }
        other => panic!("the match gives {other:?}"),
    }
}

// ---- a scrutinee that is a bound tuple ------------------------------------------

/// `function (a: Natural, b: Natural) -> Equal(Natural, a, a) { t: tuple(a: Natural, b: Natural) =
/// (a, b); match t { (x, y) => refl(Natural, x) } }`. The binding `t` is its
/// value (`lang.md` 2.7), so `x` is `a` and `y` is `b`. With `wrong` the
/// result is `Equal(Natural, b, b)`, which `x` does not give.
fn bound_pair(wrong: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let Some(eq) = fx.b.signature.builtins().type_con(Known::PreludeEqual) else {
        panic!("the fixture has Equal");
    };
    let Some(refl) =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied())
    else {
        panic!("Equal has refl");
    };
    let nat = fx.nat_ty();
    let a = fx.many("a", nat);
    let b = fx.many("b", nat);
    // The result stands under [a, b].
    let wanted = fx.var(if wrong { 0 } else { 1 });
    let result = fx.type_app(eq, &[nat, wanted, wanted]);
    let ty = fx.b.pi(&[a, b], result);
    let first = fx.many("a", nat);
    let second = fx.many("b", nat);
    let pair_ty = fx.b.tuple_ty(&[first, second]);
    // The motive stands under [a, b, t, s].
    let wanted = fx.var(if wrong { 2 } else { 3 });
    let motive = fx.type_app(eq, &[nat, wanted, wanted]);
    // The body stands under [a, b, t, x, y].
    let x = fx.var(1);
    let body = fx.ctor_app(refl, &[nat, x]);
    let body = fx.here(body);
    let scrutinee = fx.var(0);
    let matched = fx.b.match_full(
        scrutinee,
        None,
        "t",
        motive,
        &[Arm {
            ctor: None,
            names: &["x", "y"],
            body,
        }],
        None,
    );
    let matched = fx.with_eq(matched, pair_ty);
    // The tuple stands under [a, b].
    let a_in_value = fx.var(1);
    let b_in_value = fx.var(0);
    let value = fx.b.tuple(pair_ty, &[a_in_value, b_in_value]);
    let whole = fx.b.let_in("t", pair_ty, value, matched);
    let lam = fx.b.lam(&[a, b], whole);
    let global = fx.define("bound_pair", ty, lam, true);
    (fx, global)
}

#[test]
fn a_bound_tuple_matched_ties_its_names_to_its_fields() {
    let (fx, global) = bound_pair(false);
    accepted(&fx, global);
    let (fx, global) = bound_pair(true);
    refused(&fx, global, Why::Mismatch);
}

// ---- the work of a run of statements ----------------------------------------------

/// `function (ghost p: Bool) -> Bool { ...; yes }` with `count` statements
/// before the result, each of the three bindings
/// `g: function (ghost y: Bool) -> Bool = function (y) { y };`,
/// `v: Bool = p;` and `r: Bool = match v { yes => yes, no => no };`. The
/// function `g` holds every binding before it, and each branch defines `v`
/// in the whole context (`lang.md` 2.6).
fn statements(count: u32) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let boolean = fx.b.type_con(fx.boolean);
    let p = fx.erased("p", boolean);
    let ty = fx.b.pi(&[p], boolean);
    // Built from the last statement to the first: each stands under the
    // three bindings of every statement before it.
    let mut body = fx.ctor(fx.yes);
    for at in (0..count).rev() {
        // Under [p, (g, v, r) of each statement before, g, v].
        let scrutinee = fx.var(0);
        let (yes, no) = (fx.ctor(fx.yes), fx.ctor(fx.no));
        let matched = fx.b.match_on(
            scrutinee,
            fx.boolean,
            boolean,
            &[(fx.yes, yes), (fx.no, no)],
        );
        let matched = fx.with_eq(matched, boolean);
        let bound = fx.b.let_in("r", boolean, matched, body);
        // Under [p, ..., g]: `p` is the first binder of all.
        let p_var = fx.var(3 * at + 1);
        let bound = fx.b.let_in("v", boolean, p_var, bound);
        let y = fx.erased("y", boolean);
        let y_var = fx.var(0);
        let function = fx.b.lam(&[y], y_var);
        let function_ty = fx.b.pi(&[y], boolean);
        body = fx.b.let_in("g", function_ty, function, bound);
    }
    let lam = fx.b.lam(&[p], body);
    let global = fx.define("statements", ty, lam, true);
    (fx, global)
}

/// How much work typing the run of `count` statements is.
fn work_of(count: u32) -> u64 {
    let (fx, global) = statements(count);
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let before = kernel.cache.work();
    assert_eq!(check_global(&mut kernel, global), Ok(()));
    kernel.cache.work() - before
}

#[test]
fn the_work_of_a_run_of_statements_grows_with_their_number() {
    // A branch that defines a local reads again what mentions that local
    // and nothing else, so each statement costs what the one before did.
    let (short, long) = (work_of(40), work_of(80));
    assert!(short > 0);
    assert!(
        long <= short * 2 + short / 4,
        "twice the statements took {long} after {short}"
    );
}

/// `function (n: Natural, k: Natural) -> Natural { match n { zero => k, successor(p) => p } }`
/// with the type of each hypothesis `Equal(T, n, .C(fields))` written as
/// `written`, a closed term.
fn hypothesis_written_as(written: impl Fn(&mut Fx) -> TermId) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let k = fx.many("k", nat);
    let ty = fx.b.pi(&[n, k], nat);
    // `zero` under [n, k], `successor` under [n, k, p].
    let k_in_zero = fx.var(0);
    let p = fx.var(0);
    let scrutinee = fx.var(1);
    let matched = fx.b.match_on(
        scrutinee,
        fx.nat,
        nat,
        &[(fx.zero, k_in_zero), (fx.succ, p)],
    );
    let stated = written(&mut fx);
    let matched = fx.with_eq(matched, stated);
    let value = fx.b.lam(&[n, k], matched);
    let global = fx.define("f", ty, value, true);
    (fx, global)
}

#[test]
fn the_type_of_a_hypothesis_is_read_by_its_value() {
    // `(function (x: Natural) -> Type { Natural })(Type)` is no well typed term,
    // and its value is `Natural`: the `Equal` the branch owes (`lang.md` 2.6).
    let (fx, global) = hypothesis_written_as(|fx| {
        let nat = fx.nat_ty();
        let x = fx.many("x", nat);
        let constant = fx.nat_ty();
        let function = fx.b.lam(&[x], constant);
        let sort = fx.sort();
        fx.b.app(function, &[sort])
    });
    accepted(&fx, global);
}

#[test]
fn a_hypothesis_of_another_type_is_refused() {
    let (fx, global) = hypothesis_written_as(|fx| fx.sort());
    let found = verdict(&fx, global).map_err(|refusal| refusal.why);
    assert_eq!(found, Err(Why::Mismatch));
}

// ---- a match on a type of one constructor and no field ------------------------

/// `kept = function (a: Nat, p: Eq(Nat, a, a), v: Nat) -> Eq(Nat, match p
/// { refl { v } }, v) { refl(Nat, v) }`. The result type asks that the
/// `match` be `v`, which the rule of `lang.md` 2.3 gives when the `match`
/// keeps `p`'s type: `args` gives what it keeps, under `[a, p, v]`, or
/// `None` for nothing.
fn kept_by_its_indices(args: Option<fn(&mut Fx) -> Vec<TermId>>) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let eq = fx.b.signature.builtins().type_con(Known::PreludeEqual);
    let Some(eq) = eq else {
        panic!("the fixture has Eq");
    };
    let refl =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied());
    let Some(refl) = refl else {
        panic!("Eq has refl");
    };
    let nat = fx.nat_ty();
    let a = fx.many("a", nat);
    let a_in_p = fx.var(0);
    let p_ty = fx.eq_of(nat, a_in_p, a_in_p);
    let p = fx.erased("p", p_ty);
    let v = fx.many("v", nat);
    // Under [a, p, v].
    let scrutinee = fx.var(1);
    let v_in_branch = fx.var(0);
    let matched = fx.b.match_on(scrutinee, eq, nat, &[(refl, v_in_branch)]);
    let a_at_match = fx.var(2);
    let p_at_match = fx.eq_of(nat, a_at_match, a_at_match);
    let matched = fx.with_eq(matched, p_at_match);
    let matched = match args {
        Some(args) => {
            let args = args(&mut fx);
            let of = fx.eq_of(args[0], args[1], args[2]);
            fx.b.with_of(matched, of)
        }
        None => matched,
    };
    let v_in_result = fx.var(0);
    let result = fx.eq_of(nat, matched, v_in_result);
    let ty = fx.b.pi(&[a, p, v], result);
    let v_in_body = fx.var(0);
    let proof = fx.ctor_app(refl, &[nat, v_in_body]);
    let body = fx.b.lam(&[a, p, v], proof);
    let global = fx.define("kept", ty, body, true);
    (fx, global)
}

#[test]
fn a_match_on_a_proof_of_one_value_is_its_branch_and_keeps_the_type_it_has() {
    // `p: Eq(Nat, a, a)` kept as it is: the `match` is `v`.
    let (fx, global) = kept_by_its_indices(Some(|fx| {
        let nat = fx.nat_ty();
        let a = fx.var(2);
        vec![nat, a, a]
    }));
    accepted(&fx, global);
    // Kept as `Eq(Nat, a, v)`, which is not `p`'s type: refused where the
    // `match` stands, so no rule reads indices `p` does not have.
    let (fx, global) = kept_by_its_indices(Some(|fx| {
        let nat = fx.nat_ty();
        let a = fx.var(2);
        let v = fx.var(0);
        vec![nat, a, v]
    }));
    assert_eq!(
        verdict(&fx, global).map_err(|refusal| refusal.why),
        Err(Why::Mismatch)
    );
    // Nothing kept: the `match` waits on `p`, and is not `v`.
    let (fx, global) = kept_by_its_indices(None);
    assert_eq!(
        verdict(&fx, global).map_err(|refusal| refusal.why),
        Err(Why::Mismatch)
    );
}

/// `lies = function (a: Nat, b: Nat, p: Eq(Nat, a, b), v: Nat) -> Eq(Nat,
/// match p { refl { v } }, v) { refl(Nat, v) }`, where the `match` keeps
/// `Eq(Nat, a, a)` as `p`'s type: if the kernel read the indices off that,
/// the `match` would be `v` and the global would pass.
fn lies_about_its_indices() -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let eq = fx.b.signature.builtins().type_con(Known::PreludeEqual);
    let Some(eq) = eq else {
        panic!("the fixture has Eq");
    };
    let refl =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied());
    let Some(refl) = refl else {
        panic!("Eq has refl");
    };
    let nat = fx.nat_ty();
    let a = fx.many("a", nat);
    let b = fx.many("b", nat);
    let (a_in_p, b_in_p) = (fx.var(1), fx.var(0));
    let p_ty = fx.eq_of(nat, a_in_p, b_in_p);
    let p = fx.erased("p", p_ty);
    let v = fx.many("v", nat);
    // Under [a, b, p, v].
    let scrutinee = fx.var(1);
    let v_in_branch = fx.var(0);
    let matched = fx.b.match_on(scrutinee, eq, nat, &[(refl, v_in_branch)]);
    let (a_at_match, b_at_match) = (fx.var(3), fx.var(2));
    let p_at_match = fx.eq_of(nat, a_at_match, b_at_match);
    let matched = fx.with_eq(matched, p_at_match);
    let a_again = fx.var(3);
    let of = fx.eq_of(nat, a_again, a_again);
    let matched = fx.b.with_of(matched, of);
    let v_in_result = fx.var(0);
    let result = fx.eq_of(nat, matched, v_in_result);
    let ty = fx.b.pi(&[a, b, p, v], result);
    let v_in_body = fx.var(0);
    let proof = fx.ctor_app(refl, &[nat, v_in_body]);
    let body = fx.b.lam(&[a, b, p, v], proof);
    let global = fx.define("lies", ty, body, true);
    (fx, global)
}

#[test]
fn a_match_that_keeps_indices_its_scrutinee_does_not_have_is_refused() {
    let (fx, global) = lies_about_its_indices();
    assert_eq!(
        verdict(&fx, global).map_err(|refusal| refusal.why),
        Err(Why::Mismatch)
    );
}
