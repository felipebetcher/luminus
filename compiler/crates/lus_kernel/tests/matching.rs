//! Which constructors fit a `match` and the check of its branches under the
//! definitions the unification learns (`lang.md` 2.6), on core terms written
//! by hand.

#[allow(dead_code)]
#[path = "refuse/fixture.rs"]
mod fixture;

use fixture::{Fx, HERE};
use lus_core::ids::{CtorId, GlobalId, Lvl, Origin, TermId, TypeConId};
use lus_core::testing::Arm;
use lus_kernel::matching::{Fit, fits};
use lus_kernel::typing::{Context, Local, check_global};
use lus_kernel::value::{Env, Value, ValueKind};
use lus_kernel::{Kernel, Refusal, Why};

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

/// `Count = type Count(n: Nat) { at_zero: Count(zero); at_succ(k: Nat):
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

/// `Twice = type Twice(a: Nat, b: Nat) { twice(k: Nat): Twice(k, succ(k)); };`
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

/// A context of `n` variables of type `Nat`.
fn nats(fx: &Fx, n: u32) -> Context {
    let nat = Value::new(ValueKind::TypeCon(fx.nat, Vec::new()));
    let mut cx = Context::new();
    for _ in 0..n {
        cx = cx.push(Local {
            ty: nat.clone(),
            definition: None,
        });
    }
    cx
}

fn fit(fx: &Fx, cx: &Context, ty: &Value, ctor: CtorId) -> Fit {
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    match fits(&mut kernel, cx, ty, ctor) {
        Ok(fit) => fit,
        Err(refusal) => panic!("fits refused with {refusal:?}"),
    }
}

fn nat_value(n: u32) -> Value {
    Value::new(ValueKind::Nat(n.into()))
}

fn succ_value(fx: &Fx, of: Value) -> Value {
    Value::new(ValueKind::Ctor(fx.succ, vec![of]))
}

// ---- which constructors fit -------------------------------------------------------

#[test]
fn zero_does_not_fit_succ_and_succ_fits_succ_with_its_field_bound() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    // Under [n]: the scrutinee has the type `Count(succ(n))`.
    let cx = nats(&fx, 1);
    let ty = Value::new(ValueKind::TypeCon(
        count.ty,
        vec![succ_value(&fx, Value::var(Lvl(0)))],
    ));
    assert!(matches!(fit(&fx, &cx, &ty, count.at_zero), Fit::NoFit));
    // `succ(k)` against `succ(n)`: the field `k`, at the level after the
    // context, is `n`.
    match fit(&fx, &cx, &ty, count.at_succ) {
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
        Fit::NoFit => panic!("succ(k) fits succ(n)"),
    }
}

#[test]
fn a_literal_counts_as_zero_or_succ() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let cx = Context::new();
    let three = Value::new(ValueKind::TypeCon(count.ty, vec![nat_value(3)]));
    assert!(matches!(fit(&fx, &cx, &three, count.at_zero), Fit::NoFit));
    assert!(matches!(fit(&fx, &cx, &three, count.at_succ), Fit::Fits(_)));
    let zero = Value::new(ValueKind::TypeCon(count.ty, vec![nat_value(0)]));
    assert!(matches!(fit(&fx, &cx, &zero, count.at_zero), Fit::Fits(_)));
    assert!(matches!(fit(&fx, &cx, &zero, count.at_succ), Fit::NoFit));
}

#[test]
fn a_variable_index_fits_every_constructor() {
    let mut fx = Fx::new();
    let count = count(&mut fx);
    let cx = nats(&fx, 1);
    let ty = Value::new(ValueKind::TypeCon(count.ty, vec![Value::var(Lvl(0))]));
    for ctor in [count.at_zero, count.at_succ] {
        match fit(&fx, &cx, &ty, ctor) {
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
    // `Twice(x, x)` against `Twice(k, succ(k))`: `k := x`, then `x = succ(x)`.
    let cx = nats(&fx, 1);
    let x = Value::var(Lvl(0));
    let same = Value::new(ValueKind::TypeCon(ty, vec![x.clone(), x.clone()]));
    assert!(matches!(fit(&fx, &cx, &same, ctor), Fit::NoFit));
    // `Twice(x, succ(x))` fits.
    let next = Value::new(ValueKind::TypeCon(ty, vec![x.clone(), succ_value(&fx, x)]));
    assert!(matches!(fit(&fx, &cx, &next, ctor), Fit::Fits(_)));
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
        vec![lus_kernel::value::Elim::App(vec![nat_value(1)])],
    ));
    let ty = Value::new(ValueKind::TypeCon(count.ty, vec![applied]));
    for ctor in [count.at_zero, count.at_succ] {
        match fit(&fx, &cx, &ty, ctor) {
            Fit::Fits(bindings) => assert!(bindings.is_empty()),
            Fit::NoFit => panic!("an open equation keeps the constructor"),
        }
    }
}

// ---- the branches of a match on a vector --------------------------------------------

/// `Vec = type Vec(T: Type, n: Nat) { nil: Vec(T, zero); cons(m: Nat, * head:
/// T, * tail: Vec(T, m)): Vec(T, succ(m)); };`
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
    let ty = fx.b.declare_type("Vec", &[t], &[n]);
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

/// `function (T: Type, n: Nat, * v: Vec(T, succ(n))) -> Vec(T, n)`, whose body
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
    // Under [T, n, v, m, head, tail]: `tail` has `Vec(T, m)`, and `m` is `n`.
    let body = fx.var(0);
    arms.push((vec.cons, body));
    let scrutinee = fx.var(0);
    let matched = fx.b.match_on(scrutinee, vec.ty, motive, &arms);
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
    // The tail has the type `Vec(T, n)` only because the unification defined
    // the field `m` as `n`.
    let (fx, global, _) = tail(false);
    accepted(&fx, global);
}

// ---- branches under refinement ------------------------------------------------------

/// `function (n: Nat, * c: Count(n)) -> Count(n) { match c { at_zero =>
/// at_zero, at_succ(k) => .. } }`. In the `at_zero` branch `n` is `zero`, so
/// `at_zero` has the type the motive asks for; in the `at_succ` branch `n` is
/// `succ(k)`, and the body is `at_succ(k)`, or `at_zero` when `wrong`.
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

/// `function (n: Nat, * c: Count(n)) -> Nat`, whose `match c` has the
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

/// `function (* x: Nat) -> Eq(Nat, x, x) { match x as s return Eq(Nat, x, s)
/// { zero => refl(Nat, zero), succ(p) => refl(Nat, x) } }`. The
/// motive at `zero` is `Eq(Nat, x, zero)`, which is `refl`'s type only when
/// `x` is `zero` in that branch. With `wrong` the `succ` branch gives
/// `refl(Nat, p)`, of type `Eq(Nat, p, p)`, where `Eq(Nat, x, succ(p))` is
/// asked; without it, `refl(Nat, x)`, which fits once `x` is `succ(p)`.
fn same_as_itself(wrong: bool) -> (Fx, GlobalId) {
    let mut fx = Fx::new();
    let eq = fx.b.signature.builtins().eq;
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

// ---- tuples ---------------------------------------------------------------------

/// `function (* pair: tuple (* a: Nat, * b: Nat)) -> Nat { match pair { (a,
/// b) => b } }`, with the names `names` gives the branch.
fn second(names: &'static [&'static str]) -> (Fx, GlobalId) {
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

/// `function (x: Nat) -> Eq(Nat, succ(x), succ(x)) { s: Nat = succ(x); match
/// s as t return Eq(Nat, s, t) { zero => refl(Nat, zero), succ(p) =>
/// refl(Nat, succ(p)) } }`. The binding `s` stands for `succ(x)`, and each
/// branch refines it to the constructor it takes (`lang.md` 2.6), so the
/// motive at `zero` is `Eq(Nat, zero, zero)`.
#[test]
fn a_scrutinee_bound_by_a_let_is_its_constructor_in_the_branch() {
    let mut fx = Fx::new();
    let Some(eq) = fx.b.signature.builtins().eq else {
        panic!("the fixture has Eq");
    };
    let Some(refl) =
        fx.b.signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied())
    else {
        panic!("Eq has refl");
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
    // The binding stands under [x].
    let x_in_value = fx.var(0);
    let value = fx.succ_of(x_in_value);
    let body = fx.b.let_in("s", nat, value, matched);
    let lam = fx.b.lam(&[x], body);
    let global = fx.define("bound", ty, lam, true);
    accepted(&fx, global);
}

// ---- the unification stops at the first open equation -------------------------

/// `f: function (x: Nat) -> Nat`, an axiom, and `U = type U(i: Nat, j: Nat) {
/// d1(a: Nat): U(f(a), zero); d2(c: Nat): U(succ(c), 1); }`. The first
/// equation of `d1` against `d2`, `f(a) = succ(c)`, is open, so the clash of
/// `zero` against `1` after it is not read.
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
fn two_constructors_whose_first_equation_is_open_may_unify_so_the_type_has_a_size() {
    let mut fx = Fx::new();
    let stuck = stuck(&mut fx);
    let zero = fx.ctor(fx.zero);
    let closed = fx.type_app(stuck.ty, &[zero, zero]);
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let answer = lus_kernel::eval::eval(&mut kernel, &Env::new(), closed).and_then(|ty| {
        lus_kernel::size::no_size(&mut kernel, &lus_kernel::typing::Context::new(), &ty, &[])
    });
    assert_eq!(answer, Ok(false));
}

#[test]
fn a_constructor_whose_first_equation_is_open_fits_whatever_follows() {
    let mut fx = Fx::new();
    let stuck = stuck(&mut fx);
    // Under [k]: the scrutinee has the type `U(f(k), zero)`. For `d2`,
    // `f(k) = succ(c)` is open, and `zero = 1` after it is not read.
    let cx = nats(&fx, 1);
    let f_k = Value::new(ValueKind::Global(
        stuck.f,
        vec![lus_kernel::value::Elim::App(vec![Value::var(Lvl(0))])],
    ));
    let ty = Value::new(ValueKind::TypeCon(stuck.ty, vec![f_k, nat_value(0)]));
    for ctor in [stuck.d1, stuck.d2] {
        match fit(&fx, &cx, &ty, ctor) {
            Fit::Fits(bindings) => assert!(bindings.is_empty()),
            Fit::NoFit => panic!("an open first equation keeps the constructor"),
        }
    }
}

/// `function (k: Nat, * u: U(f(k), zero)) -> Nat { match u { d1(a) => zero,
/// d2(c) => zero } }`, or with the `d1` branch alone.
fn on_stuck(both: bool) -> (Fx, GlobalId, CtorId) {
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
    let body = fx.here(body);
    let value = fx.b.lam(&[k, u], body);
    let global = fx.define("on_stuck", ty, value, false);
    (fx, global, stuck.d2)
}

#[test]
fn a_match_keeps_the_branch_of_a_constructor_whose_first_equation_is_open() {
    let (fx, global, _) = on_stuck(true);
    accepted(&fx, global);
    let (fx, global, d2) = on_stuck(false);
    refused(&fx, global, Why::Coverage(d2));
}
