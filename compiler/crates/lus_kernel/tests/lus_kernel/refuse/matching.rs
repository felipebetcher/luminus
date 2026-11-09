//! `match`, decided holes and the cells of a `Join`: the branches are exactly
//! the constructors that fit (`lang.md` 2.6), each has the motive at its
//! constructor, the evidence of a hole proves its goal (section 3), and a
//! `Join` names the fields that occupy a cell (2.10, 3.3).

use lus_core::testing::Arm;
use lus_kernel::Why;
use lus_term::arith::certificate::{Certificate, EndAt, FactRef};
use lus_term::ids::{CtorId, GlobalId, TermId};
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use num_bigint::BigUint;

use crate::fixture::{Case, Fx, shift};

/// The certificate of a closed goal whose negation is one fact with no
/// unknown and a constant below zero: `NaturalLess(2, 3)` is negated as
/// `3 - 3 - 1 >= 0`.
fn at_once() -> Certificate {
    Certificate::End(EndAt::Negative(FactRef::Problem(0)))
}

/// `function (free n: Natural) -> Natural { match n { zero => zero, successor(predecessor) => predecessor } }`,
/// with the branches a test chose and the `match` at `HERE`.
fn on_nat(fx: &mut Fx, branches: &[CtorId]) -> GlobalId {
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let ty = fx.b.pi(&[n], nat);
    let arms: Vec<(CtorId, TermId)> = branches
        .iter()
        .map(|&ctor| {
            // A `zero` branch stands under [n], a `successor` branch under
            // [n, pred].
            let body = if ctor == fx.zero {
                fx.ctor(fx.zero)
            } else {
                fx.var(0)
            };
            (ctor, body)
        })
        .collect();
    let scrutinee = fx.var(0);
    // The motive stands under [n, scrutinee].
    let motive = fx.nat_ty();
    let body = fx.b.match_on(scrutinee, fx.nat, motive, &arms);
    let body = fx.with_eq(body, nat);
    let body = fx.here(body);
    let value = fx.b.lam(&[n], body);
    fx.define("f", ty, value, false)
}

// ---- every constructor that fits has a branch -------------------------------

/// `match n { zero => zero }` against both branches.
fn missing(broken: bool) -> Case {
    let mut fx = Fx::new();
    let branches = if broken {
        vec![fx.zero]
    } else {
        vec![fx.zero, fx.succ]
    };
    let f = on_nat(&mut fx, &branches);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_match_with_no_branch_for_a_constructor_that_fits_is_refused() {
    let case = missing(true);
    let succ = case.fx.succ;
    case.refused(Why::Coverage(succ));
}

#[test]
fn a_match_with_a_branch_for_each_constructor_passes() {
    missing(false).accepted();
}

// ---- no constructor that does not fit has a branch ---------------------------

/// `Count = type Count(n: Natural) { at_zero: Count(zero); at_succ(k: Natural):
/// Count(succ(k)); };` and `function (n: Natural, * c: Count(succ(n))) -> Natural`,
/// whose `match c` has an `at_zero` branch, against one with `at_succ` only.
/// `zero` never unifies with `successor(n)`.
fn not_fitting(broken: bool) -> (Case, CtorId) {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let index = fx.erased("n", nat);
    let count = fx.b.declare_type("Count", &[], &[index]);
    let zero = fx.ctor(fx.zero);
    let at_zero = fx.b.declare_ctor(count, "at_zero", &[], &[zero]);
    let k = fx.erased("k", nat);
    let k_in_result = fx.var(0);
    let succ_k = fx.succ_of(k_in_result);
    let at_succ = fx.b.declare_ctor(count, "at_succ", &[k], &[succ_k]);

    let n = fx.erased("n", nat);
    // `c` stands under [n].
    let n_in_c = fx.var(0);
    let succ_n = fx.succ_of(n_in_c);
    let count_succ_n = fx.type_app(count, &[succ_n]);
    let c = fx.many("c", count_succ_n);
    let ty = fx.b.pi(&[n, c], nat);
    let mut arms = Vec::new();
    if broken {
        // Under [n, c].
        let body = fx.ctor(fx.zero);
        arms.push((at_zero, body));
    }
    // Under [n, c, k].
    let body = fx.ctor(fx.zero);
    arms.push((at_succ, body));
    let scrutinee = fx.var(0);
    let motive = fx.nat_ty();
    let body = fx.b.match_on(scrutinee, count, motive, &arms);
    // The scrutinee's type stands under [n, c].
    let n_in_type = fx.var(1);
    let succ_n = fx.succ_of(n_in_type);
    let scrutinee_ty = fx.type_app(count, &[succ_n]);
    let body = fx.with_eq(body, scrutinee_ty);
    let body = fx.here(body);
    let value = fx.b.lam(&[n, c], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    (fx.case(info, f), at_zero)
}

#[test]
fn a_branch_for_a_constructor_that_does_not_fit_is_refused() {
    let (case, at_zero) = not_fitting(true);
    case.refused(Why::Coverage(at_zero));
}

#[test]
fn a_match_with_only_the_constructor_that_fits_passes() {
    not_fitting(false).0.accepted();
}

// ---- one branch for each constructor ----------------------------------------

/// `match n { zero => zero, zero => zero, successor(predecessor) => predecessor }` against one
/// `zero` branch.
fn twice(broken: bool) -> Case {
    let mut fx = Fx::new();
    let branches = if broken {
        vec![fx.zero, fx.zero, fx.succ]
    } else {
        vec![fx.zero, fx.succ]
    };
    let f = on_nat(&mut fx, &branches);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn two_branches_for_one_constructor_are_refused() {
    let case = twice(true);
    let zero = case.fx.zero;
    case.refused(Why::Coverage(zero));
}

#[test]
fn one_branch_for_each_constructor_passes() {
    twice(false).accepted();
}

// ---- a catch-all stands for a constructor ------------------------------------

/// `Bool = type { no; yes; };` and `function (free b: Bool) -> Bool { match b {
/// no => yes, yes => no, other => other } }`, against the same `match`
/// with no `yes` branch, where the catch-all stands for `yes`. With both
/// branches the catch-all can never be taken (`lang.md` 2.6).
fn catch_all(broken: bool) -> (Case, CtorId) {
    let mut fx = Fx::new();
    let boolean = fx.b.declare_type("Bool", &[], &[]);
    let no = fx.b.declare_ctor(boolean, "no", &[], &[]);
    let yes = fx.b.declare_ctor(boolean, "yes", &[], &[]);
    let bool_ty = fx.b.type_con(boolean);
    let b = fx.many("b", bool_ty);
    let ty = fx.b.pi(&[b], bool_ty);
    // Every branch stands under [b]; the catch-all names the scrutinee.
    let yes_value = fx.ctor(yes);
    let no_value = fx.ctor(no);
    let mut arms = vec![Arm {
        ctor: Some(no),
        names: &[],
        body: yes_value,
    }];
    if broken {
        arms.push(Arm {
            ctor: Some(yes),
            names: &[],
            body: no_value,
        });
    }
    let other = fx.var(0);
    let scrutinee = fx.var(0);
    let motive = fx.b.type_con(boolean);
    let body =
        fx.b.match_full(scrutinee, Some(boolean), "b", motive, &arms, Some(other));
    let body = fx.with_eq(body, bool_ty);
    let body = fx.here(body);
    let value = fx.b.lam(&[b], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    (fx.case(info, f), yes)
}

#[test]
fn a_catch_all_that_no_constructor_reaches_is_refused() {
    let (case, yes) = catch_all(true);
    case.refused(Why::Coverage(yes));
}

#[test]
fn a_catch_all_that_stands_for_a_constructor_passes() {
    let (case, _) = catch_all(false);
    case.accepted();
}

// ---- a branch has the motive at its constructor -----------------------------

/// `function (free n: Natural) -> AtMost(n, n) { match n as s return AtMost(s, s) {
/// zero => at_most_reflexive(zero), succ(p) => at_most_reflexive(p) } }`, against the branch
/// `at_most_reflexive(successor(p))`. The motive at `successor(p)` is `AtMost(successor(p),
/// successor(p))`.
fn branch_type(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let n_in_result = fx.var(0);
    let result = fx.at_most_of(n_in_result, n_in_result);
    let ty = fx.b.pi(&[n], result);
    // The motive stands under [n, s].
    let s = fx.var(0);
    let motive = fx.at_most_of(s, s);
    // Under [n].
    let zero = fx.ctor(fx.zero);
    let zero_body = fx.ctor_app(fx.at_most_reflexive, &[zero]);
    // Under [n, p].
    let p = fx.var(0);
    let succ_body = if broken {
        fx.ctor_app(fx.at_most_reflexive, &[p])
    } else {
        let succ_p = fx.succ_of(p);
        fx.ctor_app(fx.at_most_reflexive, &[succ_p])
    };
    let succ_body = fx.here(succ_body);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
    let body = fx.with_eq(body, nat);
    let value = fx.b.lam(&[n], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_branch_that_has_not_the_motive_at_its_constructor_is_refused() {
    branch_type(true).refused(Why::Mismatch);
}

#[test]
fn a_branch_that_has_the_motive_at_its_constructor_passes() {
    branch_type(false).accepted();
}

// ---- a branch has the hypothesis of its constructor --------------------------

/// What the `successor` branch of [`hypothesis`] has as hypotheses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Given {
    /// `Equal(Natural, n, successor(predecessor))`, its own.
    Own,
    /// `Equal(Natural, n, zero)`, the one of the other constructor.
    OtherCtor,
    /// `Equal(Natural, predecessor, successor(predecessor))`, about another value than the scrutinee.
    OtherValue,
    /// None.
    Nothing,
    /// Its own, twice.
    Twice,
}

/// `function (free n: Natural) -> Natural { match n { zero => zero, successor(predecessor) => predecessor }
/// }` with the `zero` branch given its own hypothesis and the `succ` branch
/// given what `given` says. Every branch has the hypothesis `Equal(e,
/// .C(fields))` between the scrutinee and its constructor (`lang.md` 2.6).
/// The hypothesis a test breaks is at `HERE`, and so is the `match`.
fn hypothesis(given: Given) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let ty = fx.b.pi(&[n], nat);
    let zero = fx.ctor(fx.zero);
    // Under [n, pred, same].
    let pred = fx.var(1);
    let scrutinee = fx.var(0);
    let body =
        fx.b.match_on(scrutinee, fx.nat, nat, &[(fx.zero, zero), (fx.succ, pred)]);
    // The hypothesis of `zero`, under [n].
    let n_in_zero = fx.var(0);
    let own_zero = fx.eq_of(nat, n_in_zero, zero);
    let own_zero = fx.erased("same", own_zero);
    let body = fx.b.with_hypotheses(body, 0, &[own_zero]);
    // The hypotheses of `successor`, under [n, pred], and a second one under
    // [n, pred, same].
    let n_in_succ = fx.var(1);
    let pred_in_succ = fx.var(0);
    let succ_pred = fx.succ_of(pred_in_succ);
    let own = fx.eq_of(nat, n_in_succ, succ_pred);
    let list = match given {
        Given::Own => vec![fx.erased("same", own)],
        Given::OtherCtor => {
            let other = fx.eq_of(nat, n_in_succ, zero);
            let other = fx.here(other);
            vec![fx.erased("same", other)]
        }
        Given::OtherValue => {
            let other = fx.eq_of(nat, pred_in_succ, succ_pred);
            let other = fx.here(other);
            vec![fx.erased("same", other)]
        }
        Given::Nothing => Vec::new(),
        Given::Twice => {
            let n_later = fx.var(2);
            let pred_later = fx.var(1);
            let succ_later = fx.succ_of(pred_later);
            let again = fx.eq_of(nat, n_later, succ_later);
            vec![fx.erased("same", own), fx.erased("again", again)]
        }
    };
    let body = fx.b.with_hypotheses(body, 1, &list);
    // With one hypothesis fewer, `predecessor` is index 0.
    let body = if given == Given::Nothing {
        let pred = fx.var(0);
        let zero = fx.ctor(fx.zero);
        let n_in_zero = fx.var(0);
        let own_zero = fx.eq_of(nat, n_in_zero, zero);
        let own_zero = fx.erased("same", own_zero);
        let scrutinee = fx.var(0);
        let bare =
            fx.b.match_on(scrutinee, fx.nat, nat, &[(fx.zero, zero), (fx.succ, pred)]);
        fx.b.with_hypotheses(bare, 0, &[own_zero])
    } else {
        body
    };
    let body = fx.here(body);
    let value = fx.b.lam(&[n], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_branch_with_the_hypothesis_of_its_constructor_passes() {
    hypothesis(Given::Own).accepted();
}

#[test]
fn a_branch_whose_hypothesis_names_another_constructor_is_refused() {
    hypothesis(Given::OtherCtor).refused(Why::Mismatch);
}

#[test]
fn a_branch_whose_hypothesis_is_about_another_value_is_refused() {
    hypothesis(Given::OtherValue).refused(Why::Mismatch);
}

#[test]
fn a_branch_with_no_hypothesis_is_refused() {
    hypothesis(Given::Nothing).refused(Why::Malformed);
}

#[test]
fn a_branch_with_a_hypothesis_too_many_is_refused() {
    hypothesis(Given::Twice).refused(Why::Malformed);
}

// ---- an open equation is a hypothesis --------------------------------------

/// What the branch of [`open_equation`] has as hypotheses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Open {
    /// The open equation and the one after it.
    Kept,
    /// The `Equal` between the scrutinee and the constructor, which would
    /// equate values of two types, in the place of the open equation.
    CtorEq,
    /// The open equation alone.
    Dropped,
}

/// `f: function (x: Natural) -> Natural` with no body, `Two = type Two(i: Natural, j:
/// Natural) { mk(c: Natural): Two(succ(c), 1); }`, and `function (k: Natural, * t:
/// Two(f(k), zero)) -> Natural { match t { mk(c) => zero } }`. `f(k) = succ(c)`
/// is open, so the branch is required and its hypotheses are that equation
/// and `zero = 1` after it, not the `Equal` of the scrutinee and `mk(c)`
/// (`lang.md` 2.6).
fn open_equation(given: Open) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.many("x", nat);
    let f_ty = fx.b.pi(&[x], nat);
    let f = fx.declare("f", f_ty, None, GlobalKind::Extern, true);
    let i = fx.erased("i", nat);
    let j = fx.erased("j", nat);
    let two = fx.b.declare_type("Two", &[], &[i, j]);
    let c = fx.erased("c", nat);
    let c_var = fx.var(0);
    let succ_c = fx.succ_of(c_var);
    let one = fx.lit(1);
    let mk = fx.b.declare_ctor(two, "mk", &[c], &[succ_c, one]);

    let k = fx.erased("k", nat);
    let k_in_t = fx.var(0);
    let f_k = fx.call(f, &[k_in_t]);
    let zero = fx.ctor(fx.zero);
    let t_ty = fx.type_app(two, &[f_k, zero]);
    let t = fx.many("t", t_ty);
    let ty = fx.b.pi(&[k, t], nat);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(scrutinee, two, nat, &[(mk, zero)]);
    // Under [k, t, c], then [k, t, c, h].
    let k_in_branch = fx.var(2);
    let f_k_branch = fx.call(f, &[k_in_branch]);
    let c_in_branch = fx.var(0);
    let succ_c_branch = fx.succ_of(c_in_branch);
    let open = fx.eq_of(nat, f_k_branch, succ_c_branch);
    let after = fx.eq_of(nat, zero, one);
    let list = match given {
        Open::Kept => vec![fx.erased("h", open), fx.erased("same", after)],
        Open::Dropped => vec![fx.erased("h", open)],
        Open::CtorEq => {
            let t_in_branch = fx.var(1);
            let t_ty_branch = shift(&mut fx.b, t_ty, 2);
            let taken = fx.ctor_app(mk, &[c_in_branch]);
            let taken = fx.here(taken);
            let whole = fx.eq_of(t_ty_branch, t_in_branch, taken);
            vec![fx.erased("whole", whole), fx.erased("same", after)]
        }
    };
    let body = fx.b.with_hypotheses(body, 0, &list);
    let body = fx.here(body);
    let value = fx.b.lam(&[k, t], body);
    let g = fx.define("g", ty, value, false);
    let info = fx.info();
    fx.case(info, g)
}

#[test]
fn a_branch_with_the_open_equation_and_the_ones_after_it_passes() {
    open_equation(Open::Kept).accepted();
}

#[test]
fn a_branch_that_drops_an_equation_after_the_open_one_is_refused() {
    open_equation(Open::Dropped).refused(Why::Malformed);
}

#[test]
fn a_branch_whose_equation_stayed_open_with_the_eq_of_its_constructor_is_refused() {
    open_equation(Open::CtorEq).refused(Why::Mismatch);
}

// ---- an equation of two types is no hypothesis ------------------------------

/// What the branch of [`two_types`] has as hypotheses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stopped {
    /// The open equation alone.
    Short,
    /// The open equation, the one whose sides have two types, and the one
    /// the K rule dropped.
    Long,
    /// The open equation and the one the K rule dropped, skipping the one of
    /// two types.
    Skipping,
}

/// `plus: function (a: Natural, b: Natural) -> Natural` with no body, `Tag = type Tag(n:
/// Natural) { tag(k: Natural): Tag(succ(k)); }`, `Pair = type Pair(n: Natural, t:
/// Tag(n), j: Natural) { mk(m: Natural): Pair(succ(m), tag(m), 1); }`, and
/// `function (a: Natural, b: Natural, t: Tag(plus(a, b)), * x: Pair(plus(a, b), t,
/// 1)) -> Natural { match x { mk(m) => zero } }`. `plus(a, b) = succ(m)` is
/// open; `t = tag(m)` after it has `Tag(plus(a, b))` on one side and
/// `Tag(successor(m))` on the other, so it is left and dropped as a
/// hypothesis, and `1 = 1` after it is dropped by the K rule (`lang.md` 2.6).
/// The `match` is at `HERE`.
fn two_types(given: Stopped) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let a = fx.erased("a", nat);
    let b = fx.erased("b", nat);
    let plus_ty = fx.b.pi(&[a, b], nat);
    let plus = fx.declare("plus", plus_ty, None, GlobalKind::Extern, true);
    let n = fx.erased("n", nat);
    let tag = fx.b.declare_type("Tag", &[], &[n]);
    let k = fx.erased("k", nat);
    let k_var = fx.var(0);
    let succ_k = fx.succ_of(k_var);
    let tag_ctor = fx.b.declare_ctor(tag, "tag", &[k], &[succ_k]);
    // The indices of `Pair`: `n`, then `t: Tag(n)` under [n], then `j`.
    let n = fx.erased("n", nat);
    let n_in_t = fx.var(0);
    let tag_n = fx.type_app(tag, &[n_in_t]);
    let t_index = fx.erased("t", tag_n);
    let j = fx.erased("j", nat);
    let pair = fx.b.declare_type("Pair", &[], &[n, t_index, j]);
    let m = fx.erased("m", nat);
    let m_var = fx.var(0);
    let succ_m = fx.succ_of(m_var);
    let tag_m = fx.ctor_app(tag_ctor, &[m_var]);
    let one = fx.lit(1);
    let mk = fx.b.declare_ctor(pair, "mk", &[m], &[succ_m, tag_m, one]);

    // The parameters: [a, b, t, x], each under the ones before it.
    let a = fx.erased("a", nat);
    let b = fx.erased("b", nat);
    let a_in_t = fx.var(1);
    let b_in_t = fx.var(0);
    let sum_in_t = fx.call(plus, &[a_in_t, b_in_t]);
    let t_ty = fx.type_app(tag, &[sum_in_t]);
    let t = fx.erased("t", t_ty);
    let a_in_x = fx.var(2);
    let b_in_x = fx.var(1);
    let sum_in_x = fx.call(plus, &[a_in_x, b_in_x]);
    let t_in_x = fx.var(0);
    let zero = fx.ctor(fx.zero);
    let one_in_x = fx.lit(1);
    let x_ty = fx.type_app(pair, &[sum_in_x, t_in_x, one_in_x]);
    let x = fx.many("x", x_ty);
    let ty = fx.b.pi(&[a, b, t, x], nat);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(scrutinee, pair, nat, &[(mk, zero)]);
    let x_ty_here = shift(&mut fx.b, x_ty, 1);
    let body = fx.traced(body, x_ty_here);
    // The first hypothesis stands under [a, b, t, x, m].
    let a_in_h = fx.var(4);
    let b_in_h = fx.var(3);
    let m_in_h = fx.var(0);
    let sum_in_h = fx.call(plus, &[a_in_h, b_in_h]);
    let succ_m_h = fx.succ_of(m_in_h);
    let open = fx.eq_of(nat, sum_in_h, succ_m_h);
    let open = fx.erased("h", open);
    // The equation of two types, under [a, b, t, x, m, h].
    let a_later = fx.var(5);
    let b_later = fx.var(4);
    let sum_later = fx.call(plus, &[a_later, b_later]);
    let tag_sum = fx.type_app(tag, &[sum_later]);
    let t_later = fx.var(3);
    let m_later = fx.var(1);
    let tag_m_later = fx.ctor_app(tag_ctor, &[m_later]);
    let two = fx.eq_of(tag_sum, t_later, tag_m_later);
    let two = fx.erased("two", two);
    // `1 = 1`, dropped by the K rule, holds no variable, so it reads the
    // same at any depth.
    let one_again = fx.lit(1);
    let last = fx.eq_of(nat, one_again, one);
    let last = fx.erased("last", last);
    let list = match given {
        Stopped::Short => vec![open],
        Stopped::Long => vec![open, two, last],
        Stopped::Skipping => vec![open, last],
    };
    let body = fx.b.with_hypotheses(body, 0, &list);
    let body = fx.here(body);
    let value = fx.b.lam(&[a, b, t, x], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_branch_that_drops_an_equation_of_two_types_passes() {
    two_types(Stopped::Short).accepted();
}

#[test]
fn a_branch_that_keeps_an_equation_of_two_types_is_refused() {
    two_types(Stopped::Long).refused(Why::Malformed);
}

#[test]
fn a_branch_that_keeps_an_equation_the_k_rule_dropped_is_refused() {
    two_types(Stopped::Skipping).refused(Why::Malformed);
}

// ---- a hypothesis is erased ---------------------------------------------------

/// `keep: function (a: ghost Bool, b: ghost Bool, linear p: Equal(Bool, a, b)) -> u64 { 0
/// }`, `neg: function (x: Bool) -> Bool { match x { yes => no, no => yes }
/// }`, and `function (free c: Bool) -> u64 { match neg(c) { yes =>
/// keep(neg(c), yes, same), no => 0 } }`, `same` the hypothesis of the
/// branch, against `ghost p`. A hypothesis is an erased binder, counted at `ghost`
/// (`lang.md` 2.6), so it may be passed at a `ghost` parameter and not at a `linear`
/// one, which uses its argument once at runtime. The use is at `HERE`. The
/// scrutinee is a call, which no branch refines, so `negation(c)` in the body is
/// the value the hypothesis speaks of.
///
/// With `named`, the scrutinee is `c` itself, in the `match`, in the
/// hypothesis `Equal(Bool, c, yes)` and in the call `keep(c, yes, same)`. The
/// hypothesis is checked where `c` is the value it had, and read in the
/// body, where `c` is `yes`, as the call reads it: `Equal(Bool, yes, yes)`.
fn hypothesis_at_runtime(runtime: bool, named: bool) -> Case {
    let mut fx = Fx::new();
    let boolean = fx.b.type_con(fx.boolean);
    let u64 = fx.u64_ty();
    let a = fx.erased("a", boolean);
    let b = fx.erased("b", boolean);
    let a_in_p = fx.var(1);
    let b_in_p = fx.var(0);
    let same_ty = fx.eq_of(boolean, a_in_p, b_in_p);
    let p = if runtime {
        fx.one("p", same_ty)
    } else {
        fx.erased("p", same_ty)
    };
    let keep_ty = fx.b.pi(&[a, b, p], u64);
    let nothing = fx.u64_lit(0);
    let keep_value = fx.b.lam(&[a, b, p], nothing);
    let keep = fx.define("keep", keep_ty, keep_value, false);

    let x = fx.many("x", boolean);
    let neg_ty = fx.b.pi(&[x], boolean);
    let x_var = fx.var(0);
    let (to_no, to_yes) = (fx.ctor(fx.no), fx.ctor(fx.yes));
    let flipped = fx.b.match_on(
        x_var,
        fx.boolean,
        boolean,
        &[(fx.yes, to_no), (fx.no, to_yes)],
    );
    let flipped = fx.with_eq(flipped, boolean);
    let neg_value = fx.b.lam(&[x], flipped);
    let neg = fx.define("negation", neg_ty, neg_value, false);

    let c = fx.many("c", boolean);
    let ty = fx.b.pi(&[c], u64);
    // Each body stands under [c, same].
    let c_in_yes = fx.var(1);
    let negated = match named {
        true => c_in_yes,
        false => fx.call(neg, &[c_in_yes]),
    };
    let yes = fx.ctor(fx.yes);
    let same = fx.var(0);
    let same = fx.here(same);
    let yes_body = fx.call(keep, &[negated, yes, same]);
    let no_body = fx.u64_lit(0);
    let c_var = fx.var(0);
    let scrutinee = match named {
        true => c_var,
        false => fx.call(neg, &[c_var]),
    };
    let mut body = fx.b.match_on(
        scrutinee,
        fx.boolean,
        u64,
        &[(fx.yes, yes_body), (fx.no, no_body)],
    );
    // Each hypothesis stands under [c].
    for (at, ctor) in [(0, fx.yes), (1, fx.no)] {
        let c_in_h = fx.var(0);
        let negated = match named {
            true => c_in_h,
            false => fx.call(neg, &[c_in_h]),
        };
        let taken = fx.ctor(ctor);
        let own = fx.eq_of(boolean, negated, taken);
        let own = fx.erased("same", own);
        body = fx.b.with_hypotheses(body, at, &[own]);
    }
    let value = fx.b.lam(&[c], body);
    let f = fx.define("f", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_hypothesis_of_a_branch_passed_at_runtime_is_refused() {
    hypothesis_at_runtime(true, false).refused(Why::Marks);
}

#[test]
fn a_hypothesis_of_a_branch_passed_where_it_is_erased_passes() {
    hypothesis_at_runtime(false, false).accepted();
}

#[test]
fn a_hypothesis_on_a_named_scrutinee_is_read_on_its_refinement_in_the_body() {
    hypothesis_at_runtime(false, true).accepted();
}

#[test]
fn a_hypothesis_on_a_named_scrutinee_passed_at_runtime_is_refused() {
    hypothesis_at_runtime(true, true).refused(Why::Marks);
}

// ---- a decided hole carries evidence ----------------------------------------

/// `lt_two_three: NaturalLess(2, 3) = _;` with no certificate, against the one that
/// ends at the negated goal.
fn no_evidence(broken: bool) -> Case {
    let mut fx = Fx::new();
    // The kernel computes `2 < 3` to the prelude's `Unit`, a claim (`lang.md`
    // 1.3, 3.1), so the lemma is erased by its type. The fixture's `Unit`
    // runs, so here the prelude's `Unit` and `Empty` are its two claims.
    let (holds, fails) = (fx.holds, fx.fails);
    let builtins = fx.b.signature.builtins_mut();
    builtins.set(Known::PreludeUnit, Found::Type(holds));
    builtins.set(Known::PreludeEmpty, Found::Type(fails));
    let two = fx.lit(2);
    let three = fx.lit(3);
    let goal = fx.lt_of(two, three);
    let evidence = if broken {
        None
    } else {
        Some(fx.refuted(goal, &[], at_once()))
    };
    let hole = fx.decided(goal, &[], evidence);
    let hole = fx.here(hole);
    let lemma = fx.define("lt_two_three", goal, hole, true);
    let info = fx.info();
    fx.case(info, lemma)
}

#[test]
fn a_decided_hole_with_no_evidence_is_refused() {
    no_evidence(true).refused(Why::Unproved);
}

#[test]
fn a_decided_hole_with_its_certificate_passes() {
    no_evidence(false).accepted();
}

// ---- the goal of a hole is a type where the hole stands -----------------------

/// A hole whose goal names a term that has its type only under what a
/// `match` refined (`lang.md` 2.6, 3.1):
///
/// ```text
/// pick = function (m: Natural, n: Natural, p: Eq(Natural, m, n)) -> Type { Natural };
/// lemma = function (a: Natural, b: Natural, e: Eq(Natural, a, b)) -> NaturalLessOrEqual(a, a) {
///     match e { refl => hole(a, b, e, a) }
/// };
/// ```
///
/// The goal of the hole is `NaturalLessOrEqual(a, a)` under `a`, `b`, `e` and
/// `k: pick(a, b, refl(Natural, a))`. `refl(Natural, a)` is an `Equal(Natural, a, b)` in
/// the branch, where `b` is `a`, and nowhere else: with `outside`, the hole
/// stands in place of the `match`. That proof is at `HERE`.
fn goal_under_a_refinement(outside: bool) -> Case {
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
    // pick, whose body is under [m, n, p].
    let m = fx.erased("m", nat);
    let n = fx.erased("n", nat);
    let (m_in_p, n_in_p) = (fx.var(1), fx.var(0));
    let p_ty = fx.eq_of(nat, m_in_p, n_in_p);
    let p = fx.erased("p", p_ty);
    let sort = fx.sort();
    let pick_ty = fx.b.pi(&[m, n, p], sort);
    let pick_value = fx.b.lam(&[m, n, p], nat);
    let pick = fx.define("pick", pick_ty, pick_value, true);

    let a = fx.erased("a", nat);
    let b = fx.erased("b", nat);
    let (a_in_e, b_in_e) = (fx.var(1), fx.var(0));
    let e_ty = fx.eq_of(nat, a_in_e, b_in_e);
    let e = fx.erased("e", e_ty);
    // `k` stands under [a, b, e].
    let (a_in_k, b_in_k) = (fx.var(2), fx.var(1));
    let proof = fx.ctor_app(refl, &[nat, a_in_k]);
    let proof = fx.here(proof);
    let k_ty = fx.call(pick, &[a_in_k, b_in_k, proof]);
    let k = fx.erased("k", k_ty);
    // The goal stands under [a, b, e, k], and its negation is `-1 >= 0`.
    let a_in_goal = fx.var(3);
    let conclusion = fx.le_of(a_in_goal, a_in_goal);
    let goal = fx.b.pi(&[a, b, e, k], conclusion);
    let hole = fx.decided_refuted(goal, &[], at_once());
    // The call stands under [a, b, e].
    let (a_arg, b_arg, e_arg) = (fx.var(2), fx.var(1), fx.var(0));
    let call = fx.b.app(hole, &[a_arg, b_arg, e_arg, a_arg]);
    let body = if outside {
        call
    } else {
        // The motive stands under [a, b, e, scrutinee].
        let a_in_motive = fx.var(3);
        let motive = fx.le_of(a_in_motive, a_in_motive);
        let matched = fx.b.match_on(e_arg, eq, motive, &[(refl, call)]);
        // The type of the scrutinee stands where the `match` does.
        let (a_here, b_here) = (fx.var(2), fx.var(1));
        let scrutinee_ty = fx.eq_of(nat, a_here, b_here);
        fx.with_eq(matched, scrutinee_ty)
    };
    let a_in_result = fx.var(2);
    let result = fx.le_of(a_in_result, a_in_result);
    let ty = fx.b.pi(&[a, b, e], result);
    let value = fx.b.lam(&[a, b, e], body);
    let lemma = fx.define("lemma", ty, value, true);
    let info = fx.info();
    fx.case(info, lemma)
}

#[test]
fn the_goal_of_a_hole_is_a_type_under_what_a_match_around_it_refined() {
    goal_under_a_refinement(false).accepted();
}

#[test]
fn the_goal_of_a_hole_that_is_no_type_where_the_hole_stands_is_refused() {
    goal_under_a_refinement(true).refused(Why::Mismatch);
}

// ---- the certificate refutes the negation of its own goal -------------------

/// `function (x: Natural, y: Natural, h: NaturalLessOrEqual(x, y)) -> NaturalLessOrEqual(y, x)`, decided with the
/// certificate of `NaturalLessOrEqual(x, y)`, against the goal `NaturalLessOrEqual(x, y)` it was made for.
/// The certificate adds the hypothesis `y - x >= 0` to the negated goal:
/// `x - y - 1 >= 0` gives `-1 >= 0`, while `y - x - 1 >= 0` gives
/// `2y - 2x - 1 >= 0`, which ends nothing.
fn other_goal(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let x = fx.erased("x", nat);
    let y = fx.erased("y", nat);
    // `h` stands under [x, y].
    let x_in_h = fx.var(1);
    let y_in_h = fx.var(0);
    let le_x_y = fx.le_of(x_in_h, y_in_h);
    let h = fx.erased("h", le_x_y);
    // The goal stands under [x, y, h].
    let x_in_goal = fx.var(2);
    let y_in_goal = fx.var(1);
    let conclusion = if broken {
        fx.le_of(y_in_goal, x_in_goal)
    } else {
        fx.le_of(x_in_goal, y_in_goal)
    };
    let goal = fx.b.pi(&[x, y, h], conclusion);
    let h_in_goal = fx.var(0);
    let one = BigUint::from(1u32);
    let certificate = Certificate::Add {
        parts: vec![
            (FactRef::Problem(0), one.clone()),
            (FactRef::Problem(1), one),
        ],
        then: Box::new(Certificate::End(EndAt::Negative(FactRef::Derived(0)))),
    };
    let hole = fx.decided_refuted(goal, &[h_in_goal], certificate);
    let hole = fx.here(hole);
    let lemma = fx.define("le_lemma", goal, hole, true);
    let info = fx.info();
    fx.case(info, lemma)
}

#[test]
fn the_certificate_of_another_goal_is_refused() {
    other_goal(true).refused(Why::Evidence);
}

#[test]
fn the_certificate_of_its_own_goal_passes() {
    other_goal(false).accepted();
}

// ---- a Lexicographic case owes what it says -------------------------------------------

/// `Lexicographic(Natural, Natural, NaturalLess, NaturalLess, (2, 1), (3, 5))`, proved by its second case, whose
/// fields are holes of `Equal(Natural, 2, 3)`, which cannot be proved, and of
/// `NaturalLess(1, 5)`, against its first case, whose field is a hole of `NaturalLess(2, 3)`
/// (`lang.md` 2.8). The proof is the constructor, typed as any term.
fn lex_case(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let first = fx.many("first", nat);
    let second = fx.many("second", nat);
    let pair = fx.b.tuple_ty(&[first, second]);
    let two = fx.lit(2);
    let one = fx.lit(1);
    let small = fx.b.tuple(pair, &[two, one]);
    let three = fx.lit(3);
    let five = fx.lit(5);
    let big = fx.b.tuple(pair, &[three, five]);
    let less = fx.b.global(fx.lt);
    let args = [nat, nat, less, less, small, big];
    let goal = fx.type_app(fx.lex, &args);
    let lt = |fx: &mut Fx, m: TermId, n: TermId| {
        let head = fx.b.global(fx.lt);
        fx.b.app(head, &[m, n])
    };
    let (ctor, fields) = if broken {
        let eq =
            fx.b.signature
                .builtins()
                .type_con(Known::PreludeEqual)
                .unwrap_or_else(|| panic!("`Equal` is declared"));
        let same = fx.type_app(eq, &[nat, two, three]);
        let smaller = lt(&mut fx, one, five);
        (fx.lex_second, vec![same, smaller])
    } else {
        (fx.lex_first, vec![lt(&mut fx, two, three)])
    };
    let mut terms = args.to_vec();
    for field in fields {
        let hole = fx.decided_refuted(field, &[], at_once());
        terms.push(fx.here(hole));
    }
    let head = fx.b.ctor(ctor);
    let proof = fx.b.app(head, &terms);
    let lemma = fx.define("goes_down", goal, proof, true);
    let info = fx.info();
    fx.case(info, lemma)
}

#[test]
fn a_lex_case_that_owes_a_false_goal_is_refused() {
    lex_case(true).refused(Why::Evidence);
}

#[test]
fn the_lex_case_that_holds_passes() {
    lex_case(false).accepted();
}

// ---- a field bound from a value held at `ghost` is no value in hand -----------------

/// `Word = Array(Byte, 8)`, `Pair = type { Pair(data: Word) }` and `f =
/// function (p: <mark> Pair) -> u64 { match p { Pair(data) => { proof:
/// Filled(Word, data) = held(Word, data); 0 } } }`. Held in the program, `p` is
/// a value in hand, and so is its field `data`: `held` proves it filled.
/// Held at `ghost`, nothing the pattern binds from it is in the program (rule 5
/// of `lang.md` 1.3): `data` is held at `ghost`, no value in hand, and a list of
/// contents nothing is known of (2.10). `held` is refused there.
fn held_of_a_field(written: lus_term::term::Written) -> (crate::tokens::Tk, GlobalId) {
    use lus_term::check::Kind;
    use lus_term::ids::Class;
    use lus_term::signature::GlobalKind;
    use lus_term::term::{SortClass, Unfold, Written};
    let mut tk = crate::tokens::Tk::new();
    let u64 = tk.t.u64_ty;
    let b = &mut tk.t.b;
    let many = b.sort_of(SortClass::Many);
    let byte = b.declare_global("Byte", many, None, Unfold::Transparent, GlobalKind::Extern);
    let byte_ty = b.global(byte);
    // Filled: function (T: Type, value: T) -> ghost Type
    let sort = b.sort();
    let t = b.erased("T", sort);
    let of = b.var(0);
    let value = b.erased("value", of);
    let zero = b.sort_of(SortClass::Zero);
    let ty = b.pi(&[t, value], zero);
    let filled = b.declare_global("Filled", ty, None, Unfold::Transparent, GlobalKind::Extern);
    // held: function (T: Type, value: T) -> Filled(T, value)
    let sort = b.sort();
    let t = b.erased("T", sort);
    let of = b.var(0);
    let value = b.erased("value", of);
    let head = b.global(filled);
    let (of, given) = (b.var(1), b.var(0));
    let said = b.app(head, &[of, given]);
    let ty = b.pi(&[t, value], said);
    let held = b.declare("held", ty);
    // Natural = type { Zero, Successor(pred: Self) }, the length of an array.
    let nat = b.declare_type("Natural", &[], &[]);
    let nat_ty = b.type_con(nat);
    let zero = b.declare_ctor(nat, "Zero", &[], &[]);
    let pred = b.written(Written::None, "predecessor", nat_ty);
    let succ = b.declare_ctor(nat, "Successor", &[pred], &[]);
    let builtins = b.signature.builtins_mut();
    builtins.set(Known::PreludeNatural, Found::Type(nat));
    builtins.set(Known::PreludeNaturalZero, Found::Ctor(zero));
    builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(succ));
    builtins.set(Known::PreludeByte, Found::Global(byte));
    builtins.set(Known::PreludeFilled, Found::Global(filled));
    builtins.set(Known::PreludeHeld, Found::Global(held));
    tk.kind(held, Kind::Erased);
    // Pair = type { Pair(data: Array(Byte, 8)) };
    // `Word = Array(Byte, 8)`, a definition the branch names.
    let b = &mut tk.t.b;
    let eight = b.nat_lit(8);
    let array = b.array(byte_ty, eight);
    let sort = b.sort();
    let word = tk.define("Word", sort, array, Kind::Erased);
    let b = &mut tk.t.b;
    let word = b.global(word);
    let pair = b.declare_type_of("Pair", &[], &[], Some(Class::Many));
    let data = b.written(Written::None, "data", word);
    let pair_of = b.declare_ctor(pair, "Pair", &[data], &[]);
    let pair_ty = b.type_con(pair);
    // The branch stands under [p, data], its rest under [p, data, proof].
    let head = b.global(filled);
    let field = b.var(0);
    let proof_ty = b.app(head, &[word, field]);
    let head = b.global(held);
    let field = b.var(0);
    let proof = b.app(head, &[word, field]);
    let proof = tk.here(proof);
    let rest = tk.lit(0);
    let branch = tk.binding(Written::None, "proof", proof_ty, proof, rest);
    let scrutinee = tk.var(0);
    let body = tk.match_on(scrutinee, pair, pair_ty, u64, &[(pair_of, branch)]);
    let p = tk.t.b.written(written, "p", pair_ty);
    let f = tk.function("f", &[p], u64, body, Kind::Runs);
    (tk, f)
}

#[test]
fn held_of_a_field_of_a_value_in_hand_passes() {
    held_of_a_field(lus_term::term::Written::None).0.accepted();
}

#[test]
fn held_of_a_field_bound_from_a_value_held_at_zero_is_refused() {
    let (tk, f) = held_of_a_field(lus_term::term::Written::Ghost);
    tk.refused(f, Why::Evidence);
}
