//! `match`, decided holes and the cells of a `Join`: the branches are exactly
//! the constructors that fit (`lang.md` 2.6), each has the motive at its
//! constructor, the evidence of a hole proves its goal (section 3), and a
//! `Join` names the fields that occupy a cell (2.10, 3.3).

use lus_core::arith::certificate::{Certificate, EndAt, FactRef};
use lus_core::ids::{CtorId, GlobalId, TermId, TypeConId};
use lus_core::store::{Evidence, LexCase};
use lus_core::testing::Arm;
use lus_kernel::Why;
use num_bigint::BigUint;

use crate::fixture::{Case, Fx};

/// The certificate of a closed goal whose negation is one fact with no
/// unknown and a constant below zero: `Lt(2, 3)` is negated as
/// `3 - 3 - 1 >= 0`.
fn at_once() -> Certificate {
    Certificate::End(EndAt::Negative(FactRef::Problem(0)))
}

/// `function (* n: Nat) -> Nat { match n { zero => zero, succ(pred) => pred } }`,
/// with the branches a test chose and the `match` at `HERE`.
fn on_nat(fx: &mut Fx, branches: &[CtorId]) -> GlobalId {
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let ty = fx.b.pi(&[n], nat);
    let arms: Vec<(CtorId, TermId)> = branches
        .iter()
        .map(|&ctor| {
            // A `zero` branch stands under [n], a `succ` branch under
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

/// `Count = type Count(n: Nat) { at_zero: Count(zero); at_succ(k: Nat):
/// Count(succ(k)); };` and `function (n: Nat, * c: Count(succ(n))) -> Nat`,
/// whose `match c` has an `at_zero` branch, against one with `at_succ` only.
/// `zero` never unifies with `succ(n)`.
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

/// `match n { zero => zero, zero => zero, succ(pred) => pred }` against one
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

/// `Bool = type { no; yes; };` and `function (* b: Bool) -> Bool { match b {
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

/// `function (* n: Nat) -> Le(n, n) { match n as s return Le(s, s) {
/// zero => le_refl(zero), succ(p) => le_refl(p) } }`, against the branch
/// `le_refl(succ(p))`. The motive at `succ(p)` is `Le(succ(p), succ(p))`.
fn branch_type(broken: bool) -> Case {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let n = fx.many("n", nat);
    let n_in_result = fx.var(0);
    let result = fx.le_of(n_in_result, n_in_result);
    let ty = fx.b.pi(&[n], result);
    // The motive stands under [n, s].
    let s = fx.var(0);
    let motive = fx.le_of(s, s);
    // Under [n].
    let zero = fx.ctor(fx.zero);
    let zero_body = fx.ctor_app(fx.le_refl, &[zero]);
    // Under [n, p].
    let p = fx.var(0);
    let succ_body = if broken {
        fx.ctor_app(fx.le_refl, &[p])
    } else {
        let succ_p = fx.succ_of(p);
        fx.ctor_app(fx.le_refl, &[succ_p])
    };
    let succ_body = fx.here(succ_body);
    let scrutinee = fx.var(0);
    let body = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, zero_body), (fx.succ, succ_body)],
    );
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

// ---- a decided hole carries evidence ----------------------------------------

/// `lt_two_three: Lt(2, 3) = _;` with no certificate, against the one that
/// ends at the negated goal.
fn no_evidence(broken: bool) -> Case {
    let mut fx = Fx::new();
    let two = fx.lit(2);
    let three = fx.lit(3);
    let goal = fx.lt_of(two, three);
    let evidence = if broken {
        None
    } else {
        Some(Evidence::Arithmetic(at_once()))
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

// ---- the certificate refutes the negation of its own goal -------------------

/// `function (x: Nat, y: Nat, h: Le(x, y)) -> Le(y, x)`, decided with the
/// certificate of `Le(x, y)`, against the goal `Le(x, y)` it was made for.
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
    let hole = fx.decided(goal, &[h_in_goal], Some(Evidence::Arithmetic(certificate)));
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

// ---- a Lex case owes what it says -------------------------------------------

/// `Lex(Nat, Nat, Lt, Lt, (2, 1), (3, 5))`, decided as its second case, which
/// owes `Eq(Nat, 2, 3)` and cannot be proved, against its first case, which
/// owes `Lt(2, 3)`.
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
    let goal = fx.type_app(fx.lex, &[nat, nat, less, less, small, big]);
    let case = if broken {
        LexCase::Second {
            same: at_once(),
            smaller: Evidence::Arithmetic(at_once()),
        }
    } else {
        LexCase::First(Evidence::Arithmetic(at_once()))
    };
    let hole = fx.decided(goal, &[], Some(Evidence::Lex(Box::new(case))));
    let hole = fx.here(hole);
    let lemma = fx.define("goes_down", goal, hole, true);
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

// ---- a NoSize goal holds by lang.md 3.3 --------------------------------------

/// `NoSize(u64)` decided as having no size, against `NoSize(Token)`. `u64` is
/// an `extern` and has a size; `Token` is an `axiom` and has none.
fn no_size(broken: bool) -> Case {
    let mut fx = Fx::new();
    let of = if broken {
        fx.u64_ty()
    } else {
        fx.b.global(fx.token)
    };
    let goal = fx.call(fx.no_size, &[of]);
    let hole = fx.decided(goal, &[], Some(Evidence::NoSize));
    let hole = fx.here(hole);
    let lemma = fx.define("flat", goal, hole, true);
    let info = fx.info();
    fx.case(info, lemma)
}

#[test]
fn no_size_of_a_type_with_a_size_is_refused() {
    no_size(true).refused(Why::Evidence);
}

#[test]
fn no_size_of_a_type_with_none_passes() {
    no_size(false).accepted();
}

// ---- the cells of a Join -----------------------------------------------------

/// `Rec = type { rec(* a: u64, tag: u64, * b: u64); }`. `tag` is erased, so
/// the fields that occupy a cell are `a` and `b`, fields 0 and 2.
fn record(fx: &mut Fx) -> TypeConId {
    let rec = fx.b.declare_type("Rec", &[], &[]);
    let u64 = fx.u64_ty();
    let a = fx.many("a", u64);
    let tag = fx.erased("tag", u64);
    let b = fx.many("b", u64);
    let _ = fx.b.declare_ctor(rec, "rec", &[a, tag, b], &[]);
    rec
}

/// A function of `* p: Ptr(Rec)`, `* pa: CellPerm(u64, p.a, uninit, whole)`
/// and `* pb: CellPerm(u64, p.b, uninit, whole)` to `CellPerm(Rec, p, uninit,
/// whole)`, whose body joins the permissions it names over the cells it
/// names.
fn join(cells: &[u32], both: bool) -> Case {
    let mut fx = Fx::new();
    let rec = record(&mut fx);
    let rec_ty = fx.b.type_con(rec);
    let u64 = fx.u64_ty();
    let ptr_rec = fx.ptr_of(rec_ty);
    let p = fx.many("p", ptr_rec);
    // `pa` stands under [p].
    let p_in_pa = fx.var(0);
    let p_a = fx.b.proj(p_in_pa, 0, "a");
    let uninit_u64 = fx.uninit_of(u64);
    let pa_ty = fx.whole_perm(u64, p_a, uninit_u64);
    let pa = fx.many("pa", pa_ty);
    // `pb` stands under [p, pa].
    let p_in_pb = fx.var(1);
    let p_b = fx.b.proj(p_in_pb, 2, "b");
    let pb_ty = fx.whole_perm(u64, p_b, uninit_u64);
    let pb = fx.many("pb", pb_ty);
    // The result and the body stand under [p, pa, pb].
    let p_in_result = fx.var(2);
    let uninit_rec = fx.uninit_of(rec_ty);
    let result = fx.whole_perm(rec_ty, p_in_result, uninit_rec);
    let ty = fx.b.pi(&[p, pa, pb], result);
    let pa_use = fx.var(1);
    let pb_use = fx.var(0);
    let perms = if both {
        vec![pa_use, pb_use]
    } else {
        vec![pa_use]
    };
    let body = fx.join(rec_ty, p_in_result, uninit_rec, &perms, cells);
    let body = fx.here(body);
    let value = fx.b.lam(&[p, pa, pb], body);
    let f = fx.define("join_rec", ty, value, false);
    let info = fx.info();
    fx.case(info, f)
}

#[test]
fn a_join_whose_cells_list_an_erased_field_is_refused() {
    join(&[0, 1, 2], true).refused(Why::Cells);
}

#[test]
fn a_join_whose_cells_miss_a_field_with_a_size_is_refused() {
    join(&[0], false).refused(Why::Cells);
}

#[test]
fn a_join_over_exactly_the_fields_that_occupy_a_cell_passes() {
    join(&[0, 2], true).accepted();
}
