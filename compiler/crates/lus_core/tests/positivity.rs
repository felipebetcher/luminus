//! Strict positivity (`lang.md` 2.4), on types made by hand
//! with `lus_core::testing`.
//!
//! Each rule of 2.4 has a test that passes and one that fails, and the
//! failing one says which rule refused the field.

use lus_core::check::positivity;
use lus_core::check::{CheckCode, CheckError, CheckInfo, Datum};
use lus_core::error::CoreError;
use lus_core::eval::Cx;
use lus_core::ids::{CtorId, GlobalId, Mark, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{PiClass, Term, Unfold};
use lus_core::testing::Builder;

/// The rules as `lang.md` 2.4 words them.
const LEFT_OF_ARROW: &str = "to the left of an arrow";
const IN_AN_INDEX: &str = "in an index of `D`";
const IN_A_PARAMETER: &str = "in parameter `p` of `D`, which `D` does not use positively";
const NOT_A_TYPE: &str = "in an argument of `f`, which is not a `Type`";
const IN_A_PARAMETER_OF_SELF: &str = "in a parameter of `D`, which is being defined";
const STUCK: &str = "under a term that is stuck, so the checker cannot see where it stands";

// ---- helpers ----------------------------------------------------------------

/// The errors of one group, or a test that fails saying what the core said.
fn check(cx: &Cx, group: &[TypeConId], info: &mut CheckInfo) -> Vec<CheckError> {
    match positivity::check(cx, group, info) {
        Ok(errors) => errors,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The one error a field gives, or a test that fails.
fn only(errors: &[CheckError]) -> &CheckError {
    match errors {
        [error] => error,
        other => panic!("one error was expected, and there are {}", other.len()),
    }
}

/// What an error shows under a key.
fn datum<'a>(error: &'a CheckError, key: &str) -> Option<&'a Datum> {
    error
        .data
        .iter()
        .find(|(name, _)| *name == key)
        .map(|(_, datum)| datum)
}

/// The rule that refused the field.
fn rule(error: &CheckError) -> &str {
    match datum(error, "rule") {
        Some(Datum::Text(text)) => text,
        _ => "no rule",
    }
}

/// What the table says about the parameters of a type former.
fn params(info: &CheckInfo, id: TypeConId) -> Vec<bool> {
    info.positive_params
        .get(id.index() as usize)
        .cloned()
        .unwrap_or_default()
}

/// `Nat` with `zero` and `succ`.
fn nat(b: &mut Builder) -> (TypeConId, TermId, CtorId, CtorId) {
    let id = b.declare_type("Nat", &[], &[]);
    let ty = b.type_con(id);
    let zero = b.declare_ctor(id, "zero", &[], &[]);
    let pred = b.binder(Mark::Many, "pred", ty);
    let succ = b.declare_ctor(id, "succ", &[pred], &[]);
    (id, ty, zero, succ)
}

/// `Empty`, the type with no constructor.
fn empty(b: &mut Builder) -> (TypeConId, TermId) {
    let id = b.declare_type("Empty", &[], &[]);
    let ty = b.type_con(id);
    (id, ty)
}

/// `List(T)` with `nil` and `cons(head: T, tail: List(T))`.
fn list(b: &mut Builder) -> (TypeConId, TermId) {
    let sort = b.sort();
    let t = b.erased("T", sort);
    let id = b.declare_type("List", &[t], &[]);
    let ty = b.type_con(id);
    b.declare_ctor(id, "nil", &[], &[]);
    // Under [T] the parameter is index 0, and under [T, head] it is index 1.
    let t_var = b.var(0);
    let head = b.binder(Mark::Many, "head", t_var);
    let t_var = b.var(1);
    let tail_ty = b.app(ty, &[t_var]);
    let tail = b.binder(Mark::Many, "tail", tail_ty);
    b.declare_ctor(id, "cons", &[head, tail], &[]);
    (id, ty)
}

/// The two constructors of a type former that has exactly two, in the order
/// they were declared.
fn two_ctors(b: &Builder, id: TypeConId) -> (CtorId, CtorId) {
    match b
        .signature
        .type_con(id)
        .map(|decl| decl.ctors.clone())
        .unwrap_or_default()
        .as_slice()
    {
        [first, second] => (*first, *second),
        other => panic!("the type has {} constructors", other.len()),
    }
}

/// `Not = function (P: Type) -> Type { function (x: P) -> Empty; }`, a type
/// former with a body, which the check unfolds.
fn not_of(b: &mut Builder, empty_ty: TermId) -> GlobalId {
    let sort = b.sort();
    let p = b.erased("P", sort);
    let sort = b.sort();
    let ty = b.pi(&[p], sort);
    let sort = b.sort();
    let p = b.erased("P", sort);
    // Under [P] the parameter is index 0.
    let p_var = b.var(0);
    let x = b.binder(Mark::Many, "x", p_var);
    let arrow = b.pi(&[x], empty_ty);
    let body = b.lam(&[p], arrow);
    b.define("Not", ty, body)
}

// ---- the library types pass -------------------------------------------------

#[test]
fn nat_is_positive() {
    let mut b = Builder::new();
    let (id, _, _, _) = nat(&mut b);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[id], &mut info).is_empty());
    assert_eq!(params(&info, id), Vec::<bool>::new());
}

#[test]
fn list_is_positive_and_uses_its_parameter_positively() {
    let mut b = Builder::new();
    let (id, _) = list(&mut b);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[id], &mut info).is_empty());
    // `List` holds a `List(T)`, so the answer is the one the fixed point
    // gives: the parameter is positive.
    assert_eq!(params(&info, id), vec![true]);
}

#[test]
fn option_is_positive() {
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    let id = b.declare_type("Option", &[t], &[]);
    b.declare_ctor(id, "none", &[], &[]);
    let t_var = b.var(0);
    let some = b.binder(Mark::Many, "value", t_var);
    b.declare_ctor(id, "some", &[some], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[id], &mut info).is_empty());
    assert_eq!(params(&info, id), vec![true]);
}

#[test]
fn a_type_with_an_index_is_positive() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, zero, succ) = nat(&mut b);
    let sort = b.sort();
    let t = b.erased("T", sort);
    let n = b.erased("n", nat_ty);
    let id = b.declare_type("Vec", &[t], &[n]);
    let ty = b.type_con(id);
    let zero_term = b.ctor(zero);
    b.declare_ctor(id, "vnil", &[], &[zero_term]);
    // vcons(len: Nat, head: T, tail: Vec(T, len)): Vec(T, succ(len)).
    let len = b.erased("len", nat_ty);
    let t_var = b.var(1);
    let head = b.binder(Mark::Many, "head", t_var);
    let (t_var, len_var) = (b.var(2), b.var(1));
    let tail_ty = b.app(ty, &[t_var, len_var]);
    let tail = b.binder(Mark::Many, "tail", tail_ty);
    let len_var = b.var(2);
    let succ_term = b.ctor(succ);
    let result = b.app(succ_term, &[len_var]);
    b.declare_ctor(id, "vcons", &[len, head, tail], &[result]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    assert!(check(&cx, &[id], &mut info).is_empty());
    assert_eq!(params(&info, id), vec![true]);
}

#[test]
fn eq_is_positive() {
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    let t_var = b.var(0);
    let left = b.erased("left", t_var);
    let t_var = b.var(1);
    let right = b.erased("right", t_var);
    let id = b.declare_type("Eq", &[t, left], &[right]);
    // refl: Eq(T, left, left); under [T, left] the second parameter is 0.
    let left_var = b.var(0);
    b.declare_ctor(id, "refl", &[], &[left_var]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[id], &mut info).is_empty());
    assert_eq!(params(&info, id), vec![true, true]);
}

#[test]
fn acc_is_positive() {
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    // less: function (small: T, big: T) -> Type, under [T].
    let t_var = b.var(0);
    let small = b.erased("small", t_var);
    let t_var = b.var(1);
    let big = b.erased("big", t_var);
    let sort = b.sort();
    let less_ty = b.pi(&[small, big], sort);
    let less = b.erased("less", less_ty);
    let t_var = b.var(1);
    let x = b.erased("x", t_var);
    let id = b.declare_type("Acc", &[t, less, x], &[]);
    let ty = b.type_con(id);
    // below: function (y: T, smaller: less(y, x)) -> Acc(T, less, y), a field
    // that is a function into the type, which is positive.
    let t_var = b.var(2);
    let y = b.erased("y", t_var);
    let (less_var, y_var, x_var) = (b.var(2), b.var(0), b.var(1));
    let smaller_ty = b.app(less_var, &[y_var, x_var]);
    let smaller = b.erased("smaller", smaller_ty);
    let (t_var, less_var, y_var) = (b.var(4), b.var(3), b.var(1));
    let result = b.app(ty, &[t_var, less_var, y_var]);
    let below_ty = b.pi(&[y, smaller], result);
    let below = b.erased("below", below_ty);
    b.declare_ctor(id, "acc", &[below], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[id], &mut info).is_empty());
    // `T` stands to the left of an arrow in `below`, so `Acc` uses none of its
    // parameters positively.
    assert_eq!(params(&info, id), vec![false, false, false]);
}

// ---- rule 1: no occurrence --------------------------------------------------

#[test]
fn rule_1_a_type_with_no_occurrence_passes_wherever_it_stands() {
    // `F(Nat)` is a stuck call, which rule 7 would refuse; nothing of the
    // group stands in it, so rule 1 takes it.
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let sort = b.sort();
    let t = b.erased("T", sort);
    let sort = b.sort();
    let former = b.pi(&[t], sort);
    let f = b.erased("F", former);
    let id = b.declare_type("Fine", &[f], &[]);
    let f_var = b.var(0);
    let field_ty = b.app(f_var, &[nat_ty]);
    let field = b.binder(Mark::Many, "x", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    assert!(check(&cx, &[id], &mut info).is_empty());
}

// ---- rule 2: the types of the group -----------------------------------------

#[test]
fn rule_2_self_applied_to_its_own_parameters_passes() {
    let mut b = Builder::new();
    let (id, _) = list(&mut b);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    // `tail: List(T)` is the type itself, applied to its parameter.
    assert!(check(&cx, &[id], &mut info).is_empty());
}

#[test]
fn rule_2_self_in_an_index_of_itself_fails() {
    let mut b = Builder::new();
    let (empty_id, empty_ty) = empty(&mut b);
    let sort = b.sort();
    let t = b.erased("t", sort);
    // `Box` takes one index, so its argument is an index and not a parameter.
    let id = b.declare_type("Box", &[], &[t]);
    let ty = b.type_con(id);
    let inner = b.app(ty, &[empty_ty]);
    let field_ty = b.app(ty, &[inner]);
    let field = b.binder(Mark::Many, "f", field_ty);
    b.declare_ctor(id, "mk", &[field], &[empty_ty]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[empty_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(error.code, CheckCode::NotStrictlyPositive);
    assert_eq!(rule(error), IN_AN_INDEX);
    assert_eq!(datum(error, "occurrence"), Some(&Datum::TypeCon(id)));
    assert_eq!(datum(error, "former"), Some(&Datum::TypeCon(id)));
}

#[test]
fn rule_2_self_in_a_parameter_of_itself_fails() {
    // A nested type: `Rose(Rose(T))`. Nothing is known yet of a type that is
    // being defined, so no occurrence may stand in its arguments.
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    let id = b.declare_type("Rose", &[t], &[]);
    let ty = b.type_con(id);
    let t_var = b.var(0);
    let inner = b.app(ty, &[t_var]);
    let field_ty = b.app(ty, &[inner]);
    let field = b.binder(Mark::Many, "kids", field_ty);
    b.declare_ctor(id, "node", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), IN_A_PARAMETER_OF_SELF);
    assert_eq!(datum(error, "former"), Some(&Datum::TypeCon(id)));
}

// ---- rule 3: function types -------------------------------------------------

#[test]
fn rule_3_self_as_the_result_of_a_function_passes() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let id = b.declare_type("Stream", &[], &[]);
    let ty = b.type_con(id);
    let n = b.binder(Mark::Many, "n", nat_ty);
    let field_ty = b.pi(&[n], ty);
    let field = b.binder(Mark::Many, "next", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    assert!(check(&cx, &[id], &mut info).is_empty());
}

#[test]
fn rule_3_self_to_the_left_of_an_arrow_fails() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let x = b.binder(Mark::Many, "x", ty);
    let field_ty = b.pi(&[x], nat_ty);
    let field = b.binder(Mark::Many, "f", field_ty);
    b.declare_ctor(id, "bad", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), LEFT_OF_ARROW);
    assert_eq!(datum(error, "occurrence"), Some(&Datum::TypeCon(id)));
}

// ---- rule 4: tuple types ----------------------------------------------------

#[test]
fn rule_4_a_tuple_of_positive_fields_passes() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let id = b.declare_type("Node", &[], &[]);
    let ty = b.type_con(id);
    let a = b.binder(Mark::Many, "a", ty);
    let n = b.binder(Mark::Many, "b", nat_ty);
    let field_ty = b.tuple_ty(&[a, n]);
    let field = b.binder(Mark::Many, "parts", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    assert!(check(&cx, &[id], &mut info).is_empty());
}

#[test]
fn rule_4_a_tuple_with_a_field_that_is_not_positive_fails() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let x = b.binder(Mark::Many, "x", ty);
    let arrow = b.pi(&[x], nat_ty);
    let a = b.binder(Mark::Many, "a", arrow);
    let field_ty = b.tuple_ty(&[a]);
    let field = b.binder(Mark::Many, "parts", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    assert_eq!(rule(only(&errors)), LEFT_OF_ARROW);
}

// ---- rule 5: another type former --------------------------------------------

#[test]
fn rule_5_a_parameter_that_is_used_positively_passes() {
    // A rose tree: `List(Tree)` stands where `List` uses its parameter.
    let mut b = Builder::new();
    let (list_id, list_ty) = list(&mut b);
    let id = b.declare_type("Tree", &[], &[]);
    let ty = b.type_con(id);
    let kids_ty = b.app(list_ty, &[ty]);
    let kids = b.binder(Mark::Many, "kids", kids_ty);
    b.declare_ctor(id, "node", &[kids], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[list_id], &mut info).is_empty());
    assert_eq!(params(&info, list_id), vec![true]);
    assert!(check(&cx, &[id], &mut info).is_empty());
}

#[test]
fn rule_5_a_parameter_that_is_not_used_positively_fails() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    // Pred(T) = type Pred(T: Type) { mk(f: function (x: T) -> Nat); };
    let sort = b.sort();
    let t = b.erased("T", sort);
    let pred_id = b.declare_type("Pred", &[t], &[]);
    let t_var = b.var(0);
    let x = b.binder(Mark::Many, "x", t_var);
    let arrow = b.pi(&[x], nat_ty);
    let f = b.binder(Mark::Many, "f", arrow);
    b.declare_ctor(pred_id, "mk", &[f], &[]);
    let pred_ty = b.type_con(pred_id);
    // Bad = type Bad { mk(p: Pred(Bad)); };
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let field_ty = b.app(pred_ty, &[ty]);
    let field = b.binder(Mark::Many, "p", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    assert!(check(&cx, &[pred_id], &mut info).is_empty());
    assert_eq!(params(&info, pred_id), vec![false]);
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), IN_A_PARAMETER);
    assert_eq!(datum(error, "former"), Some(&Datum::TypeCon(pred_id)));
    assert_eq!(datum(error, "occurrence"), Some(&Datum::TypeCon(id)));
    // The rule names the parameter, which is `T`.
    assert!(matches!(datum(error, "parameter"), Some(Datum::Name(_))));
}

#[test]
fn rule_5_self_in_an_index_of_another_type_fails() {
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    let sort = b.sort();
    let n = b.erased("n", sort);
    // `Tagged(T)(n)`: one parameter and one index, and no constructor.
    let tagged_id = b.declare_type("Tagged", &[t], &[n]);
    let tagged_ty = b.type_con(tagged_id);
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let field_ty = b.app(tagged_ty, &[ty, ty]);
    let field = b.binder(Mark::Many, "x", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[tagged_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), IN_AN_INDEX);
    assert_eq!(datum(error, "former"), Some(&Datum::TypeCon(tagged_id)));
}

// ---- rule 6: a declared former ----------------------------------------------

#[test]
fn rule_6_a_type_argument_of_a_declared_former_passes() {
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    let sort = b.sort();
    let ptr_ty = b.pi(&[t], sort);
    let ptr = b.declare("Ref", ptr_ty);
    let ptr_term = b.global(ptr);
    let id = b.declare_type("Node", &[], &[]);
    let ty = b.type_con(id);
    let field_ty = b.app(ptr_term, &[ty]);
    let field = b.binder(Mark::Many, "next", field_ty);
    b.declare_ctor(id, "node", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[id], &mut info).is_empty());
}

#[test]
fn rule_6_an_argument_that_is_not_a_type_fails() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    // axiom Tagged: function (tag: Nat, T: Type) -> Type;
    let tag = b.erased("tag", nat_ty);
    let sort = b.sort();
    let t = b.erased("T", sort);
    let sort = b.sort();
    let tagged_ty = b.pi(&[tag, t], sort);
    let tagged = b.declare("Tagged", tagged_ty);
    let tagged_term = b.global(tagged);
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let field_ty = b.app(tagged_term, &[ty, nat_ty]);
    let field = b.binder(Mark::Many, "x", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), NOT_A_TYPE);
    assert_eq!(datum(error, "function"), Some(&Datum::Global(tagged)));
}

#[test]
fn rule_6_self_inside_a_lambda_argument_fails() {
    // `Share(region, function (shares) { Self; })` of `lang.md` 2.4: the
    // second argument is no `Type`, so nothing may stand in it.
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let shares = b.erased("shares", nat_ty);
    let sort = b.sort();
    let inner = b.pi(&[shares], sort);
    let region = b.erased("region", nat_ty);
    let f = b.erased("f", inner);
    let sort = b.sort();
    let share_ty = b.pi(&[region, f], sort);
    let share = b.declare("Share", share_ty);
    let share_term = b.global(share);
    let id = b.declare_type("Pool", &[], &[]);
    let ty = b.type_con(id);
    let zero_of_region = b.nat_lit(0);
    let shares = b.erased("shares", nat_ty);
    let lambda = b.lam(&[shares], ty);
    let field_ty = b.app(share_term, &[zero_of_region, lambda]);
    let field = b.binder(Mark::Many, "pool", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), NOT_A_TYPE);
    assert_eq!(datum(error, "function"), Some(&Datum::Global(share)));
}

// ---- rule 7: anything else --------------------------------------------------

#[test]
fn rule_7_self_under_a_stuck_call_fails() {
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    let sort = b.sort();
    let former = b.pi(&[t], sort);
    let f = b.erased("F", former);
    let id = b.declare_type("Bad", &[f], &[]);
    let ty = b.type_con(id);
    // mk(x: F(Bad(F))), under [F]: the parameter is index 0.
    let f_var = b.var(0);
    let inner = b.app(ty, &[f_var]);
    let f_var = b.var(0);
    let field_ty = b.app(f_var, &[inner]);
    let field = b.binder(Mark::Many, "x", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), STUCK);
    assert_eq!(datum(error, "occurrence"), Some(&Datum::TypeCon(id)));
}

#[test]
fn rule_7_self_in_a_branch_of_a_stuck_match_fails() {
    // The type of the field is a `match` on a parameter, which never reduces.
    // One branch puts the type to the left of an arrow, so the occurrence is
    // found although nothing of it stands in the head.
    let mut b = Builder::new();
    let (nat_id, nat_ty, zero, succ) = nat(&mut b);
    let n = b.erased("n", nat_ty);
    let id = b.declare_type("Bad", &[n], &[]);
    let ty = b.type_con(id);
    // The zero branch stands under no field: the parameter is still index 0.
    let n_var = b.var(0);
    let itself = b.app(ty, &[n_var]);
    let x = b.binder(Mark::Many, "x", itself);
    let zero_body = b.pi(&[x], nat_ty);
    let scrutinee = b.var(0);
    let motive = b.sort();
    let field_ty = b.match_on(
        scrutinee,
        nat_id,
        motive,
        &[(zero, zero_body), (succ, nat_ty)],
    );
    let field = b.binder(Mark::Many, "f", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), STUCK);
    assert_eq!(datum(error, "occurrence"), Some(&Datum::TypeCon(id)));
}

#[test]
fn rule_1_a_stuck_match_with_no_occurrence_passes() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, zero, succ) = nat(&mut b);
    let n = b.erased("n", nat_ty);
    let id = b.declare_type("Fine", &[n], &[]);
    let x = b.binder(Mark::Many, "x", nat_ty);
    let zero_body = b.pi(&[x], nat_ty);
    let scrutinee = b.var(0);
    let motive = b.sort();
    let field_ty = b.match_on(
        scrutinee,
        nat_id,
        motive,
        &[(zero, zero_body), (succ, nat_ty)],
    );
    let field = b.binder(Mark::Many, "f", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    assert!(check(&cx, &[id], &mut info).is_empty());
}

// ---- what unfolding catches -------------------------------------------------

#[test]
fn not_of_self_fails_through_a_former_with_a_body() {
    let mut b = Builder::new();
    let (empty_id, empty_ty) = empty(&mut b);
    let not = not_of(&mut b, empty_ty);
    let not_term = b.global(not);
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let field_ty = b.app(not_term, &[ty]);
    let field = b.binder(Mark::Many, "refutation", field_ty);
    b.declare_ctor(id, "no", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[empty_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    assert_eq!(rule(only(&errors)), LEFT_OF_ARROW);
}

#[test]
fn a_negative_of_a_negative_is_still_refused() {
    // Strict positivity, not plain positivity: `Not(Not(Self))` has `Self` to
    // the left of an arrow, however many arrows stand around it.
    let mut b = Builder::new();
    let (empty_id, empty_ty) = empty(&mut b);
    let not = not_of(&mut b, empty_ty);
    let not_term = b.global(not);
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let inner = b.app(not_term, &[ty]);
    let field_ty = b.app(not_term, &[inner]);
    let field = b.binder(Mark::Many, "f", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[empty_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    assert_eq!(rule(only(&errors)), LEFT_OF_ARROW);
}

// ---- a cycle of forward declarations ----------------------------------------

#[test]
fn a_mutual_pair_that_is_positive_passes() {
    let mut b = Builder::new();
    let even = b.declare_type("Even", &[], &[]);
    let odd = b.declare_type("Odd", &[], &[]);
    let even_ty = b.type_con(even);
    let odd_ty = b.type_con(odd);
    b.declare_ctor(even, "ezero", &[], &[]);
    let pred = b.binder(Mark::Many, "pred", odd_ty);
    b.declare_ctor(even, "esucc", &[pred], &[]);
    let pred = b.binder(Mark::Many, "pred", even_ty);
    b.declare_ctor(odd, "osucc", &[pred], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[even, odd], &mut info).is_empty());
}

#[test]
fn a_mutual_pair_with_one_negative_field_fails() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let first = b.declare_type("A", &[], &[]);
    let second = b.declare_type("B", &[], &[]);
    let first_ty = b.type_con(first);
    let second_ty = b.type_con(second);
    // A { a(f: function (x: B) -> Nat); }
    let x = b.binder(Mark::Many, "x", second_ty);
    let arrow = b.pi(&[x], nat_ty);
    let f = b.binder(Mark::Many, "f", arrow);
    b.declare_ctor(first, "a", &[f], &[]);
    // B { b(x: A); }
    let x = b.binder(Mark::Many, "x", first_ty);
    b.declare_ctor(second, "b", &[x], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[first, second], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), LEFT_OF_ARROW);
    // The other type of the cycle is what stands where it may not.
    assert_eq!(datum(error, "occurrence"), Some(&Datum::TypeCon(second)));
}

// ---- the table of positive parameters ---------------------------------------

#[test]
fn a_parameter_to_the_left_of_an_arrow_is_not_positive() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let sort = b.sort();
    let t = b.erased("T", sort);
    let id = b.declare_type("Pred", &[t], &[]);
    let t_var = b.var(0);
    let x = b.binder(Mark::Many, "x", t_var);
    let arrow = b.pi(&[x], nat_ty);
    let f = b.binder(Mark::Many, "f", arrow);
    b.declare_ctor(id, "mk", &[f], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    // The type itself is fine; its parameter is not one that another type may
    // put itself in.
    assert!(check(&cx, &[id], &mut info).is_empty());
    assert_eq!(params(&info, id), vec![false]);
}

#[test]
fn a_phantom_parameter_is_positive() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let sort = b.sort();
    let t = b.erased("T", sort);
    let id = b.declare_type("Phantom", &[t], &[]);
    let x = b.binder(Mark::Many, "x", nat_ty);
    b.declare_ctor(id, "mk", &[x], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    assert!(check(&cx, &[id], &mut info).is_empty());
    assert_eq!(params(&info, id), vec![true]);
}

// ---- what the error carries -------------------------------------------------

#[test]
fn the_error_stands_where_the_type_of_the_field_stands() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let x = b.binder(Mark::Many, "x", ty);
    let telescope = b.telescope(&[x]);
    let field_ty = b.add_at(Term::Pi(telescope, nat_ty, PiClass::Computed), Origin(7));
    let name = b.name("f");
    let field = b.binder(Mark::Many, "f", field_ty);
    b.declare_ctor(id, "bad", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(error.origin, Origin(7));
    assert_eq!(error.code, CheckCode::NotStrictlyPositive);
    assert_eq!(datum(error, "field"), Some(&Datum::Name(name)));
}

#[test]
fn every_field_that_fails_gives_its_own_error_in_order() {
    let mut b = Builder::new();
    let (nat_id, nat_ty, _, _) = nat(&mut b);
    let id = b.declare_type("Bad", &[], &[]);
    let ty = b.type_con(id);
    let x = b.binder(Mark::Many, "x", ty);
    let first_ty = b.pi(&[x], nat_ty);
    let first = b.binder(Mark::Many, "first", first_ty);
    let good = b.binder(Mark::Many, "good", ty);
    b.declare_ctor(id, "one", &[first, good], &[]);
    let x = b.binder(Mark::Many, "x", ty);
    let second_ty = b.pi(&[x], nat_ty);
    let second = b.binder(Mark::Many, "second", second_ty);
    b.declare_ctor(id, "two", &[second], &[]);
    let (one, two) = (b.name("first"), b.name("second"));
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let fields: Vec<Option<&Datum>> = errors.iter().map(|error| datum(error, "field")).collect();
    assert_eq!(
        fields,
        vec![Some(&Datum::Name(one)), Some(&Datum::Name(two))]
    );
}

// ---- nothing panics ---------------------------------------------------------

#[test]
fn a_type_former_that_no_group_has_checked_is_an_error_and_not_a_panic() {
    let mut b = Builder::new();
    let id = b.declare_type("Wrap", &[], &[]);
    let ty = b.type_con(id);
    // `Box` is declared after `Wrap`, so its answer is not in the table yet.
    let sort = b.sort();
    let t = b.erased("T", sort);
    let boxed = b.declare_type("Box", &[t], &[]);
    let box_ty = b.type_con(boxed);
    let field_ty = b.app(box_ty, &[ty]);
    let field = b.binder(Mark::Many, "x", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert_eq!(
        positivity::check(&cx, &[id], &mut info).err(),
        Some(CoreError::BadId)
    );
}

#[test]
fn a_definition_that_recurses_on_a_list_is_read_as_its_head() {
    // `spec(T, items)` opens to a `match` on `items` whose branch calls itself
    // on the tail, which opens to the same `match` again. `Box` stands in no
    // argument of `spec`, so `spec` is never opened: the field holds no `Box`
    // and the type passes.
    let mut b = Builder::new();
    let (empty_id, empty_ty) = empty(&mut b);
    let (list_id, list_ty) = list(&mut b);
    let sort = b.sort();
    let t = b.erased("T", sort);
    let t_var = b.var(0);
    let items_ty = b.app(list_ty, &[t_var]);
    let items = b.erased("items", items_ty);
    let result = b.sort();
    let declared = b.pi(&[t, items], result);
    // In the body the name is index 0, `items` is index 1 and `T` is index 2;
    // under the two fields of `cons` each of those is two further out.
    let scrutinee = b.var(1);
    let motive = b.sort();
    let (nil, cons) = two_ctors(&b, list_id);
    let itself = b.var(2);
    let tail = b.var(0);
    let type_arg = b.var(4);
    let step = b.app(itself, &[type_arg, tail]);
    let body = b.match_on(scrutinee, list_id, motive, &[(nil, empty_ty), (cons, step)]);
    let result = b.sort();
    let fix = b.fix("spec", &[t, items], result, body, Unfold::Transparent);
    let spec = b.define("spec", declared, fix);

    let sort = b.sort();
    let t = b.erased("T", sort);
    let t_var = b.var(0);
    let items_ty = b.app(list_ty, &[t_var]);
    let items = b.erased("items", items_ty);
    let id = b.declare_type("Box", &[t, items], &[]);
    let head = b.global(spec);
    let t_var = b.var(1);
    let items_var = b.var(0);
    let field_ty = b.app(head, &[t_var, items_var]);
    let field = b.binder(Mark::Many, "x", field_ty);
    b.declare_ctor(id, "box", &[field], &[]);

    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[empty_id], &mut info).is_empty());
    assert!(check(&cx, &[list_id], &mut info).is_empty());
    assert!(check(&cx, &[id], &mut info).is_empty());
    // Neither parameter is used positively. Both stand in the arguments of
    // `spec`, so the question is asked of its body, and its body is a `match`
    // on `items`: the walk cannot see where either of them ends up.
    assert_eq!(params(&info, id), vec![false, false]);
}

#[test]
fn a_bad_occurrence_that_needs_a_second_unfolding_is_found() {
    // `neg = function neg(n, T, U) { match n { zero => function (x: U) -> Nat,
    // succ(m) => neg(m, T, T) } };` puts its second argument to the left of an
    // arrow, but only after it has gone round once. The field
    // `f: neg(k, Bad(k), Nat)` is stuck on `k`, so rule 7 refuses it; what the
    // walk must not do is answer that no `Bad` occurs in it.
    let mut b = Builder::new();
    let (nat_id, nat_ty, zero, succ) = nat(&mut b);
    let sort = b.sort();
    let n = b.erased("n", nat_ty);
    let sort_t = b.sort();
    let t = b.erased("T", sort_t);
    let sort_u = b.sort();
    let u = b.erased("U", sort_u);
    let declared = b.pi(&[n, t, u], sort);
    // In the body the name is index 0, `U` is index 1, `T` is index 2 and `n`
    // is index 3; under the one field of `succ` each of those is one further
    // out and the field is index 0.
    let u_var = b.var(1);
    let x = b.binder(Mark::Many, "x", u_var);
    let zero_body = b.pi(&[x], nat_ty);
    let itself = b.var(1);
    let m = b.var(0);
    let t_var = b.var(3);
    let t_again = b.var(3);
    let step = b.app(itself, &[m, t_var, t_again]);
    let scrutinee = b.var(3);
    let motive = b.sort();
    let body = b.match_on(
        scrutinee,
        nat_id,
        motive,
        &[(zero, zero_body), (succ, step)],
    );
    let n = b.erased("n", nat_ty);
    let sort_t = b.sort();
    let t = b.erased("T", sort_t);
    let sort_u = b.sort();
    let u = b.erased("U", sort_u);
    let result = b.sort();
    let fix = b.fix("neg", &[n, t, u], result, body, Unfold::Transparent);
    let neg = b.define("neg", declared, fix);

    let k = b.erased("k", nat_ty);
    let id = b.declare_type("Bad", &[k], &[]);
    let ty = b.type_con(id);
    // Under [k] the parameter is index 0.
    let k_var = b.var(0);
    let inner = b.app(ty, &[k_var]);
    let head = b.global(neg);
    let k_var = b.var(0);
    let field_ty = b.app(head, &[k_var, inner, nat_ty]);
    let field = b.binder(Mark::Many, "f", field_ty);
    b.declare_ctor(id, "bad", &[field], &[]);

    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[nat_id], &mut info).is_empty());
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), STUCK);
    assert_eq!(datum(error, "occurrence"), Some(&Datum::TypeCon(id)));
}

#[test]
fn a_type_that_never_stops_unfolding_is_read_once_and_is_not_a_hang() {
    // `Loop = Loop;` opens to itself, so forcing the field never settles. The
    // walk opens it once and then reads it as its head, which holds nothing:
    // the field mentions no `Bad` and the type passes.
    let mut b = Builder::new();
    let sort = b.sort();
    let looping = b.declare_global("Loop", sort, None, Unfold::Transparent, GlobalKind::Def);
    let term = b.global(looping);
    assert_eq!(b.signature.set_global_body(looping, term), Ok(()));
    let id = b.declare_type("Bad", &[], &[]);
    let field = b.binder(Mark::Many, "x", term);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    assert!(check(&cx, &[id], &mut info).is_empty());
}

#[test]
fn a_type_that_never_stops_unfolding_around_self_is_refused() {
    // `Loop = function (T: Type) { Loop(T); };` never settles either, and
    // `Bad` stands in its argument. The walk opens it once, reads what is left
    // as its head, and rule 7 refuses what it cannot see through.
    let mut b = Builder::new();
    let sort = b.sort();
    let t = b.erased("T", sort);
    let sort = b.sort();
    let ty = b.pi(&[t], sort);
    let looping = b.declare_global("Loop", ty, None, Unfold::Transparent, GlobalKind::Def);
    let head = b.global(looping);
    let sort = b.sort();
    let t = b.erased("T", sort);
    // Under [T] the parameter is index 0.
    let t_var = b.var(0);
    let call = b.app(head, &[t_var]);
    let body = b.lam(&[t], call);
    assert_eq!(b.signature.set_global_body(looping, body), Ok(()));
    let id = b.declare_type("Bad", &[], &[]);
    let itself = b.type_con(id);
    let head = b.global(looping);
    let field_ty = b.app(head, &[itself]);
    let field = b.binder(Mark::Many, "x", field_ty);
    b.declare_ctor(id, "mk", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    let errors = check(&cx, &[id], &mut info);
    let error = only(&errors);
    assert_eq!(rule(error), STUCK);
    assert_eq!(datum(error, "occurrence"), Some(&Datum::TypeCon(id)));
}

#[test]
fn a_type_former_the_signature_does_not_hold_is_an_error_and_not_a_panic() {
    let cx = Cx::default();
    let mut info = CheckInfo::default();
    assert_eq!(
        positivity::check(&cx, &[TypeConId::new(0)], &mut info).err(),
        Some(CoreError::BadId)
    );
}
