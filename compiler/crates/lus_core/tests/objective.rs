//! `Objective` (`lang.md` 3.8) on types built by hand with
//! `lus_core::testing`: one test for each rule of the list.

use lus_core::class::Locals;
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{GlobalId, Lvl, Mark, TermId};
use lus_core::objective::{Objective, objective};
use lus_core::term::SortClass;
use lus_core::testing::Builder;
use lus_core::value::{Env, Value};

/// Unwraps what the core answers: no test here expects a core error.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core failed: {error:?}"),
    }
}

/// A declared type of that sort.
fn declared(b: &mut Builder, name: &str, sort: SortClass) -> (GlobalId, TermId) {
    let sort = b.sort_of(sort);
    let id = b.declare(name, sort);
    (id, b.global(id))
}

/// What `Objective` says of a type that stands under variables of the
/// given types, each type under the variables before it.
fn judged(cx: &Cx, types: &[TermId], ty: TermId) -> Objective {
    let mut env = Env::empty();
    let mut values = Vec::new();
    for (level, &written) in types.iter().enumerate() {
        values.push(ok(eval(cx, &env, written)));
        env = env.push(Value::var(Lvl(u32::try_from(level).unwrap_or(u32::MAX))));
    }
    let value = ok(eval(cx, &env, ty));
    ok(objective(cx, Locals::Types(&values), &value))
}

#[test]
fn a_declared_type_is_objective_by_its_class_unless_the_library_names_it() {
    let mut b = Builder::new();
    let (_, word) = declared(&mut b, "u64", SortClass::Many);
    let (_, owned) = declared(&mut b, "Thread", SortClass::One);
    let (_, fact) = declared(&mut b, "ViewLe", SortClass::Zero);
    let (_, token) = declared(&mut b, "Heap", SortClass::Tracked);
    // A token every thread holds as it is, and a fact of one thread.
    let (stake, stake_ty) = declared(&mut b, "Stake", SortClass::Tracked);
    let (seen, seen_ty) = declared(&mut b, "In", SortClass::Zero);
    b.signature.set_objective(stake, true);
    b.signature.set_objective(seen, false);
    let cx = b.take_cx();
    assert!(matches!(judged(&cx, &[], word), Objective::Yes));
    assert!(matches!(judged(&cx, &[], owned), Objective::Yes));
    assert!(matches!(judged(&cx, &[], fact), Objective::Yes));
    assert!(matches!(judged(&cx, &[], token), Objective::No(_)));
    assert!(matches!(judged(&cx, &[], stake_ty), Objective::Yes));
    assert!(matches!(judged(&cx, &[], seen_ty), Objective::No(_)));
}

#[test]
fn a_type_under_a_stamp_is_objective_whatever_it_is() {
    // `At(P, v)` with `P` a token that is not objective.
    let mut b = Builder::new();
    let (_, token) = declared(&mut b, "Heap", SortClass::Tracked);
    let (_, view) = declared(&mut b, "View", SortClass::Zero);
    let (_, none) = {
        let id = b.declare("none", view);
        (id, b.global(id))
    };
    let tracked = b.sort_of(SortClass::Tracked);
    let p = b.erased("P", tracked);
    let v = b.erased("v", view);
    let result = b.sort_of(SortClass::Tracked);
    let at_ty = b.pi(&[p, v], result);
    let at = b.declare("At", at_ty);
    b.signature.builtins_mut().at = Some(at);
    let head = b.global(at);
    let stamped = b.app(head, &[token, none]);
    let cx = b.take_cx();
    assert!(matches!(judged(&cx, &[], stamped), Objective::Yes));
}

#[test]
fn a_tuple_type_is_objective_when_every_field_is() {
    let mut b = Builder::new();
    let (_, fact) = declared(&mut b, "ViewLe", SortClass::Zero);
    let (_, token) = declared(&mut b, "Heap", SortClass::Tracked);
    let (_, word) = declared(&mut b, "u64", SortClass::Many);
    let first = b.binder(Mark::Many, "first", fact);
    let second = b.binder(Mark::Many, "second", word);
    let fine = b.tuple_ty(&[first, second]);
    let first = b.binder(Mark::Many, "first", fact);
    let held = b.binder(Mark::Many, "held", token);
    let holds = b.tuple_ty(&[first, held]);
    let cx = b.take_cx();
    assert!(matches!(judged(&cx, &[], fine), Objective::Yes));
    // The part that is not objective is the token, under the field before
    // it.
    match judged(&cx, &[], holds) {
        Objective::No(part) => assert_eq!(part.under.len(), 1),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_function_type_is_objective() {
    let mut b = Builder::new();
    let (_, token) = declared(&mut b, "Heap", SortClass::Tracked);
    let held = b.binder(Mark::Many, "held", token);
    let function = b.tracked_pi(&[held], token);
    let cx = b.take_cx();
    assert!(matches!(judged(&cx, &[], function), Objective::Yes));
}

#[test]
fn a_type_variable_is_decided_by_its_sort_or_not_at_all() {
    let mut b = Builder::new();
    let many = b.sort_of(SortClass::Many);
    let one = b.sort_of(SortClass::One);
    let zero = b.sort_of(SortClass::Zero);
    let tracked = b.sort_of(SortClass::Tracked);
    let any = b.sort();
    let variable = b.var(0);
    let cx = b.take_cx();
    assert!(matches!(judged(&cx, &[many], variable), Objective::Yes));
    assert!(matches!(judged(&cx, &[one], variable), Objective::Yes));
    for sort in [zero, tracked, any] {
        assert!(matches!(judged(&cx, &[sort], variable), Objective::Open(_)));
    }
}

#[test]
fn a_stuck_match_is_objective_when_each_branch_is() {
    let mut b = Builder::new();
    let (_, fact) = declared(&mut b, "ViewLe", SortClass::Zero);
    let (_, token) = declared(&mut b, "Heap", SortClass::Tracked);
    let bool_ty = b.declare_type("Bool", &[], &[]);
    let yes = b.declare_ctor(bool_ty, "yes", &[], &[]);
    let no = b.declare_ctor(bool_ty, "no", &[], &[]);
    let flag_ty = b.type_con(bool_ty);
    let scrutinee = b.var(0);
    let motive = b.sort();
    let facts = b.match_on(scrutinee, bool_ty, motive, &[(yes, fact), (no, fact)]);
    let scrutinee = b.var(0);
    let motive = b.sort();
    let mixed = b.match_on(scrutinee, bool_ty, motive, &[(yes, fact), (no, token)]);
    let cx = b.take_cx();
    assert!(matches!(judged(&cx, &[flag_ty], facts), Objective::Yes));
    assert!(matches!(judged(&cx, &[flag_ty], mixed), Objective::No(_)));
}
