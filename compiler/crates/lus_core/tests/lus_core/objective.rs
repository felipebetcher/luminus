//! `Objective` (`lang.md` 3.8) on types built by hand with
//! `lus_core::testing`: one test for each rule of the list.

use lus_core::class::Locals;
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::objective::{Objective, objective};
use lus_core::testing::Builder;
use lus_core::value::{Env, Value};
use lus_term::error::CoreError;
use lus_term::ids::{Class, GlobalId, Lvl, Mark, TermId};
use lus_term::library::{Found, Known};
use lus_term::term::SortClass;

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
fn judged<'r>(cx: &mut Cx<'r>, types: &[TermId], ty: TermId) -> Objective<'r> {
    judged_with(cx, types, ty, &[])
}

/// The same, with a fact `Objective(P)` in scope for each `P` of `known`,
/// each written under all the variables.
fn judged_with<'r>(
    cx: &mut Cx<'r>,
    types: &[TermId],
    ty: TermId,
    known: &[TermId],
) -> Objective<'r> {
    let mut env = Env::empty();
    let mut values = Vec::new();
    for (level, &written) in types.iter().enumerate() {
        values.push(ok(eval(cx, &env, written)));
        env = env.push(
            cx.region(),
            Value::var(Lvl(u32::try_from(level).unwrap_or(u32::MAX))),
        );
    }
    let value = ok(eval(cx, &env, ty));
    let known: Vec<Value> = known.iter().map(|&of| ok(eval(cx, &env, of))).collect();
    let mut levels = LevelGraph::new();
    ok(objective(
        cx,
        &mut levels,
        Locals::Types(&values),
        &value,
        &known,
    ))
}

#[test]
fn a_declared_type_is_objective_by_its_class_unless_the_library_names_it() {
    let mut b = Builder::new();
    let (_, word) = declared(&mut b, "u64", SortClass::Many);
    let (thread, thread_ty) = declared(&mut b, "Thread", SortClass::One);
    let (_, owned) = declared(&mut b, "File", SortClass::One);
    let (_, fact) = declared(&mut b, "ViewLe", SortClass::Zero);
    let (_, token) = declared(&mut b, "Heap", SortClass::Tracked);
    // A token every thread holds as it is, and a fact of one thread.
    let (stake, stake_ty) = declared(&mut b, "Stake", SortClass::Tracked);
    let (seen, seen_ty) = declared(&mut b, "In", SortClass::Zero);
    b.signature.set_objective(stake, true);
    b.signature.set_objective(thread, true);
    b.signature.set_objective(seen, false);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    assert!(matches!(judged(&mut cx, &[], word), Objective::Yes));
    // A declared type of class `linear` may hold a token, so only the list
    // says that one is objective.
    assert!(matches!(judged(&mut cx, &[], owned), Objective::No(_)));
    assert!(matches!(judged(&mut cx, &[], thread_ty), Objective::Yes));
    assert!(matches!(judged(&mut cx, &[], fact), Objective::Yes));
    assert!(matches!(judged(&mut cx, &[], token), Objective::No(_)));
    assert!(matches!(judged(&mut cx, &[], stake_ty), Objective::Yes));
    assert!(matches!(judged(&mut cx, &[], seen_ty), Objective::No(_)));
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
    b.signature
        .builtins_mut()
        .set(Known::AtomicAt, Found::Global(at));
    let head = b.global(at);
    let stamped = b.app(head, &[token, none]);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    assert!(matches!(judged(&mut cx, &[], stamped), Objective::Yes));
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
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    assert!(matches!(judged(&mut cx, &[], fine), Objective::Yes));
    // The part that is not objective is the token, under the field before
    // it.
    match judged(&mut cx, &[], holds) {
        Objective::No(part) => {
            assert_eq!(part.under.len(), 1);
            assert_eq!(part.path.len(), 1);
        }
        other => panic!("{other:?}"),
    }
}

/// A `linear type` says nothing by its class: one that holds a token that is not
/// objective is not, and one that holds bytes alone is.
#[test]
fn a_type_used_once_is_read_field_by_field() {
    let mut b = Builder::new();
    let (_, word) = declared(&mut b, "u64", SortClass::Many);
    let (access, access_ty) = declared(&mut b, "Access", SortClass::Tracked);
    b.signature.set_objective(access, false);
    let vec = b.declare_type_of("ArrayList", &[], &[], Some(Class::One));
    let len = b.binder(Mark::Many, "count", word);
    let buffer = b.tracked("buffer", access_ty);
    b.declare_ctor(vec, "ArrayList", &[len, buffer], &[]);
    let pair = b.declare_type_of("Pair", &[], &[], Some(Class::One));
    let first = b.binder(Mark::Many, "first", word);
    let second = b.binder(Mark::Many, "second", word);
    b.declare_ctor(pair, "Pair", &[first, second], &[]);
    let vec_ty = b.type_con(vec);
    let pair_ty = b.type_con(pair);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    match judged(&mut cx, &[], vec_ty) {
        Objective::No(part) => assert_eq!(part.path.len(), 1),
        other => panic!("{other:?}"),
    }
    assert!(matches!(judged(&mut cx, &[], pair_ty), Objective::Yes));
}

/// A `type` of class `free` is read field by field too, the erased fields
/// included: a decision of a fact of one thread holds that fact.
#[test]
fn a_type_of_class_many_is_read_field_by_field() {
    let mut b = Builder::new();
    let (seen, seen_ty) = declared(&mut b, "In", SortClass::Zero);
    b.signature.set_objective(seen, false);
    let dec = b.declare_type_of("Decision", &[], &[], Some(Class::Many));
    let proof = b.erased("proof", seen_ty);
    b.declare_ctor(dec, "Yes", &[proof], &[]);
    b.declare_ctor(dec, "No", &[], &[]);
    let dec_ty = b.type_con(dec);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    match judged(&mut cx, &[], dec_ty) {
        Objective::No(part) => assert_eq!(part.path.len(), 1),
        other => panic!("{other:?}"),
    }
}

/// A fact `Objective(P)` in scope answers for a part the rules do not
/// decide, where it stands in the type.
#[test]
fn a_fact_in_scope_answers_for_what_is_not_decided() {
    let mut b = Builder::new();
    let (_, fact) = declared(&mut b, "ViewLe", SortClass::Zero);
    let tracked = b.sort_of(SortClass::Tracked);
    let param = b.binder(Mark::Many, "P", tracked);
    let zero = b.sort_of(SortClass::Zero);
    let former_ty = b.pi(&[param], zero);
    let former = b.declare("Objective", former_ty);
    b.signature
        .builtins_mut()
        .set(Known::PreludeObjective, Found::Global(former));
    let first = b.binder(Mark::Many, "first", fact);
    let variable = b.var(1);
    let held = b.binder(Mark::Many, "held", variable);
    let holds = b.tuple_ty(&[first, held]);
    let head = b.global(former);
    let variable = b.var(0);
    let subject = b.app(head, &[variable]);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    assert!(matches!(
        judged(&mut cx, &[tracked], holds),
        Objective::Open(_)
    ));
    assert!(matches!(
        judged_with(&mut cx, &[tracked], holds, &[subject]),
        Objective::Yes
    ));
}

#[test]
fn a_function_type_is_objective() {
    let mut b = Builder::new();
    let (_, token) = declared(&mut b, "Heap", SortClass::Tracked);
    let held = b.binder(Mark::Many, "held", token);
    let function = b.tracked_pi(&[held], token);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    assert!(matches!(judged(&mut cx, &[], function), Objective::Yes));
}

#[test]
fn a_type_variable_is_not_decided_whatever_its_sort() {
    let mut b = Builder::new();
    let many = b.sort_of(SortClass::Many);
    let one = b.sort_of(SortClass::One);
    let zero = b.sort_of(SortClass::Zero);
    let tracked = b.sort_of(SortClass::Tracked);
    let any = b.sort();
    let variable = b.var(0);
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    // No sort decides it: a type of class `free` may hold a fact of one thread.
    for sort in [many, one, zero, tracked, any] {
        assert!(matches!(
            judged(&mut cx, &[sort], variable),
            Objective::Open(_)
        ));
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
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    assert!(matches!(judged(&mut cx, &[flag_ty], facts), Objective::Yes));
    assert!(matches!(
        judged(&mut cx, &[flag_ty], mixed),
        Objective::No(_)
    ));
}
