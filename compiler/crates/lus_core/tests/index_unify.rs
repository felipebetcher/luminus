//! Index unification (`lang.md` 2.6), on values built by hand with
//! `lus_core::testing`.
//!
//! Every rule of 2.6 has a test here, and so has what the rules leave behind:
//! the order of the definitions a `Yes` makes, and that a `No` or an `Open`
//! pops whatever it pushed.

use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{CtorId, Ix, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_core::index_unify::{Indices, unify_indices};
use lus_core::level::LevelGraph;
use lus_core::nat::BigUint;
use lus_core::term::{Binder, DecidedData, PiClass, Range, Term, Written};
use lus_core::testing::Prelude;
use lus_core::value::{Args, Env, UnfoldHead, Value};

/// The answer, or a test that fails saying what the core said.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A small number as the big integer a closed `Nat` is kept in.
fn big(value: u64) -> BigUint {
    BigUint::from(value)
}

/// An environment of `depth` variables: the context a term is read in.
fn context(depth: u32) -> Env {
    (0..depth).fold(Env::empty(), |env, level| env.push(Value::var(Lvl(level))))
}

/// A list of values, as one shared run.
fn args(values: Vec<Value>) -> Args {
    Args::from(values)
}

/// The definitions a fit made, by the level each one is for.
fn levels_of(answer: &Indices) -> Vec<Lvl> {
    match answer {
        Indices::Yes(made) => made.iter().map(|(level, _)| *level).collect(),
        other => panic!("expected a fit, found {other:?}"),
    }
}

/// What the fixture hands a test: the context to evaluate in, the level graph,
/// and the pieces of the prelude the equations are written with.
struct Fixture {
    cx: Cx,
    levels: LevelGraph,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    pair_of: CtorId,
    /// `Nat`, as a value, which is one parameter of a `Pair`.
    nat_ty: Value,
    /// `Pair(Nat, Nat)`, another one, so that two parameters can differ.
    pair_ty: Value,
    /// `add(a, b)` with `a` the variable at level 1 and `b` the one at level
    /// 0: a call of the recursive global, stuck while `a` is a variable.
    stuck: Value,
    /// `function (x: Nat) -> n`, with `n` the variable at level 0.
    under_binder: Value,
}

impl Fixture {
    /// The prelude of `lus_core::testing`, with the builtins set when `binary`
    /// asks for it, moved into a context, and the two open terms a test needs.
    fn new(binary: bool) -> Fixture {
        let mut prelude = Prelude::new(binary);
        let nat_ty = Value::TypeCon(prelude.nat, args(Vec::new()));
        let pair_ty = Value::TypeCon(prelude.pair, args(vec![nat_ty.clone(), nat_ty.clone()]));
        let (nat, zero, succ, pair_of, add) = (
            prelude.nat,
            prelude.zero,
            prelude.succ,
            prelude.pair_of,
            prelude.add,
        );
        let levels = prelude.b.level_graph();
        let mut cx = prelude.b.take_cx();

        // The builder handed its store over, so what is left is added here.
        let store = cx.store_mut();
        let head = store.add(Term::Global(add), Origin::CHECKER);
        let first = store.add(Term::Var(Ix(1)), Origin::CHECKER);
        let second = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let arguments = store.add_terms(&[first, second]);
        let call = store.add(Term::App(head, arguments), Origin::CHECKER);
        let stuck = ok(eval(&cx, &context(2), call));

        let pi = a_function_type(&mut cx, nat);
        let under_binder = ok(eval(&cx, &context(1), pi));

        Fixture {
            cx,
            levels,
            nat,
            zero,
            succ,
            pair_of,
            nat_ty,
            pair_ty,
            stuck,
            under_binder,
        }
    }

    /// The equations, taken at `depth` binders.
    fn run(&mut self, depth: u32, equations: &[(Value, Value)]) -> Indices {
        ok(unify_indices(
            &mut self.cx,
            &mut self.levels,
            Lvl(depth),
            Origin::CHECKER,
            equations,
        ))
    }

    /// `zero`, as a constructor value and not as a number.
    fn zero(&self) -> Value {
        Value::Ctor(self.zero, args(Vec::new()))
    }

    /// `succ(value)`.
    fn succ(&self, value: Value) -> Value {
        Value::Ctor(self.succ, args(vec![value]))
    }

    /// `pair(A, B, first, second)`: a value holds the parameters of its type
    /// in front of its fields.
    fn pair(&self, params: (Value, Value), fields: (Value, Value)) -> Value {
        Value::Ctor(
            self.pair_of,
            args(vec![params.0, params.1, fields.0, fields.1]),
        )
    }

    /// The variable at that level.
    fn var(&self, level: u32) -> Value {
        Value::var(Lvl(level))
    }
}

/// `function (x: Nat) -> n`, where `n` is the one variable of the context:
/// under the binder it is index 1.
fn a_function_type(cx: &mut Cx, nat: lus_core::ids::TypeConId) -> TermId {
    let store = cx.store_mut();
    let ty = store.add(Term::TypeCon(nat), Origin::CHECKER);
    let binder = Binder::new(Name(0), ty, Written::from_mark(Mark::Many), false);
    let telescope = store.add_telescope(&[binder]);
    let result = store.add(Term::Var(Ix(1)), Origin::CHECKER);
    store.add(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin::CHECKER,
    )
}

// ---- the five rules ---------------------------------------------------------

#[test]
fn two_sides_that_are_already_equal_are_dropped() {
    // The K rule of `lang.md` 2.6: nothing is learnt and nothing fails.
    let mut f = Fixture::new(true);
    let (left, right) = (f.var(0), f.var(0));
    let answer = f.run(2, &[(left, right)]);
    assert_eq!(levels_of(&answer), Vec::<Lvl>::new());
}

#[test]
fn each_side_is_forced_before_the_rules_run() {
    // `n` is already defined as `zero` by the branch around this, so `n = zero`
    // is the K rule and not a second definition.
    let mut f = Fixture::new(true);
    let zero = f.zero();
    f.cx.push_def(Lvl(0), zero.clone());
    let n = f.var(0);
    let answer = f.run(1, &[(n, zero)]);
    assert_eq!(levels_of(&answer), Vec::<Lvl>::new());
    assert_eq!(f.cx.def_count(), 1, "the definition around it stays");
}

#[test]
fn a_variable_against_a_value_that_does_not_mention_it_is_defined() {
    let mut f = Fixture::new(true);
    let value = f.succ(f.var(0));
    let m = f.var(1);
    let answer = f.run(2, &[(value, m)]);
    assert_eq!(levels_of(&answer), vec![Lvl(1)]);
    // The definition is in force at once, so the variable forces to `succ(n)`.
    let forced = ok(force(&f.cx, Value::var(Lvl(1))));
    assert!(
        matches!(forced, Value::Ctor(id, _) if id == f.succ),
        "found {forced:?}"
    );
}

#[test]
fn a_variable_against_a_call_that_does_not_compute_is_defined_as_the_call() {
    // `k = add(a, b)`: forcing the call gives the `match` of its body, and
    // the definition keeps the call as it was written (`lang.md` 3.2).
    let mut f = Fixture::new(true);
    let stuck = f.stuck.clone();
    let k = f.var(2);
    let answer = f.run(3, &[(k, stuck)]);
    let Indices::Yes(made) = &answer else {
        panic!("expected a fit, found {answer:?}");
    };
    assert!(
        matches!(
            made.as_slice(),
            [(Lvl(2), Value::Unfold(UnfoldHead::Global(_), _, _))]
        ),
        "found {made:?}"
    );
}

#[test]
fn the_variable_bound_later_takes_the_definition() {
    // Both sides are variables, so what the branch learns is written in terms
    // of what was in scope before it, regardless of equation order.
    for swapped in [false, true] {
        let mut f = Fixture::new(true);
        let (outer, inner) = (f.var(0), f.var(2));
        let equation = if swapped {
            (outer, inner)
        } else {
            (inner, outer)
        };
        let answer = f.run(3, &[equation]);
        assert_eq!(levels_of(&answer), vec![Lvl(2)], "swapped: {swapped}");
    }
}

#[test]
fn a_variable_under_a_constructor_does_not_unify() {
    // `n = succ(n)` has no solution: no term is a proper part of itself.
    let mut f = Fixture::new(true);
    let cyclic = f.succ(f.var(0));
    let n = f.var(0);
    let answer = f.run(1, &[(n, cyclic)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
}

#[test]
fn a_variable_deep_under_constructors_does_not_unify() {
    let mut f = Fixture::new(true);
    let inner = f.succ(f.var(0));
    let deep = f.pair((f.nat_ty.clone(), f.nat_ty.clone()), (f.zero(), inner));
    let n = f.var(0);
    let answer = f.run(1, &[(deep, n)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
}

#[test]
fn one_constructor_gives_the_equations_of_its_fields_and_not_of_its_parameters() {
    // The two parameters differ on purpose: they are left out, so the answer
    // rests on the fields alone, and both fields give a definition.
    let mut f = Fixture::new(true);
    let left = f.pair((f.nat_ty.clone(), f.nat_ty.clone()), (f.var(0), f.var(1)));
    let right = f.pair((f.pair_ty.clone(), f.nat_ty.clone()), (f.zero(), f.var(2)));
    let answer = f.run(3, &[(left, right)]);
    assert_eq!(levels_of(&answer), vec![Lvl(0), Lvl(2)]);
}

#[test]
fn two_different_constructors_do_not_unify() {
    let mut f = Fixture::new(true);
    let succ = f.succ(f.var(0));
    let zero = f.zero();
    let answer = f.run(1, &[(succ, zero)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
}

#[test]
fn an_equation_that_no_rule_fits_stays_open() {
    // `succ(n)` against `add(a, b)`, which does not reduce: the answer is
    // neither yes nor no, and LUS2005 shows the two values.
    let mut f = Fixture::new(true);
    let succ = f.succ(f.var(2));
    let stuck = f.stuck.clone();
    let answer = f.run(3, &[(succ, stuck)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

#[test]
fn a_variable_under_a_stuck_call_is_open_and_not_no() {
    // `a = add(a, b)` is neither ruled out nor solved: the variable is under a
    // call, which no rule of 2.6 reads through.
    let mut f = Fixture::new(true);
    let a = f.var(1);
    let stuck = f.stuck.clone();
    let answer = f.run(2, &[(a, stuck)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

#[test]
fn a_variable_under_a_binder_is_open() {
    // `n = function (x: Nat) -> n`: no rule of 2.6 reads through a binder.
    let mut f = Fixture::new(true);
    let n = f.var(0);
    let pi = f.under_binder.clone();
    let answer = f.run(1, &[(n, pi)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

/// A decided hole whose goal is `goal`, applied to the one variable of the
/// context.
fn decided_at_the_variable(cx: &mut Cx, goal: TermId) -> Value {
    let store = cx.store_mut();
    let id = store.add_decided(DecidedData {
        goal,
        hypotheses: Range::empty(),
        certificate: None,
    });
    let head = store.add(Term::Decided(id), Origin::CHECKER);
    let variable = store.add(Term::Var(Ix(0)), Origin::CHECKER);
    let arguments = store.add_terms(&[variable]);
    let call = store.add(Term::App(head, arguments), Origin::CHECKER);
    ok(eval(cx, &context(1), call))
}

#[test]
fn a_variable_a_decided_hole_is_applied_to_and_its_goal_does_not_read_is_defined() {
    // `n = hole(n)`, where the hole proves `function (x: Nat) -> Nat` and so
    // `Nat` at `n`: the goal was closed over `n` and does not read it, so
    // the term does not mention the variable (`lang.md` 2.6, 3.1).
    let mut f = Fixture::new(true);
    let nat = f.nat;
    let store = f.cx.store_mut();
    let ty = store.add(Term::TypeCon(nat), Origin::CHECKER);
    let binder = Binder::new(Name(0), ty, Written::from_mark(Mark::Many), false);
    let telescope = store.add_telescope(&[binder]);
    let goal = store.add(Term::Pi(telescope, ty, PiClass::Computed), Origin::CHECKER);
    let hole = decided_at_the_variable(&mut f.cx, goal);
    let n = f.var(0);
    let answer = f.run(1, &[(n, hole)]);
    assert_eq!(levels_of(&answer), vec![Lvl(0)]);
}

#[test]
fn a_variable_the_goal_of_a_decided_hole_reads_is_open() {
    // `n = hole(n)`, where the hole proves `function (x: Nat) -> x`: the
    // goal at `n` is `n`, under a term no rule of 2.6 reads through.
    let mut f = Fixture::new(true);
    let nat = f.nat;
    let store = f.cx.store_mut();
    let ty = store.add(Term::TypeCon(nat), Origin::CHECKER);
    let binder = Binder::new(Name(0), ty, Written::from_mark(Mark::Many), false);
    let telescope = store.add_telescope(&[binder]);
    let result = store.add(Term::Var(Ix(0)), Origin::CHECKER);
    let goal = store.add(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin::CHECKER,
    );
    let hole = decided_at_the_variable(&mut f.cx, goal);
    let n = f.var(0);
    let answer = f.run(1, &[(n, hole)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

#[test]
fn a_variable_against_an_array_type_that_does_not_mention_it_is_defined() {
    // `m = Array(Nat, n)`: the variable is in neither part of the type, so
    // the term does not mention it.
    let mut f = Fixture::new(true);
    let array = Value::Array(std::rc::Rc::new((f.nat_ty.clone(), f.var(0))));
    let m = f.var(1);
    let answer = f.run(2, &[(m, array)]);
    assert_eq!(levels_of(&answer), vec![Lvl(1)]);
}

#[test]
fn a_variable_in_the_length_of_an_array_type_is_open() {
    // `n = Array(Nat, n)`: the array type is a type former, and no rule of
    // 2.6 reads its length back out.
    let mut f = Fixture::new(true);
    let array = Value::Array(std::rc::Rc::new((f.nat_ty.clone(), f.var(0))));
    let n = f.var(0);
    let answer = f.run(1, &[(n, array)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

// ---- closed numbers ---------------------------------------------------------

#[test]
fn a_closed_number_counts_as_succ_of_the_number_before_it() {
    let mut f = Fixture::new(true);
    let succ = f.succ(f.var(0));
    let answer = f.run(1, &[(Value::Nat(big(3)), succ)]);
    assert_eq!(levels_of(&answer), vec![Lvl(0)]);
    let forced = ok(force(&f.cx, Value::var(Lvl(0))));
    assert!(
        matches!(forced, Value::Nat(ref n) if *n == big(2)),
        "found {forced:?}"
    );
}

#[test]
fn zero_and_a_closed_number_that_is_not_zero_do_not_unify() {
    let mut f = Fixture::new(true);
    let zero = f.zero();
    let answer = f.run(1, &[(Value::Nat(big(2)), zero)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
}

#[test]
fn without_the_builtins_a_closed_number_is_no_constructor() {
    // The rules of `lang.md` 2.11 need the names; with none set none of them
    // fires, and the answer is open rather than wrong.
    let mut f = Fixture::new(false);
    let succ = f.succ(f.var(0));
    let answer = f.run(1, &[(Value::Nat(big(3)), succ)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

// ---- what the indices of a type look like -----------------------------------

#[test]
fn nil_does_not_fit_a_vector_of_succ() {
    // `Vec(T, succ(n))` matched against `nil : Vec(T, zero)`: the one index
    // gives `zero = succ(n)`, two different constructors.
    let mut f = Fixture::new(true);
    let zero = f.zero();
    let index = f.succ(f.var(0));
    let answer = f.run(1, &[(zero, index)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
}

#[test]
fn cons_refines_the_length_of_a_vector_of_a_variable() {
    // `Vec(T, n)` against `cons : Vec(T, succ(len))`, with `len` the field
    // that was just brought into scope: `n` learns `succ(len)`.
    let mut f = Fixture::new(true);
    let ctor_index = f.succ(f.var(1));
    let n = f.var(0);
    let answer = f.run(2, &[(ctor_index, n)]);
    assert_eq!(levels_of(&answer), vec![Lvl(0)]);
}

#[test]
fn a_length_that_is_already_a_successor_teaches_the_field_instead() {
    // `Vec(T, succ(n))` against `cons : Vec(T, succ(len))`: the two successors
    // give `len = n`, and `len` is the one bound later.
    let mut f = Fixture::new(true);
    let ctor_index = f.succ(f.var(1));
    let scrutinee_index = f.succ(f.var(0));
    let answer = f.run(2, &[(ctor_index, scrutinee_index)]);
    assert_eq!(levels_of(&answer), vec![Lvl(1)]);
}

#[test]
fn an_index_that_is_a_stuck_call_leaves_the_question_open() {
    // `Vec(T, add(a, b))` against `nil : Vec(T, zero)`.
    let mut f = Fixture::new(true);
    let zero = f.zero();
    let stuck = f.stuck.clone();
    let answer = f.run(2, &[(zero, stuck)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

// ---- the definitions --------------------------------------------------------

#[test]
fn the_definitions_come_in_the_order_the_equations_did() {
    let mut f = Fixture::new(true);
    let succ = f.succ(f.var(0));
    let zero = f.zero();
    let (m, k) = (f.var(2), f.var(1));
    let answer = f.run(3, &[(succ, m), (k, zero)]);
    assert_eq!(levels_of(&answer), vec![Lvl(2), Lvl(1)]);
    assert_eq!(f.cx.def_count(), 2, "a fit leaves its definitions in force");
}

#[test]
fn an_equation_sees_what_the_ones_before_it_settled() {
    // `succ(n) = m` first, and then `m = succ(n)`: the second is the K rule,
    // because the first one is already in force.
    let mut f = Fixture::new(true);
    let first = f.succ(f.var(0));
    let second = f.succ(f.var(0));
    let (m, again) = (f.var(1), f.var(1));
    let answer = f.run(2, &[(first, m), (again, second)]);
    assert_eq!(levels_of(&answer), vec![Lvl(1)]);
}

#[test]
fn a_failure_leaves_the_definitions_as_it_found_them() {
    let mut f = Fixture::new(true);
    let outer = f.zero();
    f.cx.push_def(Lvl(0), outer);
    let before = f.cx.def_count();

    // The first equation defines, the second cannot hold.
    let succ = f.succ(f.var(1));
    let zero = f.zero();
    let cyclic = f.succ(f.var(2));
    let m = f.var(2);
    let answer = f.run(3, &[(succ, m), (zero, cyclic)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
    assert_eq!(f.cx.def_count(), before);
}

#[test]
fn an_open_answer_leaves_the_definitions_as_it_found_them() {
    let mut f = Fixture::new(true);
    let before = f.cx.def_count();
    // The first equation defines `m`, and the second is one no rule fits.
    let succ = f.succ(f.var(1));
    let m = f.var(2);
    let stuck = f.stuck.clone();
    let n = f.var(0);
    let answer = f.run(3, &[(succ, m), (n, stuck)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
    assert_eq!(f.cx.def_count(), before);
}

#[test]
fn no_equations_at_all_is_a_fit_with_nothing_learnt() {
    // A type with no indices, which is every branch of `Nat`.
    let mut f = Fixture::new(true);
    let answer = f.run(0, &[]);
    assert_eq!(levels_of(&answer), Vec::<Lvl>::new());
    assert!(answer.fits());
}

#[test]
fn a_constructor_that_does_not_hold_every_field_leaves_the_question_open() {
    let mut f = Fixture::new(true);
    let whole = f.pair((f.nat_ty.clone(), f.nat_ty.clone()), (f.zero(), f.var(0)));
    let partial = Value::Ctor(f.pair_of, args(vec![f.nat_ty.clone(), f.nat_ty.clone()]));
    let answer = f.run(1, &[(whole, partial)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

// ---- what an answer carries -------------------------------------------------

#[test]
fn an_open_answer_carries_the_equation_as_it_stood() {
    // `add` is recursive, so forcing its call gives the `match` of its body.
    // The answer holds the call as it was written, which is what an error
    // shows.
    let mut f = Fixture::new(true);
    let zero = f.zero();
    let stuck = f.stuck.clone();
    let answer = f.run(2, &[(zero, stuck)]);
    let Indices::Open { left, right } = &answer else {
        panic!("expected an open answer, found {answer:?}");
    };
    assert!(matches!(left, Value::Ctor(..)), "found {left:?}");
    assert!(
        matches!(right, Value::Unfold(UnfoldHead::Global(_), _, _)),
        "found {right:?}"
    );
}

#[test]
fn a_no_answer_carries_the_equation_as_it_stood() {
    let mut f = Fixture::new(true);
    let zero = f.zero();
    let answer = f.run(1, &[(Value::Nat(big(2)), zero)]);
    let Indices::No { left, right } = &answer else {
        panic!("expected a refusal, found {answer:?}");
    };
    assert!(
        matches!(left, Value::Nat(n) if *n == big(2)),
        "found {left:?}"
    );
    assert!(matches!(right, Value::Ctor(..)), "found {right:?}");
}

#[test]
fn the_fields_of_a_constructor_pair_are_the_equations_that_answer() {
    // The answer is about the fields and not about the pair they came from.
    let mut f = Fixture::new(true);
    let left = f.succ(f.zero());
    let right = f.succ(f.var(0));
    let cyclic = f.succ(right.clone());
    let answer = f.run(1, &[(left, cyclic)]);
    let Indices::No { left, right } = &answer else {
        panic!("expected a refusal, found {answer:?}");
    };
    // `succ(zero) = succ(succ(n))` gives `zero = succ(n)`.
    assert!(
        matches!(left, Value::Ctor(id, _) if *id == f.zero),
        "found {left:?}"
    );
    assert!(
        matches!(right, Value::Ctor(id, _) if *id == f.succ),
        "found {right:?}"
    );
}

// ---- what an error leaves behind --------------------------------------------

#[test]
fn an_error_leaves_the_definitions_as_it_found_them() {
    // A variable defined as itself makes `force` iterate until the depth
    // runs out. The definitions the equations before it made go away all the
    // same, so the caller can go on and report something else.
    let mut f = Fixture::new(true);
    f.cx.push_def(Lvl(0), Value::var(Lvl(0)));
    let before = f.cx.def_count();
    let succ = f.succ(f.var(1));
    let (m, looping, zero) = (f.var(2), f.var(0), f.zero());
    let answer = unify_indices(
        &mut f.cx,
        &mut f.levels,
        Lvl(3),
        Origin::CHECKER,
        &[(succ, m), (looping, zero)],
    );
    assert_eq!(answer.err(), Some(CoreError::TooDeep));
    assert_eq!(f.cx.def_count(), before);
}

// ---- closed numbers that are far apart --------------------------------------

#[test]
fn two_closed_numbers_are_compared_as_numbers_and_not_peeled() {
    // Counting `20000` down to `10001` one `succ` at a time would pass the
    // depth the core stops at.
    let mut f = Fixture::new(true);
    let answer = f.run(0, &[(Value::Nat(big(20000)), Value::Nat(big(10001)))]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");

    let answer = f.run(0, &[(Value::Nat(big(20000)), Value::Nat(big(20000)))]);
    assert_eq!(levels_of(&answer), Vec::<Lvl>::new());
}

#[test]
fn a_closed_number_against_a_constructor_still_peels_one() {
    let mut f = Fixture::new(true);
    let succ = f.succ(f.var(0));
    let answer = f.run(1, &[(Value::Nat(big(20000)), succ)]);
    assert_eq!(levels_of(&answer), vec![Lvl(0)]);
    let forced = ok(force(&f.cx, Value::var(Lvl(0))));
    assert!(
        matches!(forced, Value::Nat(ref n) if *n == big(19999)),
        "found {forced:?}"
    );
}

// ---- a constructor that is not there yet ------------------------------------

#[test]
fn a_constructor_that_holds_fewer_than_its_parameters_is_open() {
    // Two `pair`s holding their parameters and no field. Skipping the
    // parameters without looking made both sides "no fields at all" and the
    // answer a wrong `Yes`.
    let mut f = Fixture::new(true);
    let one = Value::Ctor(f.pair_of, args(vec![f.nat_ty.clone(), f.nat_ty.clone()]));
    let other = Value::Ctor(f.pair_of, args(vec![f.pair_ty.clone(), f.nat_ty.clone()]));
    let answer = f.run(0, &[(one, other)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}

#[test]
fn a_constructor_that_holds_fewer_than_its_fields_is_open_on_either_side() {
    let mut f = Fixture::new(true);
    let whole = f.pair((f.nat_ty.clone(), f.nat_ty.clone()), (f.zero(), f.var(0)));
    let partial = Value::Ctor(
        f.pair_of,
        args(vec![f.nat_ty.clone(), f.nat_ty.clone(), f.zero()]),
    );
    let answer = f.run(1, &[(whole.clone(), partial.clone())]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
    let answer = f.run(1, &[(partial, whole)]);
    assert!(matches!(answer, Indices::Open { .. }), "found {answer:?}");
}
