//! Index unification (`lang.md` 2.6), on values built by hand with
//! `lus_core::testing`.
//!
//! Every rule of 2.6 has a test here, and so has what the rules leave behind:
//! the order of the definitions a `Yes` makes, and that a `No` or an `Open`
//! pops whatever it pushed.

use lus_core::eval::{Cx, eval, force};
use lus_core::index_unify::{Equation, Indices, unify_indices};
use lus_core::level::LevelGraph;
use lus_core::nat::BigUint;
use lus_core::region::Region;
use lus_core::testing::Prelude;
use lus_core::value::{Args, Env, UnfoldHead, Value};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, Ix, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_term::term::{Binder, DecidedData, PiClass, Range, Side, Step, Term, Written};

/// The answer, or a test that fails saying what the core said.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A small number as the big integer a closed `Natural` is kept in.
fn big(value: u64) -> BigUint {
    BigUint::from(value)
}

/// An environment of `depth` variables: the context a term is read in.
fn context(region: &Region, depth: u32) -> Env<'_> {
    (0..depth).fold(Env::empty(), |env, level| {
        env.push(region, Value::var(Lvl(level)))
    })
}

/// A list of values, as one shared run.
fn args<'r>(region: &'r Region, values: Vec<Value<'r>>) -> Args<'r> {
    region.run(values)
}

/// The definitions a fit made, by the level each one is for.
fn levels_of(answer: &Indices<'_>) -> Vec<Lvl> {
    match answer {
        Indices::Yes { made, .. } => made.iter().map(|(level, _)| *level).collect(),
        other => panic!("expected a fit, found {other:?}"),
    }
}

/// Whether the answer is a fit that leaves an equation no rule fits.
fn is_open(answer: &Indices<'_>) -> bool {
    matches!(answer, Indices::Yes { open, .. } if !open.is_empty())
}

/// The first equation a fit leaves open.
fn first_open<'r>(answer: &Indices<'r>) -> (Value<'r>, Value<'r>) {
    match answer {
        Indices::Yes { open, .. } if !open.is_empty() => {
            (open[0].equation.left, open[0].equation.right)
        }
        other => panic!("expected an open answer, found {other:?}"),
    }
}

/// What the fixture hands a test: the context to evaluate in, the level graph,
/// and the pieces of the prelude the equations are written with.
struct Fixture<'r> {
    cx: Cx<'r>,
    levels: LevelGraph,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    pair_of: CtorId,
    /// `Natural`, as a value, which is one parameter of a `Pair`.
    nat_ty: Value<'r>,
    /// `Pair(Natural, Natural)`, another one, so that two parameters can differ.
    pair_ty: Value<'r>,
    /// `natural_sum(a, b)` with `a` the variable at level 1 and `b` the one at level
    /// 0: a call of the recursive global, stuck while `a` is a variable.
    stuck: Value<'r>,
    /// `function (x: Natural) -> n`, with `n` the variable at level 0.
    under_binder: Value<'r>,
}

impl<'r> Fixture<'r> {
    /// The prelude of `lus_core::testing`, with the builtins set when `binary`
    /// asks for it, moved into a context, and the two open terms a test needs.
    fn new(region: &'r Region, binary: bool) -> Fixture<'r> {
        let mut prelude = Prelude::new(binary);
        let nat_ty = Value::own_type_con(prelude.nat, args(region, Vec::new()));
        let pair_ty = Value::own_type_con(prelude.pair, args(region, vec![nat_ty, nat_ty]));
        let (nat, zero, succ, pair_of, add) = (
            prelude.nat,
            prelude.zero,
            prelude.succ,
            prelude.pair_of,
            prelude.add,
        );
        let levels = prelude.b.level_graph();
        let mut cx = prelude.b.take_cx(region);

        // The builder handed its store over, so what is left is added here.
        let store = cx.store_mut();
        let head = store.add(Term::own_global(add), Origin::CHECKER);
        let first = store.add(Term::Var(Ix(1)), Origin::CHECKER);
        let second = store.add(Term::Var(Ix(0)), Origin::CHECKER);
        let arguments = store.add_terms(&[first, second]);
        let call = store.add(Term::App(head, arguments), Origin::CHECKER);
        let stuck = ok(eval(&cx, &context(region, 2), call));

        let pi = a_function_type(&mut cx, nat);
        let under_binder = ok(eval(&cx, &context(region, 1), pi));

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
    fn run(&mut self, depth: u32, equations: &[(Value<'r>, Value<'r>)]) -> Indices<'r> {
        let equations: Vec<Equation<'r>> = equations
            .iter()
            .map(|&(left, right)| Equation::untyped(left, right))
            .collect();
        ok(unify_indices(
            &mut self.cx,
            &mut self.levels,
            Lvl(depth),
            Origin::CHECKER,
            &equations,
        ))
    }

    /// `zero`, as a constructor value and not as a number.
    fn zero(&self) -> Value<'r> {
        Value::own_ctor(self.zero, args(self.cx.region(), Vec::new()))
    }

    /// `successor(value)`.
    fn succ(&self, value: Value<'r>) -> Value<'r> {
        Value::own_ctor(self.succ, args(self.cx.region(), vec![value]))
    }

    /// `pair(A, B, first, second)`: a value holds the parameters of its type
    /// in front of its fields.
    fn pair(&self, params: (Value<'r>, Value<'r>), fields: (Value<'r>, Value<'r>)) -> Value<'r> {
        Value::own_ctor(
            self.pair_of,
            args(
                self.cx.region(),
                vec![params.0, params.1, fields.0, fields.1],
            ),
        )
    }

    /// The variable at that level.
    fn var(&self, level: u32) -> Value<'r> {
        Value::var(Lvl(level))
    }
}

/// `function (x: Natural) -> n`, where `n` is the one variable of the context:
/// under the binder it is index 1.
fn a_function_type(cx: &mut Cx<'_>, nat: lus_term::ids::TypeConId) -> TermId {
    let store = cx.store_mut();
    let ty = store.add(Term::own_type_con(nat), Origin::CHECKER);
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
    let region = Region::new();
    // The K rule of `lang.md` 2.6: nothing is learnt and nothing fails.
    let mut f = Fixture::new(&region, true);
    let (left, right) = (f.var(0), f.var(0));
    let answer = f.run(2, &[(left, right)]);
    assert_eq!(levels_of(&answer), Vec::<Lvl>::new());
}

#[test]
fn each_side_is_forced_before_the_rules_run() {
    let region = Region::new();
    // `n` is already defined as `zero` by the branch around this, so `n = zero`
    // is the K rule and not a second definition.
    let mut f = Fixture::new(&region, true);
    let zero = f.zero();
    f.cx.push_def(Lvl(0), zero);
    let n = f.var(0);
    let answer = f.run(1, &[(n, zero)]);
    assert_eq!(levels_of(&answer), Vec::<Lvl>::new());
    assert_eq!(f.cx.def_count(), 1, "the definition around it stays");
}

#[test]
fn a_variable_against_a_value_that_does_not_mention_it_is_defined() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let value = f.succ(f.var(0));
    let m = f.var(1);
    let answer = f.run(2, &[(value, m)]);
    assert_eq!(levels_of(&answer), vec![Lvl(1)]);
    // The definition is in force at once, so the variable forces to `successor(n)`.
    let forced = ok(force(&f.cx, Value::var(Lvl(1))));
    assert!(
        matches!(forced, Value::Ctor(id, ..) if id == f.succ),
        "found {forced:?}"
    );
}

#[test]
fn a_variable_against_a_call_that_does_not_compute_is_defined_as_the_call() {
    let region = Region::new();
    // `k = natural_sum(a, b)`: forcing the call gives the `match` of its body, and
    // the definition keeps the call as it was written (`lang.md` 3.2).
    let mut f = Fixture::new(&region, true);
    let stuck = f.stuck;
    let k = f.var(2);
    let answer = f.run(3, &[(k, stuck)]);
    let Indices::Yes { made, .. } = &answer else {
        panic!("expected a fit, found {answer:?}");
    };
    assert!(
        matches!(
            made.as_slice(),
            [(Lvl(2), Value::Unfold(UnfoldHead::Global(..), _, _))]
        ),
        "found {made:?}"
    );
}

#[test]
fn the_variable_bound_later_takes_the_definition() {
    let region = Region::new();
    // Both sides are variables, so what the branch learns is written in terms
    // of what was in scope before it, regardless of equation order.
    for swapped in [false, true] {
        let mut f = Fixture::new(&region, true);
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
    let region = Region::new();
    // `n = successor(n)` has no solution: no term is a proper part of itself.
    let mut f = Fixture::new(&region, true);
    let cyclic = f.succ(f.var(0));
    let n = f.var(0);
    let answer = f.run(1, &[(n, cyclic)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
}

#[test]
fn a_variable_deep_under_constructors_does_not_unify() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let inner = f.succ(f.var(0));
    let deep = f.pair((f.nat_ty, f.nat_ty), (f.zero(), inner));
    let n = f.var(0);
    let answer = f.run(1, &[(deep, n)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
}

#[test]
fn one_constructor_gives_the_equations_of_its_fields_and_not_of_its_parameters() {
    let region = Region::new();
    // The two parameters differ on purpose: they are left out, so the answer
    // rests on the fields alone, and both fields give a definition.
    let mut f = Fixture::new(&region, true);
    let left = f.pair((f.nat_ty, f.nat_ty), (f.var(0), f.var(1)));
    let right = f.pair((f.pair_ty, f.nat_ty), (f.zero(), f.var(2)));
    let answer = f.run(3, &[(left, right)]);
    assert_eq!(levels_of(&answer), vec![Lvl(0), Lvl(2)]);
}

#[test]
fn two_different_constructors_do_not_unify() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let succ = f.succ(f.var(0));
    let zero = f.zero();
    let answer = f.run(1, &[(succ, zero)]);
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");
}

#[test]
fn an_equation_that_no_rule_fits_stays_open() {
    let region = Region::new();
    // `successor(n)` against `natural_sum(a, b)`, which does not reduce: the answer is
    // neither yes nor no, and LUS2005 shows the two values.
    let mut f = Fixture::new(&region, true);
    let succ = f.succ(f.var(2));
    let stuck = f.stuck;
    let answer = f.run(3, &[(succ, stuck)]);
    assert!(is_open(&answer), "found {answer:?}");
}

#[test]
fn a_variable_under_a_stuck_call_is_open_and_not_no() {
    let region = Region::new();
    // `a = natural_sum(a, b)` is neither ruled out nor solved: the variable is under a
    // call, which no rule of 2.6 reads through.
    let mut f = Fixture::new(&region, true);
    let a = f.var(1);
    let stuck = f.stuck;
    let answer = f.run(2, &[(a, stuck)]);
    assert!(is_open(&answer), "found {answer:?}");
}

#[test]
fn a_variable_under_a_binder_is_open() {
    let region = Region::new();
    // `n = function (x: Natural) -> n`: no rule of 2.6 reads through a binder.
    let mut f = Fixture::new(&region, true);
    let n = f.var(0);
    let pi = f.under_binder;
    let answer = f.run(1, &[(n, pi)]);
    assert!(is_open(&answer), "found {answer:?}");
}

/// A decided hole whose goal is `goal`, applied to the one variable of the
/// context.
fn decided_at_the_variable<'r>(cx: &mut Cx<'r>, goal: TermId) -> Value<'r> {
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
    ok(eval(cx, &context(cx.region(), 1), call))
}

#[test]
fn a_variable_a_decided_hole_is_applied_to_and_its_goal_does_not_read_is_defined() {
    let region = Region::new();
    // `n = hole(n)`, where the hole proves `function (x: Natural) -> Natural` and so
    // `Natural` at `n`: the goal was closed over `n` and does not read it, so
    // the term does not mention the variable (`lang.md` 2.6, 3.1).
    let mut f = Fixture::new(&region, true);
    let nat = f.nat;
    let store = f.cx.store_mut();
    let ty = store.add(Term::own_type_con(nat), Origin::CHECKER);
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
    let region = Region::new();
    // `n = hole(n)`, where the hole proves `function (x: Natural) -> x`: the
    // goal at `n` is `n`, under a term no rule of 2.6 reads through.
    let mut f = Fixture::new(&region, true);
    let nat = f.nat;
    let store = f.cx.store_mut();
    let ty = store.add(Term::own_type_con(nat), Origin::CHECKER);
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
    assert!(is_open(&answer), "found {answer:?}");
}

#[test]
fn a_variable_against_an_array_type_that_does_not_mention_it_is_defined() {
    let region = Region::new();
    // `m = Array(Natural, n)`: the variable is in neither part of the type, so
    // the term does not mention it.
    let mut f = Fixture::new(&region, true);
    let array = Value::Array(region.alloc((f.nat_ty, f.var(0))));
    let m = f.var(1);
    let answer = f.run(2, &[(m, array)]);
    assert_eq!(levels_of(&answer), vec![Lvl(1)]);
}

#[test]
fn a_variable_in_the_length_of_an_array_type_is_open() {
    let region = Region::new();
    // `n = Array(Natural, n)`: the array type is a type former, and no rule of
    // 2.6 reads its length back out.
    let mut f = Fixture::new(&region, true);
    let array = Value::Array(region.alloc((f.nat_ty, f.var(0))));
    let n = f.var(0);
    let answer = f.run(1, &[(n, array)]);
    assert!(is_open(&answer), "found {answer:?}");
}

// ---- closed numbers ---------------------------------------------------------

#[test]
fn a_closed_number_counts_as_succ_of_the_number_before_it() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let succ = f.succ(f.var(0));
    let answer = f.run(1, &[(Value::Nat(region.nat(big(3))), succ)]);
    assert_eq!(levels_of(&answer), vec![Lvl(0)]);
    let forced = ok(force(&f.cx, Value::var(Lvl(0))));
    assert!(
        matches!(forced, Value::Nat(n) if *n == big(2)),
        "found {forced:?}"
    );
}

#[test]
fn without_the_builtins_a_closed_number_is_no_constructor() {
    let region = Region::new();
    // The rules of `lang.md` 2.11 need the names; with none set none of them
    // fires, and the answer is open rather than wrong.
    let mut f = Fixture::new(&region, false);
    let succ = f.succ(f.var(0));
    let answer = f.run(1, &[(Value::Nat(region.nat(big(3))), succ)]);
    assert!(is_open(&answer), "found {answer:?}");
}

// ---- what the indices of a type look like -----------------------------------

#[test]
fn a_length_that_is_already_a_successor_teaches_the_field_instead() {
    let region = Region::new();
    // `ArrayList(T, successor(n))` against `cons : ArrayList(T, successor(count))`: the two successors
    // give `count = n`, and `count` is the one bound later.
    let mut f = Fixture::new(&region, true);
    let ctor_index = f.succ(f.var(1));
    let scrutinee_index = f.succ(f.var(0));
    let answer = f.run(2, &[(ctor_index, scrutinee_index)]);
    assert_eq!(levels_of(&answer), vec![Lvl(1)]);
}

// ---- the definitions --------------------------------------------------------

#[test]
fn the_definitions_come_in_the_order_the_equations_did() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let succ = f.succ(f.var(0));
    let zero = f.zero();
    let (m, k) = (f.var(2), f.var(1));
    let answer = f.run(3, &[(succ, m), (k, zero)]);
    assert_eq!(levels_of(&answer), vec![Lvl(2), Lvl(1)]);
    assert_eq!(f.cx.def_count(), 2, "a fit leaves its definitions in force");
}

#[test]
fn an_equation_sees_what_the_ones_before_it_settled() {
    let region = Region::new();
    // `successor(n) = m` first, and then `m = successor(n)`: the second is the K rule,
    // because the first one is already in force.
    let mut f = Fixture::new(&region, true);
    let first = f.succ(f.var(0));
    let second = f.succ(f.var(0));
    let (m, again) = (f.var(1), f.var(1));
    let answer = f.run(2, &[(first, m), (again, second)]);
    assert_eq!(levels_of(&answer), vec![Lvl(1)]);
}

#[test]
fn a_failure_leaves_the_definitions_as_it_found_them() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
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
fn an_open_answer_keeps_the_definitions_it_made() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let before = f.cx.def_count();
    // The first equation defines `m`, and the second is one no rule fits.
    let succ = f.succ(f.var(1));
    let m = f.var(2);
    let stuck = f.stuck;
    let n = f.var(0);
    let answer = f.run(3, &[(succ, m), (n, stuck)]);
    assert!(is_open(&answer), "found {answer:?}");
    assert_eq!(f.cx.def_count(), before + 1);
}

#[test]
fn a_clash_after_an_open_equation_omits_the_constructor() {
    let region = Region::new();
    // `successor(n) = natural_sum(a, b)` fits no rule, and `zero = successor(m)`
    // after it clashes: the constructor is omitted (`lang.md` 2.6).
    let mut f = Fixture::new(&region, true);
    let before = f.cx.def_count();
    let succ = f.succ(f.var(2));
    let stuck = f.stuck;
    let zero = f.zero();
    let other = f.succ(f.var(2));
    let answer = f.run(3, &[(succ, stuck), (zero, other)]);
    let Indices::No { trace, .. } = &answer else {
        panic!("expected a refusal, found {answer:?}");
    };
    assert!(
        matches!(trace.as_slice(), [Step::Clash(1)]),
        "found {trace:?}"
    );
    assert_eq!(f.cx.def_count(), before);
}

#[test]
fn an_open_equation_is_read_again_after_a_later_definition() {
    let region = Region::new();
    // `natural_sum(a, b) = zero` fits no rule while `a` is a variable. The
    // second equation, `a = zero`, defines it, and the first is read again:
    // `natural_sum(zero, b)` computes to `b`, which is solved. The trace names
    // the equations by number.
    let mut f = Fixture::new(&region, true);
    let stuck = f.stuck;
    let a = f.var(0);
    let answer = f.run(2, &[(stuck, f.zero()), (a, f.zero())]);
    let Indices::Yes { trace, open, .. } = &answer else {
        panic!("expected a fit, found {answer:?}");
    };
    assert!(open.is_empty(), "found {open:?}");
    assert!(
        matches!(
            trace.as_slice(),
            [Step::Solve(1, Side::Left), Step::Solve(0, Side::Left)]
        ),
        "found {trace:?}"
    );
}

// ---- what an answer carries -------------------------------------------------

#[test]
fn an_open_answer_carries_the_equation_as_it_stood() {
    let region = Region::new();
    // `natural_sum` is recursive, so forcing its call gives the `match` of its body.
    // The answer holds the call as it was written, which is what an error
    // shows.
    let mut f = Fixture::new(&region, true);
    let zero = f.zero();
    let stuck = f.stuck;
    let answer = f.run(2, &[(zero, stuck)]);
    let (left, right) = &first_open(&answer);
    assert!(matches!(left, Value::Ctor(..)), "found {left:?}");
    assert!(
        matches!(right, Value::Unfold(UnfoldHead::Global(..), _, _)),
        "found {right:?}"
    );
}

#[test]
fn a_no_answer_carries_the_equation_as_it_stood() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let zero = f.zero();
    let answer = f.run(1, &[(Value::Nat(region.nat(big(2))), zero)]);
    let Indices::No { left, right, .. } = &answer else {
        panic!("expected a refusal, found {answer:?}");
    };
    assert!(
        matches!(left, Value::Nat(n) if **n == big(2)),
        "found {left:?}"
    );
    assert!(matches!(right, Value::Ctor(..)), "found {right:?}");
}

#[test]
fn the_fields_of_a_constructor_pair_are_the_equations_that_answer() {
    let region = Region::new();
    // The answer is about the fields and not about the pair they came from.
    let mut f = Fixture::new(&region, true);
    let left = f.succ(f.zero());
    let right = f.succ(f.var(0));
    let cyclic = f.succ(right);
    let answer = f.run(1, &[(left, cyclic)]);
    let Indices::No { left, right, .. } = &answer else {
        panic!("expected a refusal, found {answer:?}");
    };
    // `successor(zero) = successor(successor(n))` gives `zero = successor(n)`.
    assert!(
        matches!(left, Value::Ctor(id, ..) if *id == f.zero),
        "found {left:?}"
    );
    assert!(
        matches!(right, Value::Ctor(id, ..) if *id == f.succ),
        "found {right:?}"
    );
}

// ---- what an error leaves behind --------------------------------------------

#[test]
fn an_error_leaves_the_definitions_as_it_found_them() {
    let region = Region::new();
    // A variable defined as itself makes `force` iterate until the depth
    // runs out. The definitions the equations before it made go away all the
    // same, so the caller can go on and report something else.
    let mut f = Fixture::new(&region, true);
    f.cx.push_def(Lvl(0), Value::var(Lvl(0)));
    let before = f.cx.def_count();
    let succ = f.succ(f.var(1));
    let (m, looping, zero) = (f.var(2), f.var(0), f.zero());
    let answer = unify_indices(
        &mut f.cx,
        &mut f.levels,
        Lvl(3),
        Origin::CHECKER,
        &[Equation::untyped(succ, m), Equation::untyped(looping, zero)],
    );
    assert_eq!(answer.err(), Some(CoreError::TooDeep));
    assert_eq!(f.cx.def_count(), before);
}

// ---- closed numbers that are far apart --------------------------------------

#[test]
fn two_closed_numbers_are_compared_as_numbers_and_not_peeled() {
    let region = Region::new();
    // Counting `20000` down to `10001` one `successor` at a time would pass the
    // depth the core stops at.
    let mut f = Fixture::new(&region, true);
    let answer = f.run(
        0,
        &[(
            Value::Nat(region.nat(big(20000))),
            Value::Nat(region.nat(big(10001))),
        )],
    );
    assert!(matches!(answer, Indices::No { .. }), "found {answer:?}");

    let answer = f.run(
        0,
        &[(
            Value::Nat(region.nat(big(20000))),
            Value::Nat(region.nat(big(20000))),
        )],
    );
    assert_eq!(levels_of(&answer), Vec::<Lvl>::new());
}

#[test]
fn a_closed_number_against_a_constructor_still_peels_one() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let succ = f.succ(f.var(0));
    let answer = f.run(1, &[(Value::Nat(region.nat(big(20000))), succ)]);
    assert_eq!(levels_of(&answer), vec![Lvl(0)]);
    let forced = ok(force(&f.cx, Value::var(Lvl(0))));
    assert!(
        matches!(forced, Value::Nat(n) if *n == big(19999)),
        "found {forced:?}"
    );
}

// ---- a constructor that is not there yet ------------------------------------

#[test]
fn a_constructor_that_holds_fewer_than_its_parameters_is_open() {
    let region = Region::new();
    // Two `pair`s holding their parameters and no field. Skipping the
    // parameters without looking made both sides "no fields at all" and the
    // answer a wrong `Yes`.
    let mut f = Fixture::new(&region, true);
    let one = Value::own_ctor(f.pair_of, args(&region, vec![f.nat_ty, f.nat_ty]));
    let other = Value::own_ctor(f.pair_of, args(&region, vec![f.pair_ty, f.nat_ty]));
    let answer = f.run(0, &[(one, other)]);
    assert!(is_open(&answer), "found {answer:?}");
}

#[test]
fn a_constructor_that_holds_fewer_than_its_fields_is_open_on_either_side() {
    let region = Region::new();
    let mut f = Fixture::new(&region, true);
    let whole = f.pair((f.nat_ty, f.nat_ty), (f.zero(), f.var(0)));
    let partial = Value::own_ctor(f.pair_of, args(&region, vec![f.nat_ty, f.nat_ty, f.zero()]));
    let answer = f.run(1, &[(whole, partial)]);
    assert!(is_open(&answer), "found {answer:?}");
    let answer = f.run(1, &[(partial, whole)]);
    assert!(is_open(&answer), "found {answer:?}");
}
