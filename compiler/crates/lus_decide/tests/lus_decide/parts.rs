//! Goals over parts, from core terms to an answer (`lang.md` 3.1): each goal
//! is built by hand with `lus_core::testing`, read as a problem by the
//! translation, and decided. A certificate goes through the checker of the
//! core, and a counterexample is put back into the terms the goal was
//! written with, by an evaluation that knows nothing of the problem.
//!
//! The fixture declares what `memory.lus` declares of parts: `Part`,
//! `part_sum`, `part_half`, `part_product`, `PartLessOrEqual` and `PartLess`, all with no
//! body, and `size` and `Array` for the two facts of the size of an array.
//! Every goal stands under the same six names: three parts `p`, `q` and `r`,
//! a type `T`, and two numbers `n` and `m`.

use std::collections::BTreeMap;

use lus_core::arith::translate::{Kind, Translated, translate};
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::region::Region;
use lus_core::testing::Prelude;
use lus_core::value::{Elim, Env, Head, Value};
use lus_decide::omega::{Decision, decide};
use lus_kernel::certificate::check;
use lus_term::arith::rational::Rational;
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, Lvl, Mark, TermId};
use lus_term::library::{Found, Known};
use num_bigint::BigInt;

// ---- the fixture ------------------------------------------------------------

/// How many names every goal stands under.
const DEPTH: u32 = 6;

/// The levels of the three parts.
const P: u32 = 0;
const Q: u32 = 1;
const R: u32 = 2;
/// The level of the type `T`, and of the numbers `n` and `m`.
const T: u32 = 3;
const N: u32 = 4;

/// The names decided arithmetic reads, declared as the library declares them.
struct Fixture {
    p: Prelude,
    le: GlobalId,
    lt: GlobalId,
    eq: GlobalId,
    not: GlobalId,
    part_ty: TermId,
    part_sum: GlobalId,
    part_half: GlobalId,
    part_of: GlobalId,
    part_le: GlobalId,
    part_lt: GlobalId,
    size: GlobalId,
    array: GlobalId,
}

impl Fixture {
    fn new() -> Fixture {
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;

        // NaturalLessOrEqual: function (m: Natural, n: Natural) -> Type, declared
        // with no body, since it is read by its head; NaturalLess(m, n) =
        // NaturalLessOrEqual(succ(m), n).
        let m = p.b.binder(Mark::Many, "m", nat_ty);
        let n = p.b.binder(Mark::Many, "n", nat_ty);
        let sort = p.b.sort();
        let ty = p.b.pi(&[m, n], sort);
        let le = p.b.declare("NaturalLessOrEqual", ty);
        let sort = p.b.sort();
        let ty = p.b.pi(&[m, n], sort);
        let head = p.b.global(le);
        let small = p.b.var(1);
        let small = p.successor(small);
        let big = p.b.var(0);
        let body = p.b.app(head, &[small, big]);
        let body = p.b.lam(&[m, n], body);
        let lt = p.b.define("NaturalLess", ty, body);

        // Eq = type (T: Type, left: T, right: T) { Reflexivity };
        let sort = p.b.sort();
        let ty_param = p.b.binder(Mark::Many, "T", sort);
        let first = p.b.var(0);
        let left = p.b.binder(Mark::Many, "left", first);
        let second = p.b.var(1);
        let right = p.b.binder(Mark::Many, "right", second);
        let eq_con = p.b.declare_type("Equal", &[ty_param, left, right], &[]);
        let sort = p.b.sort();
        let ty = p.b.pi(&[ty_param, left, right], sort);
        let body = p.b.type_con(eq_con);
        let eq = p.b.define("Equal", ty, body);

        // Empty = type { }; Not = function (P: Type) -> Type { .. };
        let empty_con = p.b.declare_type("Empty", &[], &[]);
        let sort = p.b.sort();
        let prop = p.b.binder(Mark::Many, "P", sort);
        let sort = p.b.sort();
        let ty = p.b.pi(&[prop], sort);
        let held = p.b.var(0);
        let proof = p.b.binder(Mark::Many, "proof", held);
        let empty = p.b.type_con(empty_con);
        let body = p.b.pi(&[proof], empty);
        let body = p.b.lam(&[prop], body);
        let not = p.b.define("Not", ty, body);

        // Part as data, with its functions and its orders declared with no
        // body: the reading takes each by its head.
        let part = p.b.parts(p.nat_ty);
        let part_ty = p.b.type_con(part);
        let one = p.b.binder(Mark::Many, "p", part_ty);
        let other = p.b.binder(Mark::Many, "q", part_ty);
        let ty = p.b.pi(&[one, other], part_ty);
        let part_sum = p.b.declare("part_sum", ty);
        let ty = p.b.pi(&[one, other], part_ty);
        let part_of = p.b.declare("part_product", ty);
        let ty = p.b.pi(&[one], part_ty);
        let part_half = p.b.declare("part_half", ty);
        let sort = p.b.sort();
        let ty = p.b.pi(&[one, other], sort);
        let part_le = p.b.declare("PartLessOrEqual", ty);
        let sort = p.b.sort();
        let ty = p.b.pi(&[one, other], sort);
        let part_lt = p.b.declare("PartLess", ty);

        // extern size: function (T: Type) -> Natural;
        // extern Array: function (T: Type, n: Natural) -> Type;
        let sort = p.b.sort();
        let measured = p.b.binder(Mark::Many, "T", sort);
        let ty = p.b.pi(&[measured], nat_ty);
        let size = p.b.declare("size", ty);
        let length = p.b.binder(Mark::Many, "n", nat_ty);
        let sort = p.b.sort();
        let ty = p.b.pi(&[measured, length], sort);
        let array = p.b.declare("Array", ty);
        // extern natural_product: function (a: Natural, b: Natural) -> Natural;
        let a = p.b.binder(Mark::Many, "a", nat_ty);
        let b = p.b.binder(Mark::Many, "b", nat_ty);
        let ty = p.b.pi(&[a, b], nat_ty);
        let product = p.b.declare("natural_product", ty);

        let builtins = p.b.signature.builtins_mut();
        builtins.set(Known::PreludeNaturalProduct, Found::Global(product));
        builtins.set(Known::PreludeNaturalLessOrEqual, Found::Global(le));
        builtins.set(Known::PreludeNaturalLess, Found::Global(lt));
        builtins.set(Known::PreludeEqual, Found::Type(eq_con));
        builtins.set(Known::PreludeNot, Found::Global(not));
        builtins.set(Known::MemoryPartSum, Found::Global(part_sum));
        builtins.set(Known::MemoryPartHalf, Found::Global(part_half));
        builtins.set(Known::MemoryPartProduct, Found::Global(part_of));
        builtins.set(Known::MemoryPartLessOrEqual, Found::Global(part_le));
        builtins.set(Known::MemoryPartLess, Found::Global(part_lt));
        builtins.set(Known::MemorySize, Found::Global(size));
        builtins.set(Known::PreludeArray, Found::Global(array));

        Fixture {
            p,
            le,
            lt,
            eq,
            not,
            part_ty,
            part_sum,
            part_half,
            part_of,
            part_le,
            part_lt,
            size,
            array,
        }
    }

    /// The name at a level, as a term under the six names.
    fn name(&mut self, level: u32) -> TermId {
        self.p.b.var(DEPTH - 1 - level)
    }

    /// A term of type `Part` as a core term.
    fn part(&mut self, part: &Part) -> TermId {
        match part {
            Part::Name(level) => self.name(*level),
            Part::Literal(numerator, denominator) => self.p.b.part(*numerator, *denominator),
            Part::Sum(left, right) => {
                let (left, right) = (self.part(left), self.part(right));
                self.p.call(self.part_sum, &[left, right])
            }
            Part::Half(inner) => {
                let inner = self.part(inner);
                self.p.call(self.part_half, &[inner])
            }
            Part::Of(outer, inner) => {
                let (outer, inner) = (self.part(outer), self.part(inner));
                self.p.call(self.part_of, &[outer, inner])
            }
        }
    }

    /// A proposition over parts as a core term.
    fn prop(&mut self, prop: &Prop) -> TermId {
        match prop {
            Prop::Le(left, right) => {
                let (left, right) = (self.part(left), self.part(right));
                self.p.call(self.part_le, &[left, right])
            }
            Prop::Lt(left, right) => {
                let (left, right) = (self.part(left), self.part(right));
                self.p.call(self.part_lt, &[left, right])
            }
            Prop::Eq(left, right) => {
                let (left, right) = (self.part(left), self.part(right));
                let ty = self.part_ty;
                self.p.call(self.eq, &[ty, left, right])
            }
            Prop::Not(inner) => {
                let inner = self.prop(inner);
                self.p.call(self.not, &[inner])
            }
        }
    }

    /// `NaturalLess(0, n)` over `Natural`.
    fn above_zero(&mut self, n: TermId) -> TermId {
        let zero = self.p.b.nat_lit(0);
        self.p.call(self.lt, &[zero, n])
    }

    /// `size(ty)`.
    fn size_of(&mut self, ty: TermId) -> TermId {
        self.p.call(self.size, &[ty])
    }

    /// `size(Array(ty, length))`.
    fn size_of_array(&mut self, ty: TermId, length: TermId) -> TermId {
        let array = self.p.call(self.array, &[ty, length]);
        self.size_of(array)
    }

    /// The context the terms are read in. The builder makes no more terms
    /// after it.
    fn take_cx<'r>(&mut self, region: &'r Region) -> (Cx<'r>, LevelGraph) {
        let levels = self.p.b.level_graph();
        (self.p.b.take_cx(region), levels)
    }
}

// ---- a goal as the test writes it ---------------------------------------------

/// A term of type `Part`.
#[derive(Clone, Debug)]
enum Part {
    /// One of the three parts in scope, by level.
    Name(u32),
    /// `numerator/denominator`.
    Literal(u64, u64),
    /// `part_sum(p, q)`.
    Sum(Box<Part>, Box<Part>),
    /// `part_half(p)`.
    Half(Box<Part>),
    /// `part_product(outer, inner)`.
    Of(Box<Part>, Box<Part>),
}

/// A proposition over parts.
#[derive(Clone, Debug)]
enum Prop {
    Le(Part, Part),
    Lt(Part, Part),
    Eq(Part, Part),
    Not(Box<Prop>),
}

fn name(level: u32) -> Part {
    Part::Name(level)
}

fn lit(numerator: u64, denominator: u64) -> Part {
    Part::Literal(numerator, denominator)
}

fn sum(left: Part, right: Part) -> Part {
    Part::Sum(Box::new(left), Box::new(right))
}

fn half(inner: Part) -> Part {
    Part::Half(Box::new(inner))
}

fn of(outer: Part, inner: Part) -> Part {
    Part::Of(Box::new(outer), Box::new(inner))
}

fn not(inner: Prop) -> Prop {
    Prop::Not(Box::new(inner))
}

/// A rational from two small numbers.
fn ratio(numerator: u64, denominator: u64) -> Rational {
    match Rational::new(BigInt::from(numerator), BigInt::from(denominator)) {
        Some(rational) => rational,
        None => panic!("{numerator}/{denominator} has a denominator of zero"),
    }
}

/// What a counterexample gives the names of a goal: a part for each of the
/// three parts it names, and one for each product of two of them, which the
/// problem holds as an unknown of its own.
#[derive(Debug, Default)]
struct Given {
    names: BTreeMap<u32, Rational>,
    products: BTreeMap<(u32, u32), Rational>,
}

impl Given {
    /// The value of a term of type `Part`. A part the problem never named
    /// alone, and a product it never met, is any part: 1.
    fn part(&self, part: &Part) -> Rational {
        match part {
            Part::Name(level) => self.names.get(level).cloned().unwrap_or_else(Rational::one),
            Part::Literal(numerator, denominator) => ratio(*numerator, *denominator),
            Part::Sum(left, right) => self.part(left).add(&self.part(right)),
            Part::Half(inner) => self.part(inner).times(&ratio(1, 2)),
            Part::Of(outer, inner) => match (&**outer, &**inner) {
                // A product of two parts is not multiplied: it is what the
                // counterexample says it is, in either order (`lang.md` 3.1).
                (Part::Name(outer), Part::Name(inner)) => self
                    .products
                    .get(&(*outer, *inner))
                    .or_else(|| self.products.get(&(*inner, *outer)))
                    .cloned()
                    .unwrap_or_else(Rational::one),
                _ => self.part(outer).times(&self.part(inner)),
            },
        }
    }

    /// Whether a proposition holds.
    fn holds(&self, prop: &Prop) -> bool {
        match prop {
            Prop::Le(left, right) => self.part(left) <= self.part(right),
            Prop::Lt(left, right) => self.part(left) < self.part(right),
            Prop::Eq(left, right) => self.part(left) == self.part(right),
            Prop::Not(inner) => !self.holds(inner),
        }
    }
}

// ---- running one goal -----------------------------------------------------------

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The value of a term under the six names.
fn value<'r>(cx: &Cx<'r>, term: TermId) -> Value<'r> {
    let region = cx.region();
    let env = (0..DEPTH).fold(Env::empty(), |env, level| {
        env.push(region, Value::var(Lvl(level)))
    });
    ok(eval(cx, &env, term))
}

/// The problem of a goal under its hypotheses.
fn read<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    goal: TermId,
    hypotheses: &[TermId],
) -> Translated<'r> {
    let goal = value(cx, goal);
    let hypotheses: Vec<(TermId, Value<'r>)> =
        hypotheses.iter().map(|ty| (*ty, value(cx, *ty))).collect();
    match ok(translate(cx, levels, Lvl(DEPTH), &goal, &hypotheses)) {
        Ok(translated) => translated,
        Err(reason) => panic!("the goal was not in the fragment: {reason:?}"),
    }
}

/// The facts the negated goal left, which the search reads first.
fn goal_facts(translated: &Translated) -> Vec<u32> {
    translated
        .facts
        .iter()
        .enumerate()
        .filter(|(_, from)| from.is_none())
        .map(|(at, _)| at as u32)
        .collect()
}

/// What deciding a goal gave.
enum Answer {
    /// A certificate, which the checker of the core took.
    Proved,
    /// A solution of the problem, one number for each unknown.
    Fails(Vec<Rational>),
}

/// Decides a problem. A certificate is checked here, and a counterexample is
/// a solution of the problem.
fn answer(translated: &Translated) -> Answer {
    let problem = &translated.problem;
    match decide(problem, &goal_facts(translated)) {
        Decision::Proved(certificate) => {
            assert_eq!(check(problem, &certificate), Ok(()), "{problem:?}");
            Answer::Proved
        }
        Decision::Counterexample(values) => {
            assert!(
                problem.holds(&values),
                "{values:?} is no solution of {problem:?}"
            );
            Answer::Fails(values)
        }
        Decision::Undecided(values) => panic!("not decided: {values:?}"),
        Decision::Fault(why) => panic!("the search failed on {problem:?}: {why}"),
    }
}

/// The level of a name, when the value is one.
fn level_of(value: &Value) -> Option<u32> {
    match value {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(level.0),
        _ => None,
    }
}

/// A counterexample as what it gives the names of the goal, read off the
/// values the unknowns stand for.
fn given(translated: &Translated, values: &[Rational]) -> Given {
    let mut given = Given::default();
    for (at, kind) in translated.kinds.iter().enumerate() {
        let (unknown, number) = (&translated.unknowns[at], values[at].clone());
        match kind {
            Kind::Part => {
                let Some(level) = level_of(unknown) else {
                    panic!("a part atom that is no name: {unknown:?}");
                };
                assert!(number.is_positive(), "the part at {level} is {number}");
                given.names.insert(level, number);
            }
            Kind::Product => {
                let Value::Rigid(Head::Global(..), spine) = unknown else {
                    panic!("a product that is no call: {unknown:?}");
                };
                let [Elim::App(args)] = spine.as_slice() else {
                    panic!("a product that is no call: {unknown:?}");
                };
                let (Some(outer), Some(inner)) = (level_of(&args[0]), level_of(&args[1])) else {
                    panic!("a product of what is no name: {unknown:?}");
                };
                assert!(number.is_positive(), "the product is {number}");
                given.products.insert((outer, inner), number);
            }
            other => panic!("a goal over parts made an unknown of kind {other:?}"),
        }
    }
    given
}

/// One goal over parts with its hypotheses, built, read and decided. `None`
/// when it is proved, and otherwise what the counterexample gives the names,
/// after it was seen to meet every hypothesis and to break the goal.
fn decided(goal: &Prop, hypotheses: &[Prop]) -> Option<Given> {
    let region = Region::new();
    let mut f = Fixture::new();
    let goal_term = f.prop(goal);
    let hypothesis_terms: Vec<TermId> = hypotheses.iter().map(|prop| f.prop(prop)).collect();
    let (mut cx, mut levels) = f.take_cx(&region);
    let translated = read(&mut cx, &mut levels, goal_term, &hypothesis_terms);
    settled(&translated, goal, hypotheses)
}

/// The answer of one problem, with its counterexample put back into the
/// terms.
fn settled(translated: &Translated, goal: &Prop, hypotheses: &[Prop]) -> Option<Given> {
    match answer(translated) {
        Answer::Proved => None,
        Answer::Fails(values) => {
            let given = given(translated, &values);
            for hypothesis in hypotheses {
                assert!(
                    given.holds(hypothesis),
                    "{given:?} does not meet {hypothesis:?}, under {hypotheses:?} for {goal:?}"
                );
            }
            assert!(
                !given.holds(goal),
                "{given:?} does not break {goal:?} under {hypotheses:?}"
            );
            Some(given)
        }
    }
}

/// The goal is proved.
fn proved(goal: Prop, hypotheses: &[Prop]) {
    if let Some(given) = decided(&goal, hypotheses) {
        panic!("expected a proof of {goal:?}, found {given:?}");
    }
}

/// The goal fails, with what the counterexample gives the names.
fn fails(goal: Prop, hypotheses: &[Prop]) -> Given {
    match decided(&goal, hypotheses) {
        Some(given) => given,
        None => panic!("expected a counterexample of {goal:?}"),
    }
}

// ---- the goals a program asks ---------------------------------------------------

#[test]
fn two_halves_are_the_whole() {
    proved(Prop::Eq(sum(half(name(P)), half(name(P))), name(P)), &[]);
    proved(Prop::Eq(sum(lit(1, 2), lit(1, 2)), lit(1, 1)), &[]);
    // One half is not.
    let given = fails(Prop::Eq(half(name(P)), name(P)), &[]);
    assert!(given.names.contains_key(&P));
}

#[test]
fn a_part_at_most_one_beside_a_sum_above_one_leaves_the_other_above_zero_and_more() {
    // `PartLessOrEqual(p, 1)` and `PartLess(1, part_sum(p, q))`: `q` is above `1 - p`,
    // so half of `p` and `q` together are above a half.
    let hypotheses = [
        Prop::Le(name(P), lit(1, 1)),
        Prop::Lt(lit(1, 1), sum(name(P), name(Q))),
    ];
    proved(
        Prop::Lt(lit(1, 2), sum(half(name(P)), name(Q))),
        &hypotheses,
    );
    proved(not(Prop::Eq(sum(name(P), name(Q)), name(P))), &hypotheses);
    // Without the bound of `p` it is not so: `p` is 2 and `q` is small.
    let given = fails(Prop::Lt(lit(1, 2), sum(half(name(P)), name(Q))), &[]);
    assert!(given.names.contains_key(&Q));
    // And `q` need not reach a half.
    fails(Prop::Le(lit(1, 2), name(Q)), &hypotheses);
}

#[test]
fn a_third_and_two_thirds_are_the_whole() {
    proved(
        Prop::Eq(sum(of(lit(1, 3), name(P)), of(name(P), lit(2, 3))), name(P)),
        &[],
    );
    proved(
        Prop::Lt(of(lit(1, 3), name(P)), of(lit(2, 3), name(P))),
        &[],
    );
    proved(Prop::Eq(of(lit(1, 3), lit(3, 4)), lit(1, 4)), &[]);
}

#[test]
fn a_half_by_a_product_is_the_half() {
    proved(Prop::Eq(of(lit(1, 2), name(P)), half(name(P))), &[]);
    proved(Prop::Eq(of(name(P), lit(1, 2)), half(name(P))), &[]);
    fails(Prop::Eq(of(lit(1, 3), name(P)), half(name(P))), &[]);
}

#[test]
fn a_product_of_two_parts_is_one_unknown_wherever_it_is_met() {
    // `PartLessOrEqual(part_product(p, q), r)` gives that half the product is below `r`:
    // the product is above zero, and it is the same unknown in both.
    let hypotheses = [Prop::Le(of(name(P), name(Q)), name(R))];
    proved(Prop::Lt(half(of(name(P), name(Q))), name(R)), &hypotheses);
    // The product the other way around is the same unknown.
    proved(Prop::Lt(half(of(name(Q), name(P))), name(R)), &hypotheses);
    // That a product of two parts at most 1 is at most each of them is true
    // of numbers and is not decided: the problem says nothing of what the
    // unknown is a product of.
    let bounded = [Prop::Le(name(P), lit(1, 1)), Prop::Le(name(Q), lit(1, 1))];
    let given = fails(Prop::Le(of(name(P), name(Q)), name(Q)), &bounded);
    assert!(given.products.contains_key(&(P, Q)));
}

#[test]
fn two_parts_that_differ_are_told_apart() {
    proved(
        not(Prop::Eq(name(P), name(Q))),
        &[Prop::Lt(name(P), name(Q))],
    );
    // A difference in scope makes an order strict.
    let hypotheses = [not(Prop::Eq(name(P), name(Q))), Prop::Le(name(P), name(Q))];
    proved(Prop::Lt(name(P), name(Q)), &hypotheses);
    // Two parts with nothing known of them may be one.
    let given = fails(not(Prop::Eq(name(P), name(Q))), &[]);
    assert_eq!(given.names.get(&P), given.names.get(&Q));
}

#[test]
fn a_goal_that_fails_gives_the_part_that_breaks_it() {
    // `PartLessOrEqual(p, 1/2)` does not give `PartLess(p, 1/2)`: `p` is a half.
    let given = fails(
        Prop::Lt(name(P), lit(1, 2)),
        &[Prop::Le(name(P), lit(1, 2))],
    );
    let p = given.names.get(&P).map(Rational::to_string);
    assert_eq!(p.as_deref(), Some("1/2"));
    // It does give `PartLessOrEqual(p, 1)`.
    proved(
        Prop::Le(name(P), lit(1, 1)),
        &[Prop::Le(name(P), lit(1, 2))],
    );
}

#[test]
fn an_order_of_two_literals_is_decided_as_it_stands() {
    proved(Prop::Le(lit(1, 2), lit(1, 1)), &[]);
    proved(Prop::Lt(lit(1, 3), lit(1, 2)), &[]);
    proved(Prop::Le(lit(2, 4), lit(1, 2)), &[]);
    proved(not(Prop::Lt(lit(1, 2), lit(1, 2))), &[]);
    let given = fails(Prop::Lt(lit(1, 2), lit(1, 2)), &[]);
    assert!(given.names.is_empty());
    fails(Prop::Le(lit(1, 1), lit(1, 2)), &[]);
}

// ---- the size of an array -------------------------------------------------------

/// A goal over `Natural` under hypotheses, each made with the fixture, decided.
/// True when it is proved.
fn sizes_proved(make: impl Fn(&mut Fixture) -> (TermId, Vec<TermId>)) -> bool {
    let region = Region::new();
    let mut f = Fixture::new();
    let (goal, hypotheses) = make(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let translated = read(&mut cx, &mut levels, goal, &hypotheses);
    matches!(answer(&translated), Answer::Proved)
}

#[test]
fn an_array_that_has_a_size_has_a_cell_and_a_cell_that_has_one() {
    let array_sized = |f: &mut Fixture| {
        let (ty, n) = (f.name(T), f.name(N));
        let size = f.size_of_array(ty, n);
        f.above_zero(size)
    };
    assert!(sizes_proved(|f| {
        let n = f.name(N);
        (f.above_zero(n), vec![array_sized(f)])
    }));
    assert!(sizes_proved(|f| {
        let ty = f.name(T);
        let size = f.size_of(ty);
        (f.above_zero(size), vec![array_sized(f)])
    }));
    // With nothing known the array may have no size.
    assert!(!sizes_proved(|f| (array_sized(f), Vec::new())));
}

#[test]
fn an_array_of_cells_that_have_a_size_has_one_when_it_has_a_cell() {
    let array_sized = |f: &mut Fixture| {
        let (ty, n) = (f.name(T), f.name(N));
        let size = f.size_of_array(ty, n);
        f.above_zero(size)
    };
    let cell_sized = |f: &mut Fixture| {
        let ty = f.name(T);
        let size = f.size_of(ty);
        f.above_zero(size)
    };
    let has_a_cell = |f: &mut Fixture| {
        let n = f.name(N);
        f.above_zero(n)
    };
    assert!(sizes_proved(|f| {
        (array_sized(f), vec![has_a_cell(f), cell_sized(f)])
    }));
    // Either one alone is not enough.
    assert!(!sizes_proved(|f| (array_sized(f), vec![has_a_cell(f)])));
    assert!(!sizes_proved(|f| (array_sized(f), vec![cell_sized(f)])));
    // A length that is a literal is a cell or more.
    assert!(sizes_proved(|f| {
        let (ty, four) = (f.name(T), f.p.b.nat_lit(4));
        let size = f.size_of_array(ty, four);
        (f.above_zero(size), vec![cell_sized(f)])
    }));
    // An array of no cell has no size, whatever its cells are.
    assert!(sizes_proved(|f| {
        let (ty, none, zero) = (f.name(T), f.p.b.nat_lit(0), f.p.b.nat_lit(0));
        let size = f.size_of_array(ty, none);
        let le = f.le;
        (f.p.call(le, &[size, zero]), vec![cell_sized(f)])
    }));
}

// ---- many small goals -------------------------------------------------------------

/// A stream of numbers from a fixed seed, so the goals below are the same on
/// every run.
struct Seed(u64);

impl Seed {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 17
    }

    /// A number from zero up to `below`, which is left out.
    fn below(&mut self, below: u64) -> u64 {
        self.next() % below
    }
}

/// A small literal, from a sixth to two.
fn a_literal(seed: &mut Seed) -> Part {
    const SMALL: [(u64, u64); 8] = [
        (1, 1),
        (1, 2),
        (1, 3),
        (2, 3),
        (1, 4),
        (3, 4),
        (1, 6),
        (2, 1),
    ];
    let (numerator, denominator) = SMALL[seed.below(SMALL.len() as u64) as usize];
    lit(numerator, denominator)
}

/// A small term of type `Part`, nested at most `depth` deep.
fn a_part(seed: &mut Seed, depth: u32) -> Part {
    let leaf = |seed: &mut Seed| match seed.below(4) {
        0 => a_literal(seed),
        _ => name(seed.below(3) as u32),
    };
    if depth == 0 {
        return leaf(seed);
    }
    match seed.below(8) {
        0 | 1 => leaf(seed),
        2 | 3 => sum(a_part(seed, depth - 1), a_part(seed, depth - 1)),
        4 => half(a_part(seed, depth - 1)),
        5 => of(a_literal(seed), a_part(seed, depth - 1)),
        6 => of(a_part(seed, depth - 1), a_literal(seed)),
        // A product of two names, which is an unknown of its own.
        _ => of(name(seed.below(3) as u32), name(seed.below(3) as u32)),
    }
}

/// A small proposition over parts.
fn a_prop(seed: &mut Seed) -> Prop {
    let (left, right) = (a_part(seed, 2), a_part(seed, 2));
    let prop = match seed.below(3) {
        0 => Prop::Le(left, right),
        1 => Prop::Lt(left, right),
        _ => Prop::Eq(left, right),
    };
    match seed.below(4) {
        0 => not(prop),
        _ => prop,
    }
}

#[test]
fn five_thousand_small_goals_over_parts_are_proved_or_broken() {
    const GOALS: usize = 5_000;
    let mut seed = Seed(0x9a27_5eed);
    let written: Vec<(Prop, Vec<Prop>)> = (0..GOALS)
        .map(|_| {
            let hypotheses = (0..seed.below(4)).map(|_| a_prop(&mut seed)).collect();
            (a_prop(&mut seed), hypotheses)
        })
        .collect();
    // Every term is made before the first is read: the builder gives its
    // context away once.
    let region = Region::new();
    let mut f = Fixture::new();
    let terms: Vec<(TermId, Vec<TermId>)> = written
        .iter()
        .map(|(goal, hypotheses)| {
            let hypotheses = hypotheses.iter().map(|prop| f.prop(prop)).collect();
            (f.prop(goal), hypotheses)
        })
        .collect();
    let (mut cx, mut levels) = f.take_cx(&region);
    let (mut proofs, mut broken) = (0usize, 0usize);
    for ((goal, hypotheses), (goal_term, hypothesis_terms)) in written.iter().zip(&terms) {
        let translated = read(&mut cx, &mut levels, *goal_term, hypothesis_terms);
        assert_eq!(translated.problem.check(), Ok(()));
        match settled(&translated, goal, hypotheses) {
            None => proofs += 1,
            Some(_) => broken += 1,
        }
    }
    // Both answers are met often: the goals are neither all true nor all
    // false.
    assert_eq!(proofs + broken, GOALS);
    assert!(proofs > GOALS / 10, "{proofs} proofs");
    assert!(broken > GOALS / 10, "{broken} counterexamples");
}
