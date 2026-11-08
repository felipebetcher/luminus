//! Goals over parts and over `size`, read by the kernel as problems of
//! decided arithmetic (`lang.md` 3.1). Each goal is built by hand as a core
//! term. The kernel reads it as a problem by its own translation, the
//! decision procedure finds a certificate, and the kernel's checker of
//! certificates runs it on the problem the kernel made.
//!
//! A certificate names unknowns and facts by number, so one found for the
//! problem the checker made of a goal refutes the problem the kernel made of
//! it only when the two number the goal alike. The last tests give both the
//! same few hundred goals, random from a fixed seed.
//!
//! The fixture declares what `memory.lus` declares of parts: `Part`,
//! `part_sum`, `part_half`, `part_product`, `PartLessOrEqual` and `PartLess`, all with no
//! body, and `size` and `Array`. Every goal stands under the same six names:
//! three parts `p`, `q` and `r`, a type `T`, and two numbers `n` and `m`.

use lus_core::arith::translate::{Translated, translate};
use lus_core::eval::{Cx, eval as core_eval};
use lus_core::level::LevelGraph;
use lus_core::region::Region;
use lus_core::testing::Prelude;
use lus_core::value::{Env as CoreEnv, Value as CoreValue};
use lus_decide::omega::{Decision, decide};
use lus_kernel::Kernel;
use lus_kernel::arith::{Checked, check_certificate, problem_of};
use lus_kernel::eval::eval;
use lus_kernel::typing::{Context, Local};
use lus_term::arith::certificate::{Certificate, EndAt, FactRef};
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::{Guarded, Problem};
use lus_term::check::{CheckInfo, Kind};
use lus_term::ids::{GlobalId, Lvl, Mark, TermId};
use lus_term::library::{Found, Known};
use lus_term::term::SortClass;
use std::collections::BTreeSet;

// ---- the fixture ------------------------------------------------------------

/// How many names every goal stands under.
const DEPTH: u32 = 6;

/// The levels of the three parts.
const P: u32 = 0;
const Q: u32 = 1;
const R: u32 = 2;
/// The level of the type `T`, and of the number `n`.
const T: u32 = 3;
const N: u32 = 4;

/// The names decided arithmetic reads, declared as the library declares them.
struct Fixture {
    p: Prelude,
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

        // NaturalLessOrEqual: function (m: Natural, n: Natural) -> proposition Type,
        // declared with no body: the reading takes it by its head, before
        // it unfolds (`lang.md` 3.1).
        // NaturalLess(m, n) = NaturalLessOrEqual(succ(m), n).
        let m = p.b.binder(Mark::Many, "m", nat_ty);
        let n = p.b.binder(Mark::Many, "n", nat_ty);
        let sort = p.b.sort_of(SortClass::Prop);
        let ty = p.b.pi(&[m, n], sort);
        let le = p.b.declare("NaturalLessOrEqual", ty);
        let sort = p.b.sort_of(SortClass::Prop);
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
        let head = p.b.type_con(eq_con);
        let args = [p.b.var(2), p.b.var(1), p.b.var(0)];
        let body = p.b.app(head, &args);
        let body = p.b.lam(&[ty_param, left, right], body);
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
        let part = p.b.parts(nat_ty);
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

        let builtins = p.b.signature.builtins_mut();
        builtins.set(Known::PreludeNaturalLessOrEqual, Found::Global(le));
        builtins.set(Known::PreludeNaturalLess, Found::Global(lt));
        builtins.set(Known::PreludeEqual, Found::Type(eq_con));
        builtins.set(Known::PreludeEmpty, Found::Type(empty_con));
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

    /// The terms as both checkers read them. The builder makes no more
    /// terms after it.
    fn done(mut self, region: &Region) -> Terms<'_> {
        let scope = [
            self.part_ty,
            self.part_ty,
            self.part_ty,
            self.p.b.sort(),
            self.p.nat_ty,
            self.p.nat_ty,
        ];
        let levels = self.p.b.level_graph();
        let cx = self.p.b.take_cx(region);
        let count = cx.signature().global_count() as usize;
        let mut info = CheckInfo {
            erased: vec![Kind::Runs; count],
            may_not_end: vec![false; count],
            ..CheckInfo::default()
        };
        // `natural_sum` gives a `Natural`, of class `ghost`, and is erased (`lang.md` 1.2).
        if let Some(entry) = info.erased.get_mut(self.p.add.index() as usize) {
            *entry = Kind::Erased;
        }
        Terms {
            cx,
            levels,
            info,
            scope,
        }
    }
}

/// The terms of a fixture, with what each checker reads them in.
struct Terms<'r> {
    cx: Cx<'r>,
    levels: LevelGraph,
    info: CheckInfo,
    /// The types of the six names, each closed.
    scope: [TermId; DEPTH as usize],
}

impl<'r> Terms<'r> {
    /// The problem the kernel makes of a goal under its hypotheses.
    fn kernel_reads(&self, goal: TermId, hypotheses: &[TermId]) -> Problem {
        let mut kernel = Kernel::new(self.cx.store(), self.cx.signature(), &self.info);
        let mut cx = Context::new();
        for ty in self.scope {
            let ty = eval(&mut kernel, cx.env(), ty).unwrap_or_else(|no| panic!("{no:?}"));
            cx = cx.push(Local {
                ty,
                definition: None,
            });
        }
        let goal = eval(&mut kernel, cx.env(), goal).unwrap_or_else(|no| panic!("{no:?}"));
        let hypotheses: Vec<_> = hypotheses
            .iter()
            .map(|ty| eval(&mut kernel, cx.env(), *ty).unwrap_or_else(|no| panic!("{no:?}")))
            .collect();
        match problem_of(&mut kernel, &cx, &goal, &hypotheses) {
            Ok(Some(problem)) => problem,
            Ok(None) => panic!("the kernel does not read the goal as arithmetic"),
            Err(refusal) => panic!("the kernel refuses the goal: {refusal:?}"),
        }
    }

    /// The problem the checker makes of the same goal.
    fn checker_reads(&mut self, goal: TermId, hypotheses: &[TermId]) -> Translated<'r> {
        let region = self.cx.region();
        let env = (0..DEPTH).fold(CoreEnv::empty(), |env, level| {
            env.push(region, CoreValue::var(Lvl(level)))
        });
        let value = |cx: &Cx<'r>, term: TermId| {
            core_eval(cx, &env, term).unwrap_or_else(|error| panic!("{error}"))
        };
        let goal = value(&self.cx, goal);
        let hypotheses: Vec<(TermId, CoreValue<'r>)> = hypotheses
            .iter()
            .map(|ty| (*ty, value(&self.cx, *ty)))
            .collect();
        let read = translate(
            &mut self.cx,
            &mut self.levels,
            Lvl(DEPTH),
            &goal,
            &hypotheses,
        );
        match read {
            Ok(Ok(translated)) => translated,
            Ok(Err(reason)) => panic!("the goal was not in the fragment: {reason:?}"),
            Err(error) => panic!("{error}"),
        }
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

// ---- a certificate against the problem the kernel made --------------------------

/// The certificate the procedure finds for a problem that has no solution.
fn found(problem: &Problem) -> Certificate {
    match decide(problem, &[]) {
        Decision::Proved(certificate) => certificate,
        Decision::Counterexample(values) => panic!("{problem:?} is solved by {values:?}"),
        Decision::Fault(why) => panic!("the procedure failed on {problem:?}: {why}"),
    }
}

/// The certificate with its first end moved: to the fact after the one it
/// names, of the same kind, or to the difference after the one it names.
fn tampered(certificate: &Certificate) -> Certificate {
    let next = |fact: &FactRef| match fact {
        FactRef::Problem(number) => FactRef::Problem(number + 1),
        FactRef::NonNegative(unknown) => FactRef::NonNegative(Unknown(unknown.0 + 1)),
        FactRef::Derived(number) => FactRef::Derived(number + 1),
    };
    match certificate {
        Certificate::Add { parts, then } => Certificate::Add {
            parts: parts.clone(),
            then: Box::new(tampered(then)),
        },
        Certificate::Divide { fact, by, then } => Certificate::Divide {
            fact: *fact,
            by: by.clone(),
            then: Box::new(tampered(then)),
        },
        Certificate::Split {
            term,
            at,
            low,
            high,
        } => Certificate::Split {
            term: term.clone(),
            at: at.clone(),
            low: Box::new(tampered(low)),
            high: high.clone(),
        },
        Certificate::AddRational { parts, then } => Certificate::AddRational {
            parts: parts.clone(),
            then: Box::new(tampered(then)),
        },
        Certificate::SplitRational {
            term,
            at,
            low,
            high,
        } => Certificate::SplitRational {
            term: term.clone(),
            at: at.clone(),
            low: Box::new(tampered(low)),
            high: high.clone(),
        },
        Certificate::Use {
            guarded,
            guard,
            then,
        } => Certificate::Use {
            guarded: *guarded,
            guard: *guard,
            then: Box::new(tampered(then)),
        },
        Certificate::End(EndAt::Negative(fact)) => Certificate::End(EndAt::Negative(next(fact))),
        Certificate::End(EndAt::NotPositive(fact)) => {
            Certificate::End(EndAt::NotPositive(next(fact)))
        }
        Certificate::End(EndAt::Differ { differ, up, down }) => Certificate::End(EndAt::Differ {
            differ: differ + 1,
            up: *up,
            down: *down,
        }),
    }
}

/// The kernel reads the goal, the procedure refutes the problem it made, and
/// the kernel takes the certificate and refuses the tampered one. Gives the
/// problem back.
fn proved(terms: &Terms, goal: TermId, hypotheses: &[TermId]) -> Problem {
    let problem = terms.kernel_reads(goal, hypotheses);
    let certificate = found(&problem);
    assert_eq!(
        check_certificate(&problem, &certificate),
        Checked::Refuted,
        "{problem:?}\n{certificate:?}"
    );
    let wrong = tampered(&certificate);
    assert_eq!(
        check_certificate(&problem, &wrong),
        Checked::Wrong,
        "{problem:?}\n{wrong:?}"
    );
    problem
}

/// The same, of one goal over parts written as a `Prop`.
fn proved_of(goal: &Prop, hypotheses: &[Prop]) -> Problem {
    let mut f = Fixture::new();
    let goal = f.prop(goal);
    let hypotheses: Vec<TermId> = hypotheses.iter().map(|prop| f.prop(prop)).collect();
    let region = Region::new();
    proved(&f.done(&region), goal, &hypotheses)
}

fn linear(constant: i64, terms: &[(u32, i64)]) -> Linear {
    Linear {
        constant: BigInt::from(constant),
        terms: terms
            .iter()
            .map(|&(unknown, coefficient)| (Unknown(unknown), BigInt::from(coefficient)))
            .collect(),
    }
}

// ---- goals over parts -------------------------------------------------------------

#[test]
fn two_halves_are_the_whole() {
    // Eq(part_sum(part_half(p), part_half(p)), p): the difference is zero,
    // and the negated goal says it is not.
    let goal = Prop::Eq(sum(half(name(P)), half(name(P))), name(P));
    let problem = proved_of(&goal, &[]);
    assert_eq!(
        problem,
        Problem {
            unknowns: 1,
            rational: BTreeSet::from([Unknown(0)]),
            facts: vec![linear(0, &[(0, 1)])],
            strict: BTreeSet::from([0]),
            differ: vec![linear(0, &[])],
            guarded: Vec::new(),
        }
    );
}

#[test]
fn a_third_and_two_thirds_are_the_whole() {
    let third = of(lit(1, 3), name(P));
    let two_thirds = of(name(P), lit(2, 3));
    proved_of(&Prop::Eq(sum(third, two_thirds), name(P)), &[]);
}

#[test]
fn a_fact_over_parts_is_stated_in_whole_numbers() {
    // PartLessOrEqual(p, 1/2) is `1 - 2p >= 0`, and the negation of
    // PartLess(part_half(p), q) is `p - 2q >= 0`: each is multiplied by the
    // least common multiple of its denominators and by nothing else.
    let known = Prop::Le(name(P), lit(1, 2));
    let goal = Prop::Lt(half(name(P)), name(Q));
    let mut f = Fixture::new();
    let (goal, known) = (f.prop(&goal), f.prop(&known));
    let region = Region::new();
    let problem = f.done(&region).kernel_reads(goal, &[known]);
    assert_eq!(
        problem.facts,
        vec![
            linear(1, &[(0, -2)]),
            linear(0, &[(0, 1), (1, -2)]),
            linear(0, &[(0, 1)]),
            linear(0, &[(1, 1)]),
        ]
    );
    assert_eq!(problem.strict, BTreeSet::from([2, 3]));
}

#[test]
fn a_part_at_most_a_half_is_at_most_the_whole() {
    let known = Prop::Le(name(P), lit(1, 2));
    proved_of(&Prop::Le(name(P), lit(1, 1)), &[known]);
}

#[test]
fn a_sum_above_the_whole_with_a_part_within_it_leaves_the_other_above_zero() {
    // PartLess(1, part_sum(p, q)) and PartLessOrEqual(p, 1): `q` is above zero, so `p`
    // is below the sum. The fact `q > 0` is one of the problem, with a
    // number.
    let above = Prop::Lt(lit(1, 1), sum(name(P), name(Q)));
    let within = Prop::Le(name(P), lit(1, 1));
    let goal = Prop::Lt(name(P), sum(name(P), name(Q)));
    let problem = proved_of(&goal, &[above, within]);
    assert_eq!(problem.facts.len(), 5);
    assert_eq!(problem.strict, BTreeSet::from([0, 3, 4]));
}

#[test]
fn a_product_met_twice_is_one_unknown() {
    // part_product(p, q) is one unknown, above zero, and `p` and `q` are not
    // read: the half of the product is below the product.
    let product = || of(name(P), name(Q));
    let goal = Prop::Lt(half(product()), product());
    let problem = proved_of(&goal, &[]);
    assert_eq!(problem.unknowns, 1);
    assert_eq!(problem.rational, BTreeSet::from([Unknown(0)]));
}

#[test]
fn a_product_says_nothing_of_what_it_is_a_product_of() {
    // PartLessOrEqual(part_product(p, q), p) does not hold of an unknown.
    let goal = Prop::Le(of(name(P), name(Q)), name(P));
    let mut f = Fixture::new();
    let goal = f.prop(&goal);
    let region = Region::new();
    let problem = f.done(&region).kernel_reads(goal, &[]);
    assert_eq!(problem.unknowns, 2);
    assert!(matches!(decide(&problem, &[]), Decision::Counterexample(_)));
}

#[test]
fn a_product_with_a_literal_on_one_side_is_a_multiple() {
    // part_product(1/2, p) and part_product(p, 1/2) are both the half of `p`.
    let goal = Prop::Eq(of(lit(1, 2), name(P)), of(name(P), lit(1, 2)));
    let problem = proved_of(&goal, &[]);
    assert_eq!(problem.unknowns, 1);
    let both = Prop::Eq(of(lit(1, 2), lit(1, 2)), lit(1, 4));
    assert_eq!(proved_of(&both, &[]).unknowns, 0);
}

#[test]
fn two_parts_in_a_strict_order_are_not_equal() {
    let known = Prop::Lt(name(P), name(Q));
    let goal = not(Prop::Eq(name(P), name(Q)));
    let problem = proved_of(&goal, &[known]);
    // The negation of `Not(Equal(p, q))` is `Equal(p, q)`: two facts, not strict.
    assert_eq!(problem.differ, Vec::new());
    assert_eq!(problem.strict, BTreeSet::from([0, 3, 4]));
}

#[test]
fn two_parts_that_differ_and_are_ordered_are_in_a_strict_order() {
    // Not(Eq(p, q)) is the difference `p - q`, over parts as over `Natural`.
    let differ = not(Prop::Eq(name(P), name(Q)));
    let ordered = Prop::Le(name(P), name(Q));
    let goal = Prop::Lt(name(P), name(Q));
    let problem = proved_of(&goal, &[differ, ordered]);
    assert_eq!(problem.differ, vec![linear(0, &[(0, 1), (1, -1)])]);
}

#[test]
fn a_goal_over_parts_that_does_not_hold_has_no_certificate() {
    let mut f = Fixture::new();
    let goal = f.prop(&Prop::Le(name(P), name(Q)));
    let region = Region::new();
    let problem = f.done(&region).kernel_reads(goal, &[]);
    assert!(matches!(decide(&problem, &[]), Decision::Counterexample(_)));
}

// ---- the size of an array -----------------------------------------------------------

/// `size(Array(T, n))`, `n` and `size(T)` under the six names, with the
/// fixture that made them.
fn array() -> (Fixture, TermId, TermId, TermId) {
    let mut f = Fixture::new();
    let (ty, length) = (f.name(T), f.name(N));
    let whole = f.size_of_array(ty, length);
    let cell = f.size_of(ty);
    (f, whole, length, cell)
}

#[test]
fn the_size_of_an_array_has_its_two_guarded_facts() {
    // With `e` the unknown of `size(T)`, `n` the length and `s` the size of
    // the array, numbered in that order: `s - 1 >= 0` gives `n - 1 >= 0` and
    // `e - 1 >= 0`, and `n - 1 >= 0` gives `s - e >= 0`.
    let (mut f, whole, length, _) = array();
    let known = f.above_zero(whole);
    let goal = f.above_zero(length);
    let region = Region::new();
    let problem = f.done(&region).kernel_reads(goal, &[known]);
    assert_eq!(problem.unknowns, 3);
    assert_eq!(problem.rational, BTreeSet::new());
    assert_eq!(
        problem.guarded,
        vec![
            Guarded {
                guard: linear(-1, &[(2, 1)]),
                then: vec![linear(-1, &[(1, 1)]), linear(-1, &[(0, 1)])],
            },
            Guarded {
                guard: linear(-1, &[(1, 1)]),
                then: vec![linear(0, &[(0, -1), (2, 1)])],
            },
        ]
    );
}

#[test]
fn an_array_with_a_size_has_a_length_above_zero() {
    let (mut f, whole, length, _) = array();
    let known = f.above_zero(whole);
    let goal = f.above_zero(length);
    let region = Region::new();
    proved(&f.done(&region), goal, &[known]);
}

#[test]
fn an_array_with_a_size_has_cells_with_a_size() {
    let (mut f, whole, _, cell) = array();
    let known = f.above_zero(whole);
    let goal = f.above_zero(cell);
    let region = Region::new();
    proved(&f.done(&region), goal, &[known]);
}

#[test]
fn an_array_of_cells_with_a_size_and_a_length_above_zero_has_a_size() {
    let (mut f, whole, length, cell) = array();
    let known = [f.above_zero(length), f.above_zero(cell)];
    let goal = f.above_zero(whole);
    let region = Region::new();
    proved(&f.done(&region), goal, &known);
}

#[test]
fn an_array_of_no_cell_has_no_size_known() {
    let (mut f, whole, _, cell) = array();
    let known = f.above_zero(cell);
    let goal = f.above_zero(whole);
    let region = Region::new();
    let problem = f.done(&region).kernel_reads(goal, &[known]);
    assert!(matches!(decide(&problem, &[]), Decision::Counterexample(_)));
}

#[test]
fn the_size_of_one_array_met_twice_is_one_unknown_with_its_facts_once() {
    let (mut f, whole, _, _) = array();
    let (ty, length) = (f.name(T), f.name(N));
    let again = f.size_of_array(ty, length);
    let known = f.above_zero(whole);
    let goal = f.above_zero(again);
    let region = Region::new();
    let problem = proved(&f.done(&region), goal, &[known]);
    assert_eq!(problem.unknowns, 3);
    assert_eq!(problem.guarded.len(), 2);
}

#[test]
fn the_two_translations_make_the_same_problem_of_the_size_of_an_array() {
    let (mut f, whole, length, cell) = array();
    let (ty, other) = (f.name(T), f.name(N + 1));
    // An array of arrays: the size of the inner one is read first.
    let inner = f.p.call(f.array, &[ty, other]);
    let nested = f.size_of_array(inner, length);
    let facts = [
        f.above_zero(whole),
        f.above_zero(length),
        f.above_zero(cell),
        f.above_zero(nested),
    ];
    let region = Region::new();
    let mut terms = f.done(&region);
    for goal in facts {
        for known in facts {
            let translated = terms.checker_reads(goal, &[known]);
            let problem = terms.kernel_reads(goal, &[known]);
            assert_eq!(problem, translated.problem);
        }
    }
}

// ---- the two translations on the same goals ----------------------------------------

/// A generator of numbers that is the same on every run: xorshift, 64 bits.
struct Numbers(u64);

impl Numbers {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// A number below `bound`.
    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

/// A term of type `Part` of at most that depth: a name or a literal at the
/// leaves, and a sum, a half or a product above them.
fn any_part(numbers: &mut Numbers, depth: u32) -> Part {
    let leaf = depth == 0 || numbers.below(3) == 0;
    if leaf {
        return match numbers.below(5) {
            0 => lit(1 + numbers.below(3), 1 + numbers.below(4)),
            1 | 2 => name(P),
            3 => name(Q),
            _ => name(R),
        };
    }
    match numbers.below(4) {
        0 => sum(any_part(numbers, depth - 1), any_part(numbers, depth - 1)),
        1 => half(any_part(numbers, depth - 1)),
        _ => of(any_part(numbers, depth - 1), any_part(numbers, depth - 1)),
    }
}

/// A proposition over parts, a `Not` once in four times.
fn any_prop(numbers: &mut Numbers) -> Prop {
    let (left, right) = (any_part(numbers, 2), any_part(numbers, 2));
    let prop = match numbers.below(3) {
        0 => Prop::Le(left, right),
        1 => Prop::Lt(left, right),
        _ => Prop::Eq(left, right),
    };
    if numbers.below(4) == 0 {
        not(prop)
    } else {
        prop
    }
}

/// How many goals the two translations are given.
const GOALS: usize = 2_000;

/// How many of them at least have to be proved.
const CERTIFICATES: usize = 300;

/// The facts the negated goal left, which the search reads first.
fn goal_facts(translated: &Translated) -> Vec<u32> {
    translated
        .facts
        .iter()
        .enumerate()
        .filter(|(_, from)| from.is_none())
        .map(|(at, _)| u32::try_from(at).unwrap_or(u32::MAX))
        .collect()
}

/// A goal with its hypotheses, as the test writes them and as core terms.
struct Goal {
    goal: Prop,
    hypotheses: Vec<Prop>,
    goal_term: TermId,
    hypothesis_terms: Vec<TermId>,
}

/// The random goals, each with up to three hypotheses, built in one
/// fixture.
fn goals(region: &Region) -> (Terms<'_>, Vec<Goal>) {
    let mut numbers = Numbers(0x2545_F491_4F6C_DD1D);
    let mut f = Fixture::new();
    let mut goals = Vec::with_capacity(GOALS);
    for _ in 0..GOALS {
        let goal = any_prop(&mut numbers);
        let hypotheses: Vec<Prop> = (0..numbers.below(4))
            .map(|_| any_prop(&mut numbers))
            .collect();
        let goal_term = f.prop(&goal);
        let hypothesis_terms = hypotheses.iter().map(|prop| f.prop(prop)).collect();
        goals.push(Goal {
            goal,
            hypotheses,
            goal_term,
            hypothesis_terms,
        });
    }
    (f.done(region), goals)
}

#[test]
fn every_certificate_found_for_the_checkers_problem_refutes_the_kernels_problem() {
    let region = Region::new();
    let (mut terms, goals) = goals(&region);
    let mut proved = 0usize;
    let mut solved = 0usize;
    for Goal {
        goal,
        hypotheses,
        goal_term,
        hypothesis_terms,
    } in &goals
    {
        let translated = terms.checker_reads(*goal_term, hypothesis_terms);
        match decide(&translated.problem, &goal_facts(&translated)) {
            Decision::Proved(certificate) => {
                let problem = terms.kernel_reads(*goal_term, hypothesis_terms);
                assert_eq!(
                    check_certificate(&problem, &certificate),
                    Checked::Refuted,
                    "the two number a goal differently.\n\
                     the goal: {goal:?}\nunder: {hypotheses:?}\n\
                     the checker's problem: {:?}\nthe kernel's problem: {problem:?}\n\
                     the certificate: {certificate:?}",
                    translated.problem
                );
                proved += 1;
            }
            Decision::Counterexample(_) => solved += 1,
            Decision::Fault(why) => panic!("the procedure failed on {goal:?}: {why}"),
        }
    }
    println!("{proved} certificates accepted, {solved} goals with a counterexample");
    assert!(proved >= CERTIFICATES, "only {proved} goals were proved");
    assert!(solved > 0);
}

#[test]
fn the_two_translations_make_the_same_problem_of_a_goal_over_parts() {
    let region = Region::new();
    let (mut terms, goals) = goals(&region);
    for Goal {
        goal,
        hypotheses,
        goal_term,
        hypothesis_terms,
    } in &goals
    {
        let translated = terms.checker_reads(*goal_term, hypothesis_terms);
        let problem = terms.kernel_reads(*goal_term, hypothesis_terms);
        assert_eq!(
            problem, translated.problem,
            "the two number a goal differently.\nthe goal: {goal:?}\nunder: {hypotheses:?}"
        );
    }
}
