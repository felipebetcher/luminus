//! The translation of a goal and its hypotheses into a problem of linear
//! arithmetic (`lang.md` 3.1), on values built by hand with
//! `lus_core::testing`.
//!
//! The fixture declares the pieces of `prelude.lus` and `fixed_integers.lus` that
//! the reading is about, with the bodies the library really writes, so that a
//! test sees what the checker sees: `NaturalLess` and `Not` are definitions, `NaturalLessOrEqual`,
//! `truncated_difference` and `half` are recursive functions, and `natural` is an axiom.
//!
//! Every test checks the problem term by term. The translation is trusted, so
//! a fact that is one too many or one the wrong way round is the whole
//! failure mode.

use lus_core::arith::translate::{Kind, NotInFragment, Translated, translate, translate_terms};
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::nat::BigUint;
use lus_core::region::Region;
use lus_core::testing::Prelude;
use lus_core::value::{Elim, Env, Head, Spine, Value};
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::Guarded;
use lus_term::arith::rational::Rational;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, Lvl, Mark, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::term::Unfold;

// ---- the fixture ------------------------------------------------------------

/// The names of `prelude.lus` and `fixed_integers.lus` that decided arithmetic reads,
/// declared the way those files declare them.
struct Fixture {
    /// What made them. A test writes its terms with it.
    p: Prelude,
    /// `truncated_difference` of the prelude, which truncates at zero.
    sub: GlobalId,
    /// `half` of the prelude.
    half: GlobalId,
    /// `natural` of `fixed_integers.lus`, an axiom from an unsigned integer to `Natural`.
    nat_of: GlobalId,
    /// `pow2_64`, a definition whose body is the literal `2^64`.
    pow2_64: GlobalId,
    /// An alias of `natural` that only unfolding sees through.
    alias: GlobalId,
    /// `NaturalLessOrEqual`, the function by recursion on both numbers.
    le: GlobalId,
    /// `NaturalLess`, the definition whose body is `NaturalLessOrEqual(successor(m), n)`.
    lt: GlobalId,
    /// `Equal`, the definition whose body is the type former.
    eq: GlobalId,
    /// `Not`, the definition whose body is a function type.
    not: GlobalId,
    /// `size`, an axiom whose one argument is a type.
    size: GlobalId,
    /// `List`, to write an `Equal` at a type that is not `Natural`.
    list: TypeConId,
    /// The term `Natural`.
    nat_ty: TermId,
    /// The term `Part`, the declared type of `memory.lus`.
    part_ty: TermId,
    /// `part_sum`, `part_half` and `part_product`, declared with no body.
    part_sum: GlobalId,
    part_half: GlobalId,
    part_of: GlobalId,
    /// `PartLessOrEqual` and `PartLess`, declared type formers.
    part_le: GlobalId,
    part_lt: GlobalId,
    /// `Array`, the declared former of the type of `n` values of a `T`.
    array: GlobalId,
}

impl Fixture {
    /// The prelude and the machine as the checker knows them.
    fn new() -> Fixture {
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;

        // The integers of `fixed_integers.lus`.
        let u64_global = p.b.integers();
        let u64_ty = p.b.global(u64_global);

        let sub = define_sub(&mut p);
        let half = define_half(&mut p);

        // extern nat: function (width: Width, x: FixedInteger(.Unsigned, width)) -> Natural;
        let nat_of = p.b.nat_of_integers(nat_ty);

        // pow2_64: Natural = 18446744073709551616;
        let literal = p.b.big_nat_lit(BigUint::from(1u128 << 64));
        let pow2_64 = p.b.define("pow2_64", nat_ty, literal);

        // An alias: a name that is `natural(x)` only once it is unfolded.
        let x = p.b.binder(Mark::Many, "x", u64_ty);
        let ty = p.b.pi(&[x], nat_ty);
        let x = p.b.binder(Mark::Many, "x", u64_ty);
        let inner = p.b.var(0);
        let body = p.b.nat_of(nat_of, inner);
        let body = p.b.lam(&[x], body);
        let alias = p.b.define("as_nat", ty, body);

        // Unit = type { Unit }; Empty = type { };
        let unit_con = p.b.declare_type("Unit", &[], &[]);
        p.b.declare_ctor(unit_con, "Unit", &[], &[]);
        let empty_con = p.b.declare_type("Empty", &[], &[]);

        let le = define_le(&mut p, unit_con, empty_con);
        let m = p.b.binder(Mark::Many, "m", nat_ty);
        let n = p.b.binder(Mark::Many, "n", nat_ty);

        // NaturalLess = function (m: Natural, n: Natural) -> Type { NaturalLessOrEqual(succ(m), n); };
        let sort = p.b.sort();
        let ty = p.b.pi(&[m, n], sort);
        let head = p.b.global(le);
        let small = p.b.var(1);
        let small = p.successor(small);
        let big = p.b.var(0);
        let body = p.b.app(head, &[small, big]);
        let body = p.b.lam(&[m, n], body);
        let lt = p.b.define("NaturalLess", ty, body);

        // Eq = type Eq(T: Type, left: T, right: T) { refl; };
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

        // Not = function (P: Type) -> Type { .. };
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

        // axiom size: function (T: Type) -> Natural; an atom that holds a `Sort`.
        let sort = p.b.sort();
        let measured = p.b.binder(Mark::Many, "T", sort);
        let ty = p.b.pi(&[measured], nat_ty);
        let size = p.b.declare("size", ty);

        // List(T), for an `Equal` at a type that is not `Natural`.
        let sort = p.b.sort();
        let item = p.b.binder(Mark::Many, "T", sort);
        let list = p.b.declare_type("List", &[item], &[]);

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

        // extern natural_product: function (a: Natural, b: Natural) -> Natural;
        let a = p.b.binder(Mark::Many, "a", nat_ty);
        let b = p.b.binder(Mark::Many, "b", nat_ty);
        let ty = p.b.pi(&[a, b], nat_ty);
        let product = p.b.declare("natural_product", ty);

        // extern Array: function (T: Type, n: Natural) -> Type;
        let sort = p.b.sort();
        let item = p.b.binder(Mark::Many, "T", sort);
        let length = p.b.binder(Mark::Many, "n", nat_ty);
        let sort = p.b.sort();
        let ty = p.b.pi(&[item, length], sort);
        let array = p.b.declare("Array", ty);

        let builtins = p.b.signature.builtins_mut();
        builtins.set(Known::MemoryPartSum, Found::Global(part_sum));
        builtins.set(Known::MemoryPartHalf, Found::Global(part_half));
        builtins.set(Known::MemoryPartProduct, Found::Global(part_of));
        builtins.set(Known::MemoryPartLessOrEqual, Found::Global(part_le));
        builtins.set(Known::MemoryPartLess, Found::Global(part_lt));
        builtins.set(Known::PreludeArray, Found::Global(array));
        builtins.set(Known::MemorySize, Found::Global(size));
        builtins.set(Known::PreludeNaturalProduct, Found::Global(product));
        builtins.set(Known::PreludeTruncatedDifference, Found::Global(sub));
        builtins.set(Known::PreludeHalf, Found::Global(half));
        builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
        builtins.set(Known::PreludeNaturalLessOrEqual, Found::Global(le));
        let bound_of = p.b.unsigned_bound_of_integers(nat_of, le);
        let builtins = p.b.signature.builtins_mut();
        builtins.set(
            Known::FixedIntegersUnsignedValueIsBelowPowerOfTwo,
            Found::Global(bound_of),
        );
        builtins.set(Known::PreludeNaturalLess, Found::Global(lt));
        builtins.set(Known::PreludeEqual, Found::Type(eq_con));
        builtins.set(Known::PreludeNot, Found::Global(not));

        Fixture {
            p,
            sub,
            half,
            nat_of,
            pow2_64,
            alias,
            le,
            lt,
            eq,
            not,
            size,
            list,
            nat_ty,
            part_ty,
            part_sum,
            part_half,
            part_of,
            part_le,
            part_lt,
            array,
        }
    }

    // ---- terms -------------------------------------------------------------

    /// A local variable, by de Bruijn index.
    fn var(&mut self, ix: u32) -> TermId {
        self.p.b.var(ix)
    }

    /// `natural(x)`.
    fn nat_of(&mut self, x: TermId) -> TermId {
        self.p.b.nat_of(self.nat_of, x)
    }

    /// `as_nat(x)`, which unfolds to `natural(x)`.
    fn alias_of(&mut self, x: TermId) -> TermId {
        self.p.call(self.alias, &[x])
    }

    /// `natural_sum(a, b)`.
    fn add_of(&mut self, a: TermId, b: TermId) -> TermId {
        self.p.call(self.p.add, &[a, b])
    }

    /// `truncated_difference(a, b)`.
    fn sub_of(&mut self, a: TermId, b: TermId) -> TermId {
        self.p.call(self.sub, &[a, b])
    }

    /// `half(t)`.
    fn half_of(&mut self, t: TermId) -> TermId {
        self.p.call(self.half, &[t])
    }

    /// `NaturalLessOrEqual(a, b)`.
    fn le(&mut self, a: TermId, b: TermId) -> TermId {
        self.p.call(self.le, &[a, b])
    }

    /// `NaturalLess(a, b)`.
    fn lt(&mut self, a: TermId, b: TermId) -> TermId {
        self.p.call(self.lt, &[a, b])
    }

    /// `Equal(Natural, a, b)`.
    fn eq_nat(&mut self, a: TermId, b: TermId) -> TermId {
        let ty = self.nat_ty;
        self.p.call(self.eq, &[ty, a, b])
    }

    /// `Equal(T, a, b)` at any type.
    fn eq_at(&mut self, ty: TermId, a: TermId, b: TermId) -> TermId {
        self.p.call(self.eq, &[ty, a, b])
    }

    /// `Not(P)`.
    fn not(&mut self, prop: TermId) -> TermId {
        self.p.call(self.not, &[prop])
    }

    /// `size(Type)`, with a universe level of its own each time.
    fn size_of_a_type(&mut self) -> TermId {
        let sort = self.p.b.sort();
        self.p.call(self.size, &[sort])
    }

    /// `size(ty)`.
    fn size_of(&mut self, ty: TermId) -> TermId {
        self.p.call(self.size, &[ty])
    }

    /// `Array(ty, length)`.
    fn array_of(&mut self, ty: TermId, length: TermId) -> TermId {
        self.p.call(self.array, &[ty, length])
    }

    /// The part `numerator/denominator`.
    fn part(&mut self, numerator: u64, denominator: u64) -> TermId {
        self.p.b.part(numerator, denominator)
    }

    /// `part_sum(p, q)`.
    fn part_sum(&mut self, p: TermId, q: TermId) -> TermId {
        self.p.call(self.part_sum, &[p, q])
    }

    /// `part_half(p)`.
    fn part_half(&mut self, p: TermId) -> TermId {
        self.p.call(self.part_half, &[p])
    }

    /// `part_product(outer, inner)`.
    fn part_of(&mut self, outer: TermId, inner: TermId) -> TermId {
        self.p.call(self.part_of, &[outer, inner])
    }

    /// `PartLessOrEqual(p, q)`.
    fn part_le(&mut self, p: TermId, q: TermId) -> TermId {
        self.p.call(self.part_le, &[p, q])
    }

    /// `PartLess(p, q)`.
    fn part_lt(&mut self, p: TermId, q: TermId) -> TermId {
        self.p.call(self.part_lt, &[p, q])
    }

    /// `Equal(Part, p, q)`.
    fn eq_part(&mut self, p: TermId, q: TermId) -> TermId {
        let ty = self.part_ty;
        self.p.call(self.eq, &[ty, p, q])
    }

    /// `List(Natural)`.
    fn list_of_nat(&mut self) -> TermId {
        let head = self.p.b.type_con(self.list);
        let item = self.nat_ty;
        self.p.b.app(head, &[item])
    }

    /// The context the terms are read in, with the levels of every `Sort` it
    /// made. The builder makes no more terms after it.
    fn take_cx<'r>(&mut self, region: &'r Region) -> (Cx<'r>, LevelGraph) {
        let levels = self.p.b.level_graph();
        (self.p.b.take_cx(region), levels)
    }
}

/// `truncated_difference` as `prelude.lus` writes it: the recursion is on the second argument.
fn define_sub(p: &mut Prelude) -> GlobalId {
    let nat_ty = p.nat_ty;
    let first = p.b.binder(Mark::Many, "a", nat_ty);
    let second = p.b.binder(Mark::Many, "b", nat_ty);
    let ty = p.b.pi(&[first, second], nat_ty);
    // Inside the body the scope is [a, b, sub]: the function is index 0.
    let scrutinee = p.b.var(1);
    let zero_body = p.b.var(2);
    // succ(b1) => match a { .. }; the scope is [a, b, sub, b1].
    let inner_scrutinee = p.b.var(3);
    let inner_zero = p.b.ctor(p.zero);
    // succ(a1) => sub(a1, b1); the scope is [a, b, sub, b1, a1].
    let itself = p.b.var(2);
    let a1 = p.b.var(0);
    let b1 = p.b.var(1);
    let inner_succ = p.b.app(itself, &[a1, b1]);
    let inner = p.b.match_on(
        inner_scrutinee,
        p.nat,
        nat_ty,
        &[(p.zero, inner_zero), (p.succ, inner_succ)],
    );
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        nat_ty,
        &[(p.zero, zero_body), (p.succ, inner)],
    );
    let value =
        p.b.fix("sub", &[first, second], nat_ty, body, Unfold::Transparent);
    p.b.define("sub", ty, value)
}

/// `NaturalLessOrEqual` as `prelude.lus` writes it: `Unit` at `(.Zero, n)`, `Empty` at
/// `(.Successor(m), .Zero)`, and `NaturalLessOrEqual(m, n)` at `(.Successor(m), .Successor(n))`.
fn define_le(p: &mut Prelude, unit_con: TypeConId, empty_con: TypeConId) -> GlobalId {
    let nat_ty = p.nat_ty;
    let first = p.b.binder(Mark::Many, "m", nat_ty);
    let second = p.b.binder(Mark::Many, "n", nat_ty);
    let sort = p.b.sort();
    let ty = p.b.pi(&[first, second], sort);
    // Inside the body the scope is [m, n, le]: the function is index 0.
    let scrutinee = p.b.var(2);
    let zero_body = p.b.type_con(unit_con);
    // succ(m1) => match n { .. }; the scope is [m, n, le, m1].
    let inner_scrutinee = p.b.var(2);
    let inner_zero = p.b.type_con(empty_con);
    // succ(n1) => le(m1, n1); the scope is [m, n, le, m1, n1].
    let itself = p.b.var(2);
    let m1 = p.b.var(1);
    let n1 = p.b.var(0);
    let inner_succ = p.b.app(itself, &[m1, n1]);
    let motive = p.b.sort();
    let inner = p.b.match_on(
        inner_scrutinee,
        p.nat,
        motive,
        &[(p.zero, inner_zero), (p.succ, inner_succ)],
    );
    let motive = p.b.sort();
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        motive,
        &[(p.zero, zero_body), (p.succ, inner)],
    );
    let result = p.b.sort();
    let value = p.b.fix(
        "NaturalLessOrEqual",
        &[first, second],
        result,
        body,
        Unfold::Transparent,
    );
    p.b.define("NaturalLessOrEqual", ty, value)
}

/// `half` as `prelude.lus` writes it: the recursion is two steps at a time.
fn define_half(p: &mut Prelude) -> GlobalId {
    let nat_ty = p.nat_ty;
    let only = p.b.binder(Mark::Many, "n", nat_ty);
    let ty = p.b.pi(&[only], nat_ty);
    // Inside the body the scope is [n, half].
    let scrutinee = p.b.var(1);
    let zero_body = p.b.ctor(p.zero);
    // succ(n1) => match n1 { .. }; the scope is [n, half, n1].
    let inner_scrutinee = p.b.var(0);
    let inner_zero = p.b.ctor(p.zero);
    // succ(n2) => succ(half(n2)); the scope is [n, half, n1, n2].
    let itself = p.b.var(2);
    let n2 = p.b.var(0);
    let recursive = p.b.app(itself, &[n2]);
    let head = p.b.ctor(p.succ);
    let inner_succ = p.b.app(head, &[recursive]);
    let inner = p.b.match_on(
        inner_scrutinee,
        p.nat,
        nat_ty,
        &[(p.zero, inner_zero), (p.succ, inner_succ)],
    );
    let body = p.b.match_on(
        scrutinee,
        p.nat,
        nat_ty,
        &[(p.zero, zero_body), (p.succ, inner)],
    );
    let value = p.b.fix("half", &[only], nat_ty, body, Unfold::Transparent);
    p.b.define("half", ty, value)
}

// ---- running one translation ------------------------------------------------

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The value of a term that stands under `depth` variables.
fn value<'r>(cx: &Cx<'r>, term: TermId, depth: u32) -> Value<'r> {
    let env = (0..depth).fold(Env::empty(), |env, level| {
        env.push(cx.region(), Value::var(Lvl(level)))
    });
    ok(eval(cx, &env, term))
}

/// The term `constant + sum of coefficient times unknown`.
fn lin(constant: i64, terms: &[(u32, i64)]) -> Linear {
    Linear::new(
        BigInt::from(constant),
        terms
            .iter()
            .map(|(unknown, coefficient)| (Unknown(*unknown), BigInt::from(*coefficient)))
            .collect(),
    )
}

/// `2^64 - 1 - unknown >= 0`, the bound every `natural(x)` carries.
fn bound(unknown: u32) -> Linear {
    Linear::new(
        BigInt::from(u64::MAX),
        vec![(Unknown(unknown), BigInt::from(-1))],
    )
}

/// The problem of a goal and the types of its hypotheses, every value read
/// under `depth` variables. The problem is checked before it is handed back:
/// nothing here may build one that `Problem::check` refuses.
fn run<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: u32,
    goal: TermId,
    hypotheses: &[TermId],
) -> Translated<'r> {
    let answer = try_run(cx, levels, depth, goal, hypotheses);
    match answer {
        Ok(translated) => {
            assert_eq!(translated.problem.check(), Ok(()));
            assert_eq!(translated.problem.facts.len(), translated.facts.len());
            assert_eq!(
                translated.problem.differ.len(),
                translated.differ_from.len()
            );
            let unknowns = translated.unknowns.len();
            assert_eq!(translated.kinds.len(), unknowns);
            assert_eq!(translated.problem.unknowns as usize, unknowns);
            translated
        }
        Err(reason) => panic!("the goal was not in the fragment: {reason:?}"),
    }
}

/// The same, keeping the answer that says the goal is out of the fragment.
fn try_run<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: u32,
    goal: TermId,
    hypotheses: &[TermId],
) -> Result<Translated<'r>, NotInFragment> {
    let goal = value(cx, goal, depth);
    // The proof term of a hypothesis is not read here, so any term stands for
    // it; what is translated is its type.
    let hypotheses: Vec<(TermId, Value<'r>)> = hypotheses
        .iter()
        .map(|ty| (*ty, value(cx, *ty, depth)))
        .collect();
    ok(translate(cx, levels, Lvl(depth), &goal, &hypotheses))
}

// ---- the propositions -------------------------------------------------------

/// A goal of `NaturalLessOrEqual(0, 0)`, whose negation is the one fact `-1 >= 0` and which
/// makes no unknown. Every test about a hypothesis uses it so that what the
/// hypothesis added is what is left.
fn trivial_goal(f: &mut Fixture) -> TermId {
    let zero = f.p.b.nat_lit(0);
    let other = f.p.b.nat_lit(0);
    f.le(zero, other)
}

#[test]
fn le_as_a_hypothesis_is_one_fact() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let hypothesis = f.le(a, b);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    // `NaturalLessOrEqual(a, b)` is `b - a >= 0`, then the negated goal, then
    // the bounds, each the hypothesis the reading made of its atom.
    assert_eq!(
        out.problem.facts,
        vec![lin(0, &[(0, -1), (1, 1)]), lin(-1, &[]), bound(0), bound(1),]
    );
    assert_eq!(out.facts, vec![Some(0), None, Some(1), Some(2)]);
    assert_eq!(out.problem.unknowns, 2);
}

#[test]
fn lt_as_a_hypothesis_unfolds_to_le_of_succ() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let hypothesis = f.lt(a, b);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    // `NaturalLess(a, b)` is `NaturalLessOrEqual(successor(a), b)`, which is `b - a - 1 >= 0`.
    assert_eq!(
        out.problem.facts.first(),
        Some(&lin(-1, &[(0, -1), (1, 1)]))
    );
    assert_eq!(out.facts.first(), Some(&Some(0)));
}

#[test]
fn eq_at_nat_as_a_hypothesis_is_two_facts() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let hypothesis = f.eq_nat(a, b);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(0, 1), (1, -1)]),
            lin(0, &[(0, -1), (1, 1)]),
            lin(-1, &[]),
            bound(0),
            bound(1),
        ]
    );
    assert_eq!(out.facts, vec![Some(0), Some(0), None, Some(1), Some(2)]);
    assert!(out.problem.differ.is_empty());
}

#[test]
fn not_le_as_a_hypothesis_is_the_other_way_round() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let inner = f.le(a, b);
    let hypothesis = f.not(inner);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    // Not `a <= b` is `a > b`, which on whole numbers is `a - b - 1 >= 0`.
    assert_eq!(
        out.problem.facts.first(),
        Some(&lin(-1, &[(0, 1), (1, -1)]))
    );
}

#[test]
fn not_eq_at_nat_as_a_hypothesis_is_a_difference() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let inner = f.eq_nat(a, b);
    let hypothesis = f.not(inner);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    assert_eq!(out.problem.differ, vec![lin(0, &[(0, 1), (1, -1)])]);
    assert_eq!(out.differ_from, vec![Some(0)]);
    // The facts are the negated goal and the two bounds, and nothing else.
    assert_eq!(out.problem.facts, vec![lin(-1, &[]), bound(0), bound(1)]);
    assert_eq!(out.facts, vec![None, Some(1), Some(2)]);
}

/// `Not(Not(Equal(a, b)))`, what the `.No` branch of `!=` gives, is read as
/// the equation: a claim of the fragment is decidable (`lang.md` 3.1).
#[test]
fn a_double_negation_as_a_hypothesis_is_the_claim() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let inner = f.eq_nat(a, b);
    let once = f.not(inner);
    let hypothesis = f.not(once);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    assert!(out.problem.differ.is_empty());
    assert_eq!(
        out.problem.facts.get(..2),
        Some(&[lin(0, &[(0, 1), (1, -1)]), lin(0, &[(0, -1), (1, 1)])][..])
    );
    assert_eq!(out.facts.get(..2), Some(&[Some(0), Some(0)][..]));
}

#[test]
fn le_as_a_goal_is_negated() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let goal = f.le(a, b);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    // To prove `a <= b` the problem holds `a > b`.
    assert_eq!(
        out.problem.facts,
        vec![lin(-1, &[(0, 1), (1, -1)]), bound(0), bound(1)]
    );
    assert_eq!(out.facts, vec![None, Some(0), Some(1)]);
}

#[test]
fn lt_as_a_goal_is_negated() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let goal = f.lt(a, b);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    // `NaturalLess(a, b)` is `successor(a) <= b`, and negated it is `a - b >= 0`.
    assert_eq!(out.problem.facts.first(), Some(&lin(0, &[(0, 1), (1, -1)])));
}

#[test]
fn eq_as_a_goal_is_one_difference() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let goal = f.eq_nat(a, b);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    assert_eq!(out.problem.differ, vec![lin(0, &[(0, 1), (1, -1)])]);
    assert_eq!(out.differ_from, vec![None]);
    assert_eq!(out.problem.facts, vec![bound(0), bound(1)]);
}

#[test]
fn not_le_as_a_goal_is_the_le_itself() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let inner = f.le(a, b);
    let goal = f.not(inner);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    assert_eq!(out.problem.facts.first(), Some(&lin(0, &[(0, -1), (1, 1)])));
}

#[test]
fn not_eq_as_a_goal_is_two_facts() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let inner = f.eq_nat(a, b);
    let goal = f.not(inner);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(0, 1), (1, -1)]),
            lin(0, &[(0, -1), (1, 1)]),
            bound(0),
            bound(1),
        ]
    );
    assert!(out.problem.differ.is_empty());
}

// ---- the interpreted heads --------------------------------------------------

/// The one fact of a goal `NaturalLessOrEqual(term, 0)`, negated: `term - 1 >= 0`. It is how
/// a test reads one term with nothing else in the problem.
fn only_fact<'a>(out: &'a Translated<'_>) -> &'a Linear {
    match out.problem.facts.first() {
        Some(fact) => fact,
        None => panic!("the problem has no fact"),
    }
}

#[test]
fn a_literal_is_its_number() {
    let region = Region::new();
    let mut f = Fixture::new();
    let five = f.p.b.nat_lit(5);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(five, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 0, goal, &[]);
    // `5 <= 0` negated is `5 - 0 - 1 >= 0`.
    assert_eq!(only_fact(&out), &lin(4, &[]));
    assert!(out.unknowns.is_empty());
}

#[test]
fn zero_and_succ_are_numbers() {
    let region = Region::new();
    let mut f = Fixture::new();
    let zero = f.p.b.ctor(f.p.zero);
    let one = f.p.successor(zero);
    let two = f.p.successor(one);
    let other = f.p.b.nat_lit(0);
    let goal = f.le(two, other);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 0, goal, &[]);
    assert_eq!(only_fact(&out), &lin(1, &[]));
}

#[test]
fn succ_of_an_atom_adds_one() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let a = f.nat_of(x);
    let a = f.p.successor(a);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(a, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 1, goal, &[]);
    // `successor(natural(x)) <= 0` negated is `natural(x) + 1 - 0 - 1 >= 0`.
    assert_eq!(only_fact(&out), &lin(0, &[(0, 1)]));
}

#[test]
fn add_is_the_sum_of_its_arguments() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let sum = f.add_of(a, b);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(sum, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    assert_eq!(only_fact(&out), &lin(-1, &[(0, 1), (1, 1)]));
    assert_eq!(out.problem.unknowns, 2);
}

#[test]
fn sub_is_an_unknown_with_two_guarded_facts() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let difference = f.sub_of(a, b);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(difference, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    // The unknowns are `natural(x)`, `natural(y)` and the `truncated_difference` itself.
    assert_eq!(out.problem.unknowns, 3);
    assert_eq!(only_fact(&out), &lin(-1, &[(2, 1)]));
    assert_eq!(
        out.problem.guarded,
        vec![
            Guarded {
                // When `a >= b`, the unknown is `a - b`.
                guards: vec![lin(0, &[(0, 1), (1, -1)])],
                then: vec![
                    lin(0, &[(0, -1), (1, 1), (2, 1)]),
                    lin(0, &[(0, 1), (1, -1), (2, -1)]),
                ],
            },
            Guarded {
                // When `b > a`, it is zero.
                guards: vec![lin(-1, &[(0, -1), (1, 1)])],
                then: vec![lin(0, &[(2, 1)]), lin(0, &[(2, -1)])],
            },
        ]
    );
    // A guarded fact says what `truncated_difference` means, so it rests on no hypothesis and
    // the bounds are the only facts the goal did not make.
    assert_eq!(
        out.problem.facts,
        vec![lin(-1, &[(2, 1)]), bound(0), bound(1)]
    );
}

#[test]
fn half_is_an_unknown_with_two_plain_facts() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let a = f.nat_of(x);
    let halved = f.half_of(a);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(halved, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 1, goal, &[]);
    assert_eq!(out.problem.unknowns, 2);
    assert_eq!(
        out.problem.facts,
        vec![
            // `t - 2h >= 0` and `2h + 1 - t >= 0`, which is `2h <= t <= 2h + 1`,
            // what the rule of `half` states where it makes `h`.
            lin(0, &[(0, 1), (1, -2)]),
            lin(1, &[(0, -1), (1, 2)]),
            // The negated goal.
            lin(-1, &[(1, 1)]),
            bound(0),
        ]
    );
    // The two facts of `half` hold whatever the hypotheses are.
    assert_eq!(out.facts, vec![None, None, None, Some(0)]);
    assert!(out.problem.guarded.is_empty());
}

#[test]
fn a_call_of_closed_numbers_is_its_number_and_no_unknown() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (three, five) = (f.p.b.nat_lit(3), f.p.b.nat_lit(5));
    let truncated = f.sub_of(three, five);
    let seven = f.p.b.nat_lit(7);
    let halved = f.half_of(seven);
    let goal = f.le(truncated, halved);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 0, goal, &[]);
    // `truncated_difference(3, 5)` is `0` and `half(7)` is `3`: no unknown, no guarded fact
    // and no fact of a `half`. The negated goal is `0 - 3 - 1 >= 0`.
    assert_eq!(out.problem.unknowns, 0);
    assert!(out.problem.guarded.is_empty());
    assert_eq!(out.problem.facts, vec![lin(-4, &[])]);
}

#[test]
fn a_sub_written_twice_is_one_unknown() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let first = f.sub_of(a, b);
    // The same call written again, with terms of its own.
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let second = f.sub_of(a, b);
    let goal = f.le(first, second);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    assert_eq!(out.problem.unknowns, 3);
    // Both sides are the same unknown, so the negated goal is `-1 >= 0`.
    assert_eq!(only_fact(&out), &lin(-1, &[]));
    assert_eq!(out.problem.guarded.len(), 2);
}

#[test]
fn two_convertible_atoms_are_one_unknown() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let a = f.alias_of(x);
    let x = f.var(0);
    let b = f.nat_of(x);
    let goal = f.le(a, b);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 1, goal, &[]);
    // `as_nat(x)` is `natural(x)` once it is unfolded, so there is one unknown,
    // and the bound of `natural(x)` holds for it.
    assert_eq!(out.problem.unknowns, 1);
    assert_eq!(out.problem.facts, vec![lin(-1, &[]), bound(0)]);
}

#[test]
fn a_nat_of_a_literal_is_that_number() {
    let region = Region::new();
    let mut f = Fixture::new();
    let five = f.p.b.u64_lit(5);
    let a = f.nat_of(five);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(a, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 0, goal, &[]);
    // `natural(5)` is `5`, so it is no atom and carries no bound.
    assert_eq!(only_fact(&out), &lin(4, &[]));
    assert!(out.unknowns.is_empty());
}

#[test]
fn a_name_that_hides_a_literal_is_that_literal() {
    let region = Region::new();
    let mut f = Fixture::new();
    let big = f.p.b.global(f.pow2_64);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(big, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 0, goal, &[]);
    // `pow2_64` is a definition whose body is `2^64`.
    let expected = Linear::constant(BigInt::from(u64::MAX));
    assert_eq!(only_fact(&out), &expected);
    assert!(out.unknowns.is_empty());
}

#[test]
fn an_atom_that_is_no_call_is_one_unknown() {
    let region = Region::new();
    let mut f = Fixture::new();
    // A variable of type `Natural` is an atom, and it carries no bound.
    let a = f.var(0);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(a, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 1, goal, &[]);
    assert_eq!(out.problem.unknowns, 1);
    assert_eq!(out.problem.facts, vec![lin(-1, &[(0, 1)])]);
}

// ---- what is not of a goal form ---------------------------------------------

#[test]
fn a_hypothesis_that_is_no_goal_form_is_skipped() {
    let region = Region::new();
    let mut f = Fixture::new();
    // A local of type `Natural` says nothing about the goal.
    let plain = f.nat_ty;
    let list = f.list_of_nat();
    let (x, y) = (f.var(0), f.var(1));
    let of_a_list = f.eq_at(list, x, y);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[plain, of_a_list]);
    assert_eq!(out.problem.facts, vec![lin(-1, &[])]);
    assert_eq!(out.facts, vec![None]);
    assert!(out.unknowns.is_empty());
}

#[test]
fn a_not_of_an_eq_at_another_type_is_skipped_too() {
    let region = Region::new();
    let mut f = Fixture::new();
    let list = f.list_of_nat();
    let (x, y) = (f.var(0), f.var(1));
    let inner = f.eq_at(list, x, y);
    let hypothesis = f.not(inner);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    assert_eq!(out.problem.facts, vec![lin(-1, &[])]);
    assert!(out.problem.differ.is_empty());
}

#[test]
fn a_goal_that_is_no_goal_form_is_out_of_the_fragment() {
    let region = Region::new();
    let mut f = Fixture::new();
    let goal = f.nat_ty;
    let (mut cx, mut levels) = f.take_cx(&region);
    let answer = try_run(&mut cx, &mut levels, 0, goal, &[]);
    let reason = match answer {
        Err(NotInFragment::Goal(reason)) => reason,
        other => panic!("the goal was read as a proposition: {other:?}"),
    };
    assert!(
        reason.contains("not `NaturalLessOrEqual`"),
        "the reason was {reason}"
    );
}

#[test]
fn an_eq_at_another_type_as_a_goal_is_out_of_the_fragment() {
    let region = Region::new();
    let mut f = Fixture::new();
    let list = f.list_of_nat();
    let (x, y) = (f.var(0), f.var(1));
    let goal = f.eq_at(list, x, y);
    let (mut cx, mut levels) = f.take_cx(&region);
    let answer = try_run(&mut cx, &mut levels, 2, goal, &[]);
    let reason = match answer {
        Err(NotInFragment::Goal(reason)) => reason,
        other => panic!("the goal was read as a proposition: {other:?}"),
    };
    assert_eq!(
        reason,
        "an `Equal` at a type that is not `Natural`, `Integer` or `Part`"
    );
}

#[test]
fn a_not_of_an_eq_at_another_type_as_a_goal_says_so() {
    let region = Region::new();
    let mut f = Fixture::new();
    let list = f.list_of_nat();
    let (x, y) = (f.var(0), f.var(1));
    let inner = f.eq_at(list, x, y);
    let goal = f.not(inner);
    let (mut cx, mut levels) = f.take_cx(&region);
    let answer = try_run(&mut cx, &mut levels, 2, goal, &[]);
    let reason = match answer {
        Err(NotInFragment::Goal(reason)) => reason,
        other => panic!("the goal was read as a proposition: {other:?}"),
    };
    assert_eq!(
        reason,
        "`Not` of an `Equal` at a type that is not `Natural`, `Integer` or `Part`"
    );
}

// ---- where each fact came from ----------------------------------------------

#[test]
fn every_fact_names_the_hypothesis_it_came_from() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let first = f.le(a, b);
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let second = f.eq_nat(b, a);
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let goal = f.lt(a, b);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[first, second]);
    // One fact for the first hypothesis, two for the second, one for the
    // negated goal, and one bound for each of the two atoms, each read from
    // the hypothesis the reading made of it.
    assert_eq!(
        out.facts,
        vec![Some(0), Some(1), Some(1), None, Some(2), Some(3)]
    );
}

// ---- the hole of `examples/binary_search.lus` -----------------------------

#[test]
fn the_hole_of_a_binary_search_reads_as_a_reader_would_write_it() {
    let region = Region::new();
    let mut f = Fixture::new();
    // The variables, outermost first: lower, upper, mid, h, diff. Under five
    // binders the index of `lower` is 4 and the index of `difference` is 0.
    let index = |name: &str| match name {
        "lower" => 4,
        "upper" => 3,
        "mid" => 2,
        "h" => 1,
        _ => 0,
    };
    let nat_of = |f: &mut Fixture, name: &str| {
        let x = f.var(index(name));
        f.nat_of(x)
    };

    // nonempty: NaturalLessOrEqual(succ(natural(lower)), natural(upper))
    let lower = nat_of(&mut f, "lower");
    let lower = f.p.successor(lower);
    let upper = nat_of(&mut f, "upper");
    let nonempty = f.le(lower, upper);

    // Eq(Natural, natural(mid), add(natural(lower), natural(h)))
    let mid = nat_of(&mut f, "mid");
    let lower = nat_of(&mut f, "lower");
    let h = nat_of(&mut f, "h");
    let sum = f.add_of(lower, h);
    let mid_is = f.eq_nat(mid, sum);

    // Eq(Natural, natural(h), half(natural(diff)))
    let h = nat_of(&mut f, "h");
    let diff = nat_of(&mut f, "diff");
    let halved = f.half_of(diff);
    let h_is = f.eq_nat(h, halved);

    // Eq(Natural, natural(diff), sub(natural(upper), natural(lower)))
    let diff = nat_of(&mut f, "diff");
    let upper = nat_of(&mut f, "upper");
    let lower = nat_of(&mut f, "lower");
    let difference = f.sub_of(upper, lower);
    let diff_is = f.eq_nat(diff, difference);

    // NaturalLess(sub(natural(mid), natural(lower)), sub(natural(upper), natural(lower)))
    let mid = nat_of(&mut f, "mid");
    let lower = nat_of(&mut f, "lower");
    let left = f.sub_of(mid, lower);
    let upper = nat_of(&mut f, "upper");
    let lower = nat_of(&mut f, "lower");
    let right = f.sub_of(upper, lower);
    let goal = f.lt(left, right);

    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(
        &mut cx,
        &mut levels,
        5,
        goal,
        &[nonempty, mid_is, h_is, diff_is],
    );

    // The unknowns, in the order the reading meets them:
    //   0 natural(lower)  1 natural(upper)  2 natural(mid)  3 natural(h)  4 natural(diff)
    //   5 half(natural(diff))
    //   6 sub(natural(upper), natural(lower))
    //   7 sub(natural(mid), natural(lower))
    assert_eq!(out.problem.unknowns, 8);
    assert_eq!(out.unknowns.len(), 8);
    assert_eq!(
        out.problem.facts,
        vec![
            // nonempty: natural(upper) - natural(lower) - 1 >= 0
            lin(-1, &[(0, -1), (1, 1)]),
            // natural(mid) = natural(lower) + natural(h), as two facts
            lin(0, &[(0, -1), (2, 1), (3, -1)]),
            lin(0, &[(0, 1), (2, -1), (3, 1)]),
            // what half(natural(diff)) means, where it is made
            lin(0, &[(4, 1), (5, -2)]),
            lin(1, &[(4, -1), (5, 2)]),
            // natural(h) = half(natural(diff)), as two facts
            lin(0, &[(3, 1), (5, -1)]),
            lin(0, &[(3, -1), (5, 1)]),
            // natural(diff) = sub(natural(upper), natural(lower)), as two facts
            lin(0, &[(4, 1), (6, -1)]),
            lin(0, &[(4, -1), (6, 1)]),
            // the negated goal: succ(u7) > u6 is u7 - u6 >= 0
            lin(0, &[(6, -1), (7, 1)]),
            // the bound of every natural(x), each a hypothesis the reading made
            bound(0),
            bound(1),
            bound(2),
            bound(3),
            bound(4),
        ]
    );
    assert_eq!(
        out.facts,
        vec![
            Some(0),
            Some(1),
            Some(1),
            None,
            None,
            Some(2),
            Some(2),
            Some(3),
            Some(3),
            None,
            Some(4),
            Some(5),
            Some(6),
            Some(7),
            Some(8),
        ]
    );
    assert!(out.problem.differ.is_empty());
    // Two guarded facts for each of the two `truncated_difference` calls, and the `truncated_difference` of the
    // goal's right side is the one the hypothesis already named.
    assert_eq!(
        out.problem.guarded,
        vec![
            Guarded {
                guards: vec![lin(0, &[(0, -1), (1, 1)])],
                then: vec![
                    lin(0, &[(0, 1), (1, -1), (6, 1)]),
                    lin(0, &[(0, -1), (1, 1), (6, -1)]),
                ],
            },
            Guarded {
                guards: vec![lin(-1, &[(0, 1), (1, -1)])],
                then: vec![lin(0, &[(6, 1)]), lin(0, &[(6, -1)])],
            },
            Guarded {
                guards: vec![lin(0, &[(0, -1), (2, 1)])],
                then: vec![
                    lin(0, &[(0, 1), (2, -1), (7, 1)]),
                    lin(0, &[(0, -1), (2, 1), (7, -1)]),
                ],
            },
            Guarded {
                guards: vec![lin(-1, &[(0, 1), (2, -1)])],
                then: vec![lin(0, &[(7, 1)]), lin(0, &[(7, -1)])],
            },
        ]
    );
}

// ---- the depth bound --------------------------------------------------------

#[test]
fn a_term_deeper_than_the_checker_allows_is_an_error() {
    let region = Region::new();
    let mut f = Fixture::new();
    let add = f.p.add;
    let le = f.le;
    let (mut cx, mut levels) = f.take_cx(&region);
    // A chain of `natural_sum` built as a value, so that nothing evaluates it on the
    // way in. What is tested is that the reading stops and says so. A chain
    // of `successor` is one number added, read in a loop, and is no depth.
    let mut deep = Value::var(Lvl(0));
    for _ in 0..(MAX_DEPTH + 16) {
        let args = region.run([Value::var(Lvl(0)), deep]);
        deep = Value::Rigid(
            Head::Global(add, lus_core::region::Thin::empty()),
            Spine::one(Elim::App(args)),
        );
    }
    let args = region.run([deep, Value::Nat(region.nat(BigUint::ZERO))]);
    let goal = Value::Rigid(
        Head::Global(le, lus_core::region::Thin::empty()),
        Spine::one(Elim::App(args)),
    );
    let answer = translate(&mut cx, &mut levels, Lvl(1), &goal, &[]);
    assert_eq!(answer.err(), Some(CoreError::TooDeep));
}

/// A chain of `successor` longer than the depth the checker allows is one number
/// added: the closed length of a long list is such a chain.
#[test]
fn a_long_chain_of_succ_is_one_number_added() {
    let region = Region::new();
    let mut f = Fixture::new();
    let succ = f.p.succ;
    let le = f.le;
    let (mut cx, mut levels) = f.take_cx(&region);
    let links = MAX_DEPTH + 16;
    let mut long = Value::var(Lvl(0));
    for _ in 0..links {
        long = Value::own_ctor(succ, region.run([long]));
    }
    let args = region.run([long, Value::Nat(region.nat(BigUint::ZERO))]);
    let goal = Value::Rigid(
        Head::Global(le, lus_core::region::Thin::empty()),
        Spine::one(Elim::App(args)),
    );
    let answer = translate(&mut cx, &mut levels, Lvl(1), &goal, &[]);
    let Ok(Ok(read)) = answer else {
        panic!("the chain is not read: {answer:?}");
    };
    // The negated goal is `x + links >= 1`.
    assert_eq!(only_fact(&read), &lin(i64::from(links) - 1, &[(0, 1)]));
}

#[test]
fn a_chain_reads_the_same_deep_inside_as_at_the_top() {
    let region = Region::new();
    // How many terms the chain holds. The deepest one stands under as many
    // steps of the walk, and has to be read exactly as the first one is.
    const LINKS: i64 = 400;
    let mut f = Fixture::new();
    let link = |f: &mut Fixture| {
        let x = f.var(0);
        let a = f.nat_of(x);
        f.p.successor(a)
    };
    let alone = link(&mut f);
    let zero = f.p.b.nat_lit(0);
    let top = f.le(alone, zero);

    let mut chain = link(&mut f);
    for _ in 1..LINKS {
        let next = link(&mut f);
        chain = f.add_of(next, chain);
    }
    let zero = f.p.b.nat_lit(0);
    let whole = f.le(chain, zero);

    let (mut cx, mut levels) = f.take_cx(&region);
    let top = run(&mut cx, &mut levels, 1, top, &[]);
    let whole = run(&mut cx, &mut levels, 1, whole, &[]);
    // One link is `natural(x) + 1`, so the negated goal is `natural(x) >= 0`.
    assert_eq!(only_fact(&top), &lin(0, &[(0, 1)]));
    // The chain is that same reading, `LINKS` times over.
    assert_eq!(only_fact(&whole), &lin(LINKS - 1, &[(0, LINKS)]));
    assert_eq!(whole.problem.unknowns, 1);
}

// ---- what the unknowns are --------------------------------------------------

#[test]
fn every_unknown_says_which_rule_made_it() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let difference = f.sub_of(a, b);
    let halved = f.half_of(difference);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(halved, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    // `natural(x)`, `natural(y)`, the `truncated_difference` and the `half` over it.
    assert_eq!(
        out.kinds,
        vec![Kind::Atom, Kind::Atom, Kind::Sub, Kind::Half]
    );
}

#[test]
fn an_atom_that_holds_a_type_written_twice_is_one_unknown() {
    let region = Region::new();
    let mut f = Fixture::new();
    // The two `Type`s are written apart, so they are two universe levels and
    // comparing them records that they are one (`lang.md` 1.4).
    let first = f.size_of_a_type();
    let second = f.size_of_a_type();
    let goal = f.le(first, second);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 0, goal, &[]);
    assert_eq!(out.problem.unknowns, 1);
    assert_eq!(out.kinds, vec![Kind::Atom]);
    assert_eq!(out.problem.facts, vec![lin(-1, &[])]);
    // What the answer rested on reached the levels of the run, and holds.
    assert!(levels.edge_count() > 0);
    assert!(levels.check().is_ok());
}

#[test]
fn an_atom_whose_normal_form_is_nat_carries_the_bound() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let a = f.alias_of(x);
    let zero = f.p.b.nat_lit(0);
    let goal = f.le(a, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 1, goal, &[]);
    // `as_nat(x)` is `natural(x)` in normal form, and nothing else in the problem
    // is, so the bound is there on its own account.
    assert_eq!(out.problem.unknowns, 1);
    assert_eq!(out.problem.facts, vec![lin(-1, &[(0, 1)]), bound(0)]);
}

#[test]
fn two_atoms_that_are_not_convertible_stay_two_unknowns() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let goal = f.le(x, y);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    assert_eq!(out.problem.unknowns, 2);
    assert_eq!(out.problem.facts, vec![lin(-1, &[(0, 1), (1, -1)])]);
}

#[test]
fn le_of_succ_written_by_hand_is_lt() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let by_hand = f.p.successor(a);
    let by_hand = f.le(by_hand, b);
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let by_name = f.lt(a, b);
    let (mut cx, mut levels) = f.take_cx(&region);
    let by_hand = run(&mut cx, &mut levels, 2, by_hand, &[]);
    let by_name = run(&mut cx, &mut levels, 2, by_name, &[]);
    assert_eq!(by_hand.problem, by_name.problem);
}

#[test]
fn a_skipped_hypothesis_does_not_shift_the_numbering() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let first = f.le(a, b);
    // A local of type `Natural` sits between the two that are read.
    let skipped = f.nat_ty;
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let third = f.eq_nat(a, b);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[first, skipped, third]);
    // The third hypothesis is still the third, not the second.
    assert_eq!(
        out.facts,
        vec![Some(0), Some(2), Some(2), None, Some(3), Some(4)]
    );
}

#[test]
fn a_differ_from_the_goal_and_one_from_a_hypothesis_stand_together() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let inner = f.eq_nat(a, b);
    let hypothesis = f.not(inner);
    let (x, z) = (f.var(0), f.var(2));
    let (a, c) = (f.nat_of(x), f.nat_of(z));
    let goal = f.eq_nat(a, c);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 3, goal, &[hypothesis]);
    assert_eq!(
        out.problem.differ,
        vec![lin(0, &[(0, 1), (1, -1)]), lin(0, &[(0, 1), (2, -1)])]
    );
    assert_eq!(out.differ_from, vec![Some(0), None]);
    // The facts are the three bounds and nothing else.
    assert_eq!(out.problem.facts, vec![bound(0), bound(1), bound(2)]);
}

/// A goal `Not(Not(NaturalLessOrEqual(a, b)))` is the claim `NaturalLessOrEqual(a, b)`: its problem holds
/// the negation of the order (`lang.md` 3.1).
#[test]
fn a_not_of_a_not_as_a_goal_is_the_claim() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y) = (f.var(0), f.var(1));
    let (a, b) = (f.nat_of(x), f.nat_of(y));
    let inner = f.le(a, b);
    let inner = f.not(inner);
    let goal = f.not(inner);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    assert_eq!(
        out.problem.facts,
        vec![lin(-1, &[(0, 1), (1, -1)]), bound(0), bound(1)]
    );
}

// ---- parts (lang.md 3.1) ------------------------------------------------------

/// The unknowns of the rational sort, by number.
fn rational(out: &Translated) -> Vec<u32> {
    out.problem.rational.iter().map(|at| at.0).collect()
}

/// The facts that are strict, by number.
fn strict(out: &Translated) -> Vec<u32> {
    out.problem.strict.iter().copied().collect()
}

#[test]
fn a_part_that_is_at_most_a_half_is_one_fact_in_whole_numbers() {
    let region = Region::new();
    // `PartLessOrEqual(p, 1/2)` is `1/2 - p >= 0`, stated as `1 - 2p >= 0`.
    let mut f = Fixture::new();
    let (p, half) = (f.var(0), f.part(1, 2));
    let hypothesis = f.part_le(p, half);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 1, goal, &[hypothesis]);
    assert_eq!(out.kinds, vec![Kind::Part]);
    assert_eq!(rational(&out), vec![0]);
    // The hypothesis, the negated goal, and then that the part is above zero.
    assert_eq!(
        out.problem.facts,
        vec![lin(1, &[(0, -2)]), lin(-1, &[]), lin(0, &[(0, 1)])]
    );
    assert_eq!(strict(&out), vec![2]);
    assert_eq!(out.facts, vec![Some(0), None, None]);
}

#[test]
fn a_strict_order_of_parts_is_a_strict_fact() {
    let region = Region::new();
    // `PartLess(part_half(p), q)` is `q - p/2 > 0`, stated as `2q - p > 0`.
    let mut f = Fixture::new();
    let (p, q) = (f.var(1), f.var(0));
    let half = f.part_half(p);
    let hypothesis = f.part_lt(half, q);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    assert_eq!(out.kinds, vec![Kind::Part, Kind::Part]);
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(0, -1), (1, 2)]),
            lin(-1, &[]),
            lin(0, &[(0, 1)]),
            lin(0, &[(1, 1)]),
        ]
    );
    assert_eq!(strict(&out), vec![0, 2, 3]);
}

#[test]
fn the_not_of_an_order_of_parts_turns_it_around_and_adds_nothing() {
    let region = Region::new();
    // The goal `PartLessOrEqual(p, q)` is negated to `p - q > 0`, and the goal
    // `PartLess(p, q)` to `p - q >= 0`: there is no next rational.
    let mut f = Fixture::new();
    let (p, q) = (f.var(1), f.var(0));
    let goal = f.part_le(p, q);
    let (p, q) = (f.var(1), f.var(0));
    let other = f.part_lt(p, q);
    let (p, q) = (f.var(1), f.var(0));
    let inner = f.part_lt(p, q);
    let written = f.not(inner);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[]);
    assert_eq!(out.problem.facts[0], lin(0, &[(0, 1), (1, -1)]));
    assert_eq!(strict(&out), vec![0, 1, 2]);
    let out = run(&mut cx, &mut levels, 2, other, &[]);
    assert_eq!(out.problem.facts[0], lin(0, &[(0, 1), (1, -1)]));
    assert_eq!(strict(&out), vec![1, 2]);
    // A written `Not(PartLess(p, q))` as a hypothesis is the same fact.
    let trivial = out.problem.facts[0].clone();
    let out = run(&mut cx, &mut levels, 2, written, &[written]);
    assert_eq!(out.problem.facts[0], trivial);
    assert_eq!(out.problem.facts[1], lin(0, &[(0, -1), (1, 1)]));
    assert_eq!(strict(&out), vec![1, 2, 3]);
}

#[test]
fn an_equation_between_parts_is_two_facts_and_its_not_is_a_difference() {
    let region = Region::new();
    // `Equal(Part, part_sum(p, q), 1)` is `p + q - 1 >= 0` and its negation.
    let mut f = Fixture::new();
    let (p, q, one) = (f.var(1), f.var(0), f.part(1, 1));
    let sum = f.part_sum(p, q);
    let hypothesis = f.eq_part(sum, one);
    let (p, q) = (f.var(1), f.var(0));
    let inner = f.eq_part(p, q);
    let differs = f.not(inner);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis, differs]);
    assert_eq!(
        out.problem.facts,
        vec![
            lin(-1, &[(0, 1), (1, 1)]),
            lin(1, &[(0, -1), (1, -1)]),
            lin(-1, &[]),
            lin(0, &[(0, 1)]),
            lin(0, &[(1, 1)]),
        ]
    );
    assert_eq!(strict(&out), vec![3, 4]);
    assert_eq!(out.problem.differ, vec![lin(0, &[(0, 1), (1, -1)])]);
    assert_eq!(out.differ_from, vec![Some(1)]);
}

#[test]
fn a_fact_over_parts_is_multiplied_by_the_least_common_multiple_and_no_more() {
    let region = Region::new();
    // `PartLessOrEqual(part_sum(part_product(1/6, p), part_product(q, 1/4)), 2/3)` is
    // `2/3 - p/6 - q/4 >= 0`, times twelve: `8 - 2p - 3q >= 0`. The common
    // factor of a fact is left in: `PartLessOrEqual(part_sum(p, p), 1)` is
    // `1 - 2p >= 0`, and `PartLessOrEqual(part_sum(p, p), part_sum(q, q))` stays
    // `2q - 2p >= 0`.
    let mut f = Fixture::new();
    let (p, q) = (f.var(1), f.var(0));
    let (sixth, fourth, bound) = (f.part(1, 6), f.part(1, 4), f.part(2, 3));
    let (left, right) = (f.part_of(sixth, p), f.part_of(q, fourth));
    let sum = f.part_sum(left, right);
    let first = f.part_le(sum, bound);
    let (p, again, q, more) = (f.var(1), f.var(1), f.var(0), f.var(0));
    let (twice_p, twice_q) = (f.part_sum(p, again), f.part_sum(q, more));
    let second = f.part_le(twice_p, twice_q);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[first, second]);
    assert_eq!(out.kinds, vec![Kind::Part, Kind::Part]);
    assert_eq!(out.problem.facts[0], lin(8, &[(0, -2), (1, -3)]));
    assert_eq!(out.problem.facts[1], lin(0, &[(0, -2), (1, 2)]));
}

#[test]
fn a_product_with_a_literal_is_a_multiple_and_half_of_it_is_the_same_term() {
    let region = Region::new();
    // `Equal(Part, part_product(1/2, p), part_half(p))`: both sides are `p/2`, so the
    // goal negated is the difference `0`, over the one unknown `p`.
    let mut f = Fixture::new();
    let (half, p, again) = (f.part(1, 2), f.var(0), f.var(0));
    let (left, right) = (f.part_of(half, p), f.part_half(again));
    let goal = f.eq_part(left, right);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 1, goal, &[]);
    assert_eq!(out.kinds, vec![Kind::Part]);
    assert_eq!(out.problem.differ, vec![lin(0, &[])]);
    assert_eq!(out.problem.facts, vec![lin(0, &[(0, 1)])]);
    assert_eq!(strict(&out), vec![0]);
}

#[test]
fn a_product_of_two_parts_is_one_unknown_and_the_same_product_is_the_same_one() {
    let region = Region::new();
    // `PartLessOrEqual(part_product(p, q), r)` and `PartLess(r, part_sum(part_product(p, q), q))`:
    // `p` is unknown 0 and `q` 1, the product of the two is 2 both times,
    // and `r` is 3 (`lang.md` 3.1).
    let mut f = Fixture::new();
    let (p, q, r) = (f.var(2), f.var(1), f.var(0));
    let product = f.part_of(p, q);
    let first = f.part_le(product, r);
    let (p, q, r, more) = (f.var(2), f.var(1), f.var(0), f.var(1));
    let product = f.part_of(p, q);
    let sum = f.part_sum(product, more);
    let second = f.part_lt(r, sum);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 3, goal, &[first, second]);
    assert_eq!(
        out.kinds,
        vec![Kind::Part, Kind::Part, Kind::Product, Kind::Part]
    );
    assert_eq!(rational(&out), vec![0, 1, 2, 3]);
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(2, -1), (3, 1)]),
            lin(0, &[(1, 1), (2, 1), (3, -1)]),
            lin(-1, &[]),
            lin(0, &[(0, 1)]),
            lin(0, &[(1, 1)]),
            lin(0, &[(2, 1)]),
            lin(0, &[(3, 1)]),
        ]
    );
    assert_eq!(strict(&out), vec![1, 3, 4, 5, 6]);
}

#[test]
fn the_functions_of_parts_are_read_on_literals() {
    let region = Region::new();
    // `part_sum(1/3, 2/3)` is `1`, `part_half(1/2)` is `1/4`, and
    // `part_product(2/3, 3/4)` is `1/2`: a goal of literals has no unknown, and
    // its negation is one fact with no unknown.
    let mut f = Fixture::new();
    let (third, rest, one) = (f.part(1, 3), f.part(2, 3), f.part(1, 1));
    let sum = f.part_sum(third, rest);
    let whole = f.eq_part(sum, one);
    let (half, fourth) = (f.part(1, 2), f.part(1, 4));
    let halved = f.part_half(half);
    let quarter = f.part_le(halved, fourth);
    let (two_thirds, three_fourths, half) = (f.part(2, 3), f.part(3, 4), f.part(1, 2));
    let product = f.part_of(two_thirds, three_fourths);
    let below = f.part_lt(product, half);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 0, whole, &[]);
    assert_eq!(out.problem.unknowns, 0);
    assert_eq!(out.problem.differ, vec![lin(0, &[])]);
    let out = run(&mut cx, &mut levels, 0, quarter, &[]);
    assert_eq!(out.problem.facts, vec![lin(0, &[])]);
    assert_eq!(strict(&out), vec![0]);
    // `PartLess(1/2, 1/2)` negated is `0 >= 0`, which every assignment meets.
    let out = run(&mut cx, &mut levels, 0, below, &[]);
    assert_eq!(out.problem.facts, vec![lin(0, &[])]);
    assert_eq!(strict(&out), Vec::<u32>::new());
}

#[test]
fn the_facts_that_are_built_in_are_stated_in_the_order_of_the_unknowns() {
    let region = Region::new();
    // `NaturalLessOrEqual(natural(x), n)`, `PartLessOrEqual(p, 1)`, `NaturalLessOrEqual(natural(y), n)`: the unknowns are
    // `natural(x)`, `n`, `p`, `natural(y)`, and after the negated goal come the bound
    // of `natural(x)`, then `p > 0`, then the bound of `natural(y)`.
    let mut f = Fixture::new();
    let (x, n) = (f.var(3), f.var(1));
    let a = f.nat_of(x);
    let first = f.le(a, n);
    let (p, one) = (f.var(0), f.part(1, 1));
    let second = f.part_le(p, one);
    let (y, n) = (f.var(2), f.var(1));
    let b = f.nat_of(y);
    let third = f.le(b, n);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 4, goal, &[first, second, third]);
    assert_eq!(
        out.kinds,
        vec![Kind::Atom, Kind::Atom, Kind::Part, Kind::Atom]
    );
    assert_eq!(rational(&out), vec![2]);
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(0, -1), (1, 1)]),
            lin(1, &[(2, -1)]),
            lin(0, &[(1, 1), (3, -1)]),
            lin(-1, &[]),
            bound(0),
            bound(3),
            lin(0, &[(2, 1)]),
        ]
    );
    assert_eq!(strict(&out), vec![6]);
}

// ---- the size of an array (lang.md 3.1) -----------------------------------------

#[test]
fn the_size_of_an_array_is_its_length_times_the_size_of_a_cell() {
    let region = Region::new();
    // `NaturalLess(0, size(Array(T, n)))`: the size of the array is what its
    // layout computes, `natural_product(n, size(T))` (`lang.md` 3.1). `n` is
    // unknown 0, `size(T)` is 1, and their product is 2.
    let mut f = Fixture::new();
    let (ty, n, zero) = (f.var(1), f.var(0), f.p.b.nat_lit(0));
    let array = f.array_of(ty, n);
    let size = f.size_of(array);
    let hypothesis = f.lt(zero, size);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 2, goal, &[hypothesis]);
    assert_eq!(out.kinds, vec![Kind::Atom, Kind::Atom, Kind::Product]);
    assert_eq!(rational(&out), Vec::<u32>::new());
    assert_eq!(out.problem.facts, vec![lin(-1, &[(2, 1)]), lin(-1, &[])]);
    assert!(out.problem.guarded.is_empty());
}

#[test]
fn the_size_of_an_array_of_arrays_is_one_product_of_three() {
    let region = Region::new();
    // `size(Array(Array(T, n), m))` is `m` times `n` times `size(T)`, and met
    // twice it is the same product.
    let mut f = Fixture::new();
    let (ty, n, m) = (f.var(2), f.var(1), f.var(0));
    let inner = f.array_of(ty, n);
    let outer = f.array_of(inner, m);
    let (size, zero) = (f.size_of(outer), f.p.b.nat_lit(0));
    let first = f.lt(zero, size);
    let (ty, n, m) = (f.var(2), f.var(1), f.var(0));
    let inner = f.array_of(ty, n);
    let outer = f.array_of(inner, m);
    let (size, one) = (f.size_of(outer), f.p.b.nat_lit(1));
    let second = f.le(one, size);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 3, goal, &[first, second]);
    // `m`, `n`, `size(T)`, `n * size(T)` and `m * n * size(T)`.
    assert_eq!(
        out.kinds,
        vec![
            Kind::Atom,
            Kind::Atom,
            Kind::Atom,
            Kind::Product,
            Kind::Product
        ]
    );
    assert_eq!(
        out.problem.facts,
        vec![lin(-1, &[(4, 1)]), lin(-1, &[(4, 1)]), lin(-1, &[])]
    );
}

#[test]
fn the_size_of_a_type_that_is_no_array_is_an_atom_and_no_more() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (ty, zero) = (f.var(0), f.p.b.nat_lit(0));
    let size = f.size_of(ty);
    let hypothesis = f.lt(zero, size);
    let goal = trivial_goal(&mut f);
    let (mut cx, mut levels) = f.take_cx(&region);
    let out = run(&mut cx, &mut levels, 1, goal, &[hypothesis]);
    assert_eq!(out.kinds, vec![Kind::Atom]);
    assert!(out.problem.guarded.is_empty());
}

// ---- terms read after the hypotheses ---------------------------------------

#[test]
fn terms_read_after_the_hypotheses_share_their_unknowns() {
    let region = Region::new();
    let mut f = Fixture::new();
    let (x, y, z) = (f.var(0), f.var(1), f.var(2));
    let (a, b, c) = (f.nat_of(x), f.nat_of(y), f.nat_of(z));
    let hypothesis = f.eq_nat(a, b);
    // `natural(x)`, `successor(natural(y))` and `natural(z)`, each named by `Equal(Natural, t, t)`.
    let succ = f.p.successor(b);
    let terms = [f.eq_nat(a, a), f.eq_nat(succ, succ), f.eq_nat(c, c)];
    let (mut cx, mut levels) = f.take_cx(&region);
    let hypotheses = vec![(hypothesis, value(&cx, hypothesis, 3))];
    let terms: Vec<Value> = terms.iter().map(|term| value(&cx, *term, 3)).collect();
    let read = ok(translate_terms(
        &mut cx,
        &mut levels,
        Lvl(3),
        &hypotheses,
        &terms,
    ));
    let Some((out, readings)) = read else {
        panic!("the terms were not read");
    };
    // The facts are those of the hypothesis and the bound of each atom:
    // none of the terms says anything of itself.
    assert_eq!(
        out.problem.facts,
        vec![
            lin(0, &[(0, 1), (1, -1)]),
            lin(0, &[(0, -1), (1, 1)]),
            bound(0),
            bound(1),
            bound(2),
        ]
    );
    assert!(out.problem.differ.is_empty());
    // `natural(x)` and `natural(y)` are the unknowns of the hypothesis; `natural(z)` is
    // a third one.
    let model: Vec<Rational> = [3u32, 3, 5]
        .iter()
        .map(|n| Rational::from(BigUint::from(*n)))
        .collect();
    let numbers: Vec<Option<Rational>> =
        readings.iter().map(|reading| reading.at(&model)).collect();
    let expected: Vec<Option<Rational>> = [3u32, 4, 5]
        .iter()
        .map(|n| Some(Rational::from(BigUint::from(*n))))
        .collect();
    assert_eq!(numbers, expected);
    // Two terms apart are the difference a goal between them negates.
    let (Some(first), Some(second)) = (readings.first(), readings.get(1)) else {
        panic!("a reading is missing");
    };
    assert_eq!(first.minus(second), lin(-1, &[(0, 1), (1, -1)]));
}

#[test]
fn a_term_that_is_no_equation_is_not_read() {
    let region = Region::new();
    let mut f = Fixture::new();
    let x = f.var(0);
    let a = f.nat_of(x);
    let zero = f.p.b.nat_lit(0);
    let not_an_equation = f.le(a, zero);
    let (mut cx, mut levels) = f.take_cx(&region);
    let terms = vec![value(&cx, not_an_equation, 1)];
    let read = ok(translate_terms(&mut cx, &mut levels, Lvl(1), &[], &terms));
    assert!(read.is_none());
}
