//! The program every test starts from: the pieces of the prelude, of
//! `fixed_integers.lus` and of `memory.lus` that the rules of the kernel speak of,
//! each declared with its class, the builtins set, and the table of answers a
//! test fills by hand.
//!
//! `Natural` is of class `ghost`, as every type whose fields are all of class `ghost`
//! (`lang.md` 4.3): it is specification data. The runtime data of a test is
//! `u64`.
//!
//! Every term the fixture makes stands at no place in the source. A test puts
//! the one term that breaks a rule at `HERE`, so that a refusal can be read as
//! the line it stands on.

use lus_core::testing::Builder;
use lus_kernel::class::erased_by_type;
use lus_kernel::eval::eval;
use lus_kernel::value::Env;
use lus_kernel::{Kernel, Refusal, Why, check_program};
use lus_term::arith::certificate::Certificate;
use lus_term::check::CheckInfo;
use lus_term::ids::{
    Class, CtorId, GlobalId, Ix, LevelId, Lvl, Mark, Origin, TelescopeId, TermId, TypeConId,
};
use lus_term::library::{Found, Known};
use lus_term::signature::{GlobalKind, TypeConDecl};
use lus_term::store::{Evidence, Refutation};
use lus_term::term::{
    Binder, DecidedData, FixKind, Form, LetData, MatchData, Range, SortClass, Term, Unfold,
};
use lus_term::term::{SOME_VALUE, Written};

/// A certificate with no problem beside it yet: [`Fx::read`] writes the
/// one the kernel reads.
pub fn unread(certificate: Certificate) -> Evidence {
    Evidence::Refuted(Box::new(Refutation {
        atoms: Vec::new(),
        sources: Vec::new(),
        certificate,
    }))
}

/// `evidence` with each certificate in it given the atoms and the sources
/// the checker reads for a hole of the closed `goal` that holds
/// `hypotheses`, and numbered over them as the checker numbers a hole that
/// holds every hypothesis it is given (`compiler.md` 3.5). A certificate
/// written by hand names the facts in the order the checker states them:
/// the hypotheses in their order, then the negated goal, then the bounds
/// of the integers it read, then what each made unknown and each part
/// states. A certificate the checker cannot cut to its reading is left as
/// it was, with no source, and the kernel refuses it.
pub fn read_with_checker(
    b: &mut Builder,
    goal: TermId,
    hypotheses: &[TermId],
    evidence: Evidence,
) -> Evidence {
    let Evidence::Refuted(found) = evidence else {
        return evidence;
    };
    let region = lus_core::region::Region::new();
    let mut levels = b.level_graph();
    let mut cx = b.take_cx(&region);
    let made = refutation_of(&mut cx, &mut levels, goal, hypotheses, &found.certificate);
    let (store, signature, _) = cx.into_parts();
    b.store = store;
    b.signature = signature;
    match made {
        Some(made) => Evidence::Refuted(Box::new(made)),
        None => Evidence::Refuted(found),
    }
}

/// The problem the checker reads a hole of the closed `goal` as, under no
/// hypothesis, or `None` where it reads none.
pub fn checker_problem(b: &mut Builder, goal: TermId) -> Option<lus_term::arith::problem::Problem> {
    let region = lus_core::region::Region::new();
    let mut levels = b.level_graph();
    let mut cx = b.take_cx(&region);
    let made = translated_of(&mut cx, &mut levels, goal, &[]).map(|read| read.problem);
    let (store, signature, _) = cx.into_parts();
    b.store = store;
    b.signature = signature;
    made
}

/// The certificate as the checker would hold it, or `None`.
fn refutation_of<'r>(
    cx: &mut lus_core::eval::Cx<'r>,
    levels: &mut lus_core::level::LevelGraph,
    goal: TermId,
    hypotheses: &[TermId],
    certificate: &Certificate,
) -> Option<Refutation> {
    let translated = translated_of(cx, levels, goal, hypotheses)?;
    let held = u32::try_from(hypotheses.len()).ok()?;
    let (made, kept) = translated.refutation(cx, certificate, (held, true)).ok()?;
    (kept.len() == hypotheses.len()).then_some(made)
}

/// The checker's reading of a hole of the closed `goal` that holds
/// `hypotheses`, terms under the locals of the goal.
fn translated_of<'r>(
    cx: &mut lus_core::eval::Cx<'r>,
    levels: &mut lus_core::level::LevelGraph,
    goal: TermId,
    hypotheses: &[TermId],
) -> Option<lus_core::arith::translate::Translated<'r>> {
    use lus_core::arith::translate::{translate, translate_empty};
    use lus_core::check::typing::{Locals, type_of};
    use lus_core::eval::{close_body, eval_at, force_at, open_telescope};
    use lus_core::value::{Env as CoreEnv, Value as CoreValue};
    let goal = eval_at(cx, &CoreEnv::empty(), goal, 0).ok()?;
    let mut locals = Locals::new(cx.region());
    // The locals of the goal are its first binders.
    let conclusion = match force_at(cx, goal, 0).ok()? {
        CoreValue::Pi(closure, _) => {
            let count = cx.store().telescope_len(closure.telescope);
            let vars: Vec<CoreValue> = (0..count)
                .map(|at| CoreValue::var(Lvl(locals.depth().0 + at)))
                .collect();
            let binders = open_telescope(cx, &closure, &vars, 0).ok()?;
            for binder in binders {
                locals.push_bound(binder.ty);
            }
            close_body(cx, &closure, &vars, 0).ok()?
        }
        // The head as written is read first (`lang.md` 3.1): a goal that is
        // no function type is kept as it is, not computed.
        _ => goal,
    };
    let mut read = Vec::with_capacity(hypotheses.len());
    for term in hypotheses {
        let ty = type_of(cx, levels, &mut locals, *term).ok()?;
        read.push((*term, ty));
    }
    // The parameters of a goal of function type are hypotheses after those
    // the hole holds, as the checker reads them (`lang.md` section 3). A
    // `Not(P)` stays whole, as the kernel opens it, unless `P` is a `Not` or
    // `Empty`.
    let not = cx.signature().builtins().global(Known::PreludeNot);
    let empty_con = cx.signature().builtins().type_con(Known::PreludeEmpty);
    let is_not = |value: &CoreValue| match value.applied() {
        Some((id, [inner])) if Some(id) == not => {
            !matches!(
                inner.applied(), Some((id, [_])) if Some(id) == not
            ) && !matches!(inner, CoreValue::TypeCon(id, args, ..) if args.is_empty() && Some(*id) == empty_con)
        }
        _ => false,
    };
    let mut conclusion = conclusion;
    while !is_not(&conclusion)
        && let CoreValue::Pi(closure, _) = force_at(cx, conclusion, 0).ok()?
    {
        let count = cx.store().telescope_len(closure.telescope);
        let vars: Vec<CoreValue> = (0..count)
            .map(|at| CoreValue::var(Lvl(locals.depth().0 + at)))
            .collect();
        let binders = open_telescope(cx, &closure, &vars, 0).ok()?;
        for binder in binders {
            read.push((TermId::new(0), binder.ty));
            locals.push_bound(binder.ty);
        }
        conclusion = close_body(cx, &closure, &vars, 0).ok()?;
    }
    let depth = locals.depth();
    let empty = matches!(
        force_at(cx, conclusion, 0).ok()?,
        CoreValue::TypeCon(id, args, ..)
            if args.is_empty() && cx.signature().builtins().type_con(Known::PreludeEmpty) == Some(id)
    );
    // A `Not(P)` of a `P` that states nothing is decided from the
    // hypotheses alone.
    if !empty
        && is_not(&conclusion)
        && let Ok(Err(_)) = translate(cx, levels, depth, &conclusion, &read)
    {
        return translate_empty(cx, levels, depth, &read).ok();
    }
    let made = match empty {
        true => translate_empty(cx, levels, depth, &read).map(Ok),
        false => translate(cx, levels, depth, &conclusion, &read),
    };
    made.ok()?.ok()
}

/// The place of the one term a test breaks a rule with.
pub const HERE: u32 = 1;

/// The fixture program, and the order its globals were declared in, which is
/// the order the kernel checks them in.
pub struct Fx {
    /// What makes the terms.
    pub b: Builder,
    /// `Natural`, with `zero` and `successor(free predecessor: Natural)`.
    pub nat: TypeConId,
    /// `zero`.
    pub zero: CtorId,
    /// `successor`.
    pub succ: CtorId,
    /// `unit` of `Unit`, a `free type`: a value of another type than `Natural`.
    pub unit: CtorId,
    /// `Bool`, a `free type` with the constructors `yes` and `no` and no field:
    /// a tag that runs.
    pub boolean: TypeConId,
    /// `yes` of `Bool`.
    pub yes: CtorId,
    /// `no` of `Bool`.
    pub no: CtorId,
    /// `Empty`, with no constructor.
    pub empty: TypeConId,
    /// `Holds`, the claim `NaturalLessOrEqual` gives at two closed numbers
    /// in order.
    pub holds: TypeConId,
    /// `Fails`, the claim it gives at two closed numbers out of order.
    pub fails: TypeConId,
    /// `NaturalLessOrEqual(m: Natural, n: Natural) -> proposition Type`, a function by
    /// recursion on its two numbers (`lang.md` 1.3, 3.1).
    pub le: GlobalId,
    /// `NaturalLess(m, n)`, the function that gives `NaturalLessOrEqual(successor(m), n)`.
    pub lt: GlobalId,
    /// `AtMost(m: Natural, n: Natural)`, an order written as a type with
    /// constructors: `m` is a parameter and `n` an index.
    pub at_most: TypeConId,
    /// `at_most_reflexive: AtMost(m, m)`.
    pub at_most_reflexive: CtorId,
    /// `Lexicographic` of the prelude, over two tuples.
    pub lex: TypeConId,
    /// `lex_first`: the first measure goes down.
    pub lex_first: CtorId,
    /// `lex_second`: the first measure stays and the second goes down.
    pub lex_second: CtorId,
    /// `NoSize`, an axiom.
    pub no_size: GlobalId,
    /// `Token`, a `linear type` with no constructor: a value of it is used once,
    /// and it has no size.
    pub token: GlobalId,
    /// `u64`, `FixedInteger(.Unsigned, .Bits64)`: a type of the backend's table,
    /// so it has a size.
    pub u64: GlobalId,
    /// `Accessible(T, less, x)`, the fuel of a `decreases` (`lang.md` 2.8).
    pub acc_type: TypeConId,
    /// `accessible(below)`, its one constructor.
    pub acc: CtorId,
    order: Vec<GlobalId>,
    erased: Vec<bool>,
    /// The globals whose erased entry the test states as it is, even where
    /// the class of the type says otherwise.
    pinned: Vec<GlobalId>,
}

impl Fx {
    /// The fixture, with nothing of a test in it yet.
    pub fn new() -> Fx {
        let mut b = Builder::new();
        let mut order = Vec::new();
        let mut erased = Vec::new();

        // Natural = type Natural { zero; succ(free pred: Natural); };
        let nat = b.declare_type("Natural", &[], &[]);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let nat_ty = b.type_con(nat);
        let pred = b.binder(Mark::Many, "predecessor", nat_ty);
        let succ = b.declare_ctor(nat, "successor", &[pred], &[]);

        // Unit = free type { unit; }; Empty = type { };
        let unit_ty = b.declare_type_of("Unit", &[], &[], Some(Class::Many));
        let unit = b.declare_ctor(unit_ty, "unit", &[], &[]);
        let empty = b.declare_type("Empty", &[], &[]);

        // Bool = free type { yes; no; };
        let boolean = b.declare_type_of("Bool", &[], &[], Some(Class::Many));
        let yes = b.declare_ctor(boolean, "yes", &[], &[]);
        let no = b.declare_ctor(boolean, "no", &[], &[]);

        // Eq = type Eq(T: Type, left: T, right: T) { refl: Eq(T, left, left); };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let t_in_left = b.var(0);
        let left = b.erased("left", t_in_left);
        let t_in_right = b.var(1);
        let right = b.erased("right", t_in_right);
        let eq = b.declare_type("Equal", &[t, left], &[right]);
        let left_in_refl = b.var(0);
        let _ = b.declare_ctor(eq, "refl", &[], &[left_in_refl]);
        // Each branch of a `match` owes its `Equal` (`lang.md` 2.6), so it is
        // known before the first `match` below is built.
        b.signature
            .builtins_mut()
            .set(Known::PreludeEqual, Found::Type(eq));

        // The two claims `NaturalLessOrEqual` gives at closed numbers. The
        // prelude's `Unit` and `Empty` are claims (`lang.md` 1.3, rule 4);
        // the fixture's are not, so the order gives two of its own.
        // Holds = proposition type { holds; }; Fails = proposition type { };
        let holds = proposition(&mut b, "Holds");
        let _ = b.declare_ctor(holds, "holds", &[], &[]);
        let fails = proposition(&mut b, "Fails");

        // NaturalLessOrEqual = function (m: Natural, n: Natural) -> proposition Type {
        //     match m {
        //         zero { Holds }
        //         successor(p) { match n { zero { Fails } successor(q) { self(p, q) } } }
        //     }
        // };
        let m = b.erased("m", nat_ty);
        let n = b.erased("n", nat_ty);
        // One sort for the type, the local function and both motives, so
        // that they stand at one level.
        let claims = b.sort_of(SortClass::Prop);
        let le_ty = b.pi(&[m, n], claims);
        // The call on the predecessors, under [m, n, self, p, q].
        let itself = b.var(2);
        let p_in_step = b.var(1);
        let q_in_step = b.var(0);
        let step = b.app(itself, &[p_in_step, q_in_step]);
        // The `match` on `n`, under [m, n, self, p].
        let fails_ty = b.type_con(fails);
        let n_in_inner = b.var(2);
        let on_n = b.match_on(n_in_inner, nat, claims, &[(zero, fails_ty), (succ, step)]);
        let on_n = with_eq(&mut b, on_n, nat_ty);
        // The `match` on `m`, under [m, n, self].
        let holds_ty = b.type_con(holds);
        let m_in_outer = b.var(2);
        let on_m = b.match_on(m_in_outer, nat, claims, &[(zero, holds_ty), (succ, on_n)]);
        let on_m = with_eq(&mut b, on_m, nat_ty);
        let le_value = b.fix(
            "NaturalLessOrEqual",
            &[m, n],
            claims,
            on_m,
            Unfold::Transparent,
        );
        let le = b.define("NaturalLessOrEqual", le_ty, le_value);
        order.push(le);
        // A function to `proposition Type` is erased (`lang.md` 1.3, rule 3).
        erased.push(true);

        // NaturalLess = function (m: Natural, n: Natural) -> proposition Type {
        //     NaturalLessOrEqual(succ(m), n)
        // };
        let claims = b.sort_of(SortClass::Prop);
        let lt_ty = b.pi(&[m, n], claims);
        let succ_head = b.ctor(succ);
        let m_in_lt = b.var(1);
        let succ_m = b.app(succ_head, &[m_in_lt]);
        let n_in_lt = b.var(0);
        let le_head = b.global(le);
        let lt_body = b.app(le_head, &[succ_m, n_in_lt]);
        let lt_value = b.lam(&[m, n], lt_body);
        let lt = b.define("NaturalLess", lt_ty, lt_value);
        order.push(lt);
        // A function to `proposition Type` is erased (`lang.md` 1.3, rule 3).
        erased.push(true);

        // An order written as a type with constructors, for the rules of a
        // type with an index:
        // AtMost = type AtMost(m: Natural, n: Natural) {
        //     at_most_reflexive: AtMost(m, m);
        //     at_most_step(k: Natural, rest: AtMost(m, k)): AtMost(m, succ(k));
        // };
        let at_most = b.declare_type("AtMost", &[m], &[n]);
        let m_in_refl = b.var(0);
        let at_most_reflexive = b.declare_ctor(at_most, "at_most_reflexive", &[], &[m_in_refl]);
        let k = b.erased("k", nat_ty);
        // `rest` stands under [m, k].
        let at_most_head = b.type_con(at_most);
        let m_in_rest = b.var(1);
        let k_in_rest = b.var(0);
        let rest_ty = b.app(at_most_head, &[m_in_rest, k_in_rest]);
        let rest = b.erased("rest", rest_ty);
        // The result index stands under [m, k, rest].
        let succ_head = b.ctor(succ);
        let k_in_result = b.var(1);
        let succ_k = b.app(succ_head, &[k_in_result]);
        let _ = b.declare_ctor(at_most, "at_most_step", &[k, rest], &[succ_k]);

        // Lexicographic = type (
        //     A: Type, B: Type,
        //     less_a: function (small: A, big: A) -> ghost Type,
        //     less_b: function (small: B, big: B) -> ghost Type,
        //     small: tuple (free first: A, free second: B),
        //     big: tuple (free first: A, free second: B),
        // ) {
        //     lex_first(smaller: less_a(small.first, big.first));
        //     lex_second(same: Eq(A, small.first, big.first),
        //                smaller: less_b(small.second, big.second));
        // };
        let sort = b.sort();
        let a_param = b.erased("A", sort);
        let sort = b.sort();
        let b_param = b.erased("B", sort);
        let less_a = {
            let a_small = b.var(1);
            let small = b.erased("small", a_small);
            let a_big = b.var(2);
            let big = b.erased("big", a_big);
            let sort = b.sort_of(SortClass::Zero);
            let ty = b.pi(&[small, big], sort);
            b.erased("less_a", ty)
        };
        let less_b = {
            let b_small = b.var(1);
            let small = b.erased("small", b_small);
            let b_big = b.var(2);
            let big = b.erased("big", b_big);
            let sort = b.sort_of(SortClass::Zero);
            let ty = b.pi(&[small, big], sort);
            b.erased("less_b", ty)
        };
        // Under [A, B, less_a, less_b].
        let small_param = {
            let a = b.var(3);
            let first = b.binder(Mark::Many, "first", a);
            let b_ty = b.var(3);
            let second = b.binder(Mark::Many, "second", b_ty);
            let ty = b.tuple_ty(&[first, second]);
            b.erased("small", ty)
        };
        // Under [A, B, less_a, less_b, small].
        let big_param = {
            let a = b.var(4);
            let first = b.binder(Mark::Many, "first", a);
            let b_ty = b.var(4);
            let second = b.binder(Mark::Many, "second", b_ty);
            let ty = b.tuple_ty(&[first, second]);
            b.erased("big", ty)
        };
        let lex = b.declare_type(
            "Lexicographic",
            &[a_param, b_param, less_a, less_b, small_param, big_param],
            &[],
        );
        // Under [A, B, less_a, less_b, small, big].
        let first_smaller = {
            let less_a = b.var(3);
            let small = b.var(1);
            let small_first = b.proj(small, 0, "first");
            let big = b.var(0);
            let big_first = b.proj(big, 0, "first");
            let ty = b.app(less_a, &[small_first, big_first]);
            b.erased("smaller", ty)
        };
        let lex_first = b.declare_ctor(lex, "lex_first", &[first_smaller], &[]);
        let same = {
            let eq_head = b.type_con(eq);
            let a = b.var(5);
            let small = b.var(1);
            let small_first = b.proj(small, 0, "first");
            let big = b.var(0);
            let big_first = b.proj(big, 0, "first");
            let ty = b.app(eq_head, &[a, small_first, big_first]);
            b.erased("same", ty)
        };
        // Under [A, B, less_a, less_b, small, big, same].
        let second_smaller = {
            let less_b = b.var(3);
            let small = b.var(2);
            let small_second = b.proj(small, 1, "second");
            let big = b.var(1);
            let big_second = b.proj(big, 1, "second");
            let ty = b.app(less_b, &[small_second, big_second]);
            b.erased("smaller", ty)
        };
        let lex_second = b.declare_ctor(lex, "lex_second", &[same, second_smaller], &[]);

        // extern NoSize: function (T: Type) -> ghost Type;
        let sort = b.sort();
        let t = b.erased("T", sort);
        let sort = b.sort_of(SortClass::Zero);
        let no_size_ty = b.pi(&[t], sort);
        let no_size = b.declare("NoSize", no_size_ty);
        order.push(no_size);
        erased.push(false);

        // Token = linear type { };
        let token_type = b.declare_type_of("Token", &[], &[], Some(Class::One));
        let sort = b.sort_of(SortClass::One);
        let body = b.type_con(token_type);
        let token = b.declare_global(
            "Token",
            sort,
            Some(body),
            Unfold::Transparent,
            GlobalKind::Def,
        );
        order.push(token);
        erased.push(true);

        // extern Integer: function (sign: Sign, width: Width) -> free Type;
        // u64 = FixedInteger(.Unsigned, .Bits64);
        let u64 = b.integers();
        let integer = b
            .signature
            .builtins()
            .global(Known::FixedIntegersFixedInteger)
            .expect("`integers` sets `FixedInteger`");
        order.push(integer);
        // A function to `Type` is erased (`lang.md` 1.3, rule 3).
        erased.push(true);
        // A definition of a type is erased by its type (`lang.md` 1.2).
        order.push(u64);
        erased.push(true);

        // Cell = type (T: Type) { Uninitialized; Initialized(value: T); };
        let sort = b.sort();
        let t = b.erased("T", sort);
        let cell = b.declare_type("Content", &[t], &[]);
        let uninit = b.declare_ctor(cell, "Uninitialized", &[], &[]);
        let t_in_value = b.var(0);
        let value = b.erased("value", t_in_value);
        let init = b.declare_ctor(cell, "Initialized", &[value], &[]);

        // Acc = type Acc(T: Type, less: function (small: T, big: T) -> ghost Type,
        //     x: T) {
        //     acc(below: function (y: T, smaller: less(y, x)) -> Acc(T, less, y));
        // };
        let sort = b.sort();
        let t = b.erased("T", sort);
        // `less` stands under [T].
        let t_in_small = b.var(0);
        let small = b.erased("small", t_in_small);
        let t_in_big = b.var(1);
        let big = b.erased("big", t_in_big);
        let sort = b.sort_of(SortClass::Zero);
        let less_ty = b.pi(&[small, big], sort);
        let less = b.erased("less", less_ty);
        // `x` stands under [T, less].
        let t_in_x = b.var(1);
        let x = b.erased("x", t_in_x);
        let acc_type = b.declare_type("Acc", &[t, less, x], &[]);
        // `below` stands under [T, less, x].
        let t_in_y = b.var(2);
        let y = b.erased("y", t_in_y);
        // `smaller` stands under [T, less, x, y].
        let less_in_smaller = b.var(2);
        let y_in_smaller = b.var(0);
        let x_in_smaller = b.var(1);
        let smaller_ty = b.app(less_in_smaller, &[y_in_smaller, x_in_smaller]);
        let smaller = b.erased("smaller", smaller_ty);
        // The result stands under [T, less, x, y, smaller].
        let acc_head = b.type_con(acc_type);
        let t_in_result = b.var(4);
        let less_in_result = b.var(3);
        let y_in_result = b.var(1);
        let below_result = b.app(acc_head, &[t_in_result, less_in_result, y_in_result]);
        let below_ty = b.pi(&[y, smaller], below_result);
        let below = b.erased("below", below_ty);
        let acc = b.declare_ctor(acc_type, "accessible", &[below], &[]);

        let builtins = b.signature.builtins_mut();
        builtins.set(Known::PreludeNatural, Found::Type(nat));
        builtins.set(Known::PreludeNaturalZero, Found::Ctor(zero));
        builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(succ));
        builtins.set(Known::PreludeNaturalLessOrEqual, Found::Global(le));
        builtins.set(Known::PreludeNaturalLess, Found::Global(lt));
        builtins.set(Known::PreludeLexicographic, Found::Type(lex));
        builtins.set(
            Known::PreludeLexicographicLexicographicFirst,
            Found::Ctor(lex_first),
        );
        builtins.set(
            Known::PreludeLexicographicLexicographicSecond,
            Found::Ctor(lex_second),
        );
        builtins.set(Known::PreludeNoSize, Found::Global(no_size));
        builtins.set(Known::PreludeContentUninitialized, Found::Ctor(uninit));
        builtins.set(Known::PreludeContentInitialized, Found::Ctor(init));
        builtins.set(Known::PreludeAccessible, Found::Type(acc_type));
        builtins.set(Known::PreludeAccessibleAccessible, Found::Ctor(acc));
        builtins.set(Known::PreludeUnit, Found::Type(unit_ty));

        Fx {
            b,
            nat,
            zero,
            succ,
            unit,
            boolean,
            yes,
            no,
            empty,
            holds,
            fails,
            le,
            lt,
            at_most,
            at_most_reflexive,
            lex,
            lex_first,
            lex_second,
            no_size,
            token,
            u64,
            acc_type,
            acc,
            order,
            erased,
            pinned: Vec::new(),
        }
    }

    // ---- declarations ------------------------------------------------------

    /// Declares a definition with a body, runtime or erased as `erased` says.
    pub fn define(&mut self, name: &str, ty: TermId, body: TermId, erased: bool) -> GlobalId {
        self.declare(name, ty, Some(body), GlobalKind::Def, erased)
    }

    /// Declares a definition whose entry in the table of erased definitions
    /// is `erased` as it is, whatever the class of its type says: the answer
    /// of a checker that is wrong about it, or of one right in a way the
    /// class leaves open.
    pub fn define_as(&mut self, name: &str, ty: TermId, body: TermId, erased: bool) -> GlobalId {
        let id = self.define(name, ty, body, erased);
        self.pinned.push(id);
        id
    }

    /// Says the global is an action in the table of actions: its type takes
    /// or gives a value used once (rule 6 of `lang.md` 1.3).
    pub fn action(&mut self, id: GlobalId) {
        if self.b.signature.set_action(id).is_err() {
            panic!("the signature does not hold that global");
        }
    }

    /// Declares a global of any kind, in the order the kernel checks them.
    pub fn declare(
        &mut self,
        name: &str,
        ty: TermId,
        body: Option<TermId>,
        kind: GlobalKind,
        erased: bool,
    ) -> GlobalId {
        let id = self
            .b
            .declare_global(name, ty, body, Unfold::Transparent, kind);
        self.order.push(id);
        self.erased.push(erased);
        id
    }

    // ---- terms -------------------------------------------------------------

    /// The same node again, at `HERE`. The node is copied, so the term it
    /// stands for is the same, and only its place differs.
    pub fn here(&mut self, term: TermId) -> TermId {
        let Some(node) = self.b.store.term(term) else {
            panic!("the store does not hold that term");
        };
        self.b.add_at(node, Origin(HERE))
    }

    /// A local variable, by de Bruijn index.
    pub fn var(&mut self, ix: u32) -> TermId {
        self.b.var(ix)
    }

    /// `Type`, at a level of its own.
    pub fn sort(&mut self) -> TermId {
        self.b.sort()
    }

    /// `Type` at a level the test chose.
    pub fn sort_at(&mut self, level: LevelId) -> TermId {
        self.b.add(Term::Sort(level, SortClass::Any))
    }

    /// The type `Natural`.
    pub fn nat_ty(&mut self) -> TermId {
        self.b.type_con(self.nat)
    }

    /// The type `u64`.
    pub fn u64_ty(&mut self) -> TermId {
        self.b.global(self.u64)
    }

    /// A `u64` literal.
    pub fn u64_lit(&mut self, value: u64) -> TermId {
        self.b.u64_lit(value)
    }

    /// A closed `Natural` literal.
    pub fn lit(&mut self, value: u64) -> TermId {
        self.b.nat_lit(value)
    }

    /// A constructor with no argument.
    pub fn ctor(&mut self, ctor: CtorId) -> TermId {
        self.b.ctor(ctor)
    }

    /// A constructor applied to its type's parameters, then its fields.
    pub fn ctor_app(&mut self, ctor: CtorId, args: &[TermId]) -> TermId {
        let head = self.b.ctor(ctor);
        self.b.app(head, args)
    }

    /// A type former applied to its parameters and indices.
    pub fn type_app(&mut self, type_con: TypeConId, args: &[TermId]) -> TermId {
        let head = self.b.type_con(type_con);
        self.b.app(head, args)
    }

    /// A call of a global.
    pub fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
        let head = self.b.global(global);
        self.b.app(head, args)
    }

    /// `successor(term)`.
    pub fn succ_of(&mut self, term: TermId) -> TermId {
        self.ctor_app(self.succ, &[term])
    }

    /// `Equal(ty, a, b)`.
    pub fn eq_of(&mut self, ty: TermId, a: TermId, b: TermId) -> TermId {
        let Some(eq) = self.b.signature.builtins().type_con(Known::PreludeEqual) else {
            panic!("the fixture has Equal");
        };
        self.type_app(eq, &[ty, a, b])
    }

    /// `NaturalLessOrEqual(a, b)`.
    pub fn le_of(&mut self, a: TermId, b: TermId) -> TermId {
        self.call(self.le, &[a, b])
    }

    /// `AtMost(a, b)`.
    pub fn at_most_of(&mut self, a: TermId, b: TermId) -> TermId {
        self.type_app(self.at_most, &[a, b])
    }

    /// `NaturalLess(a, b)`.
    pub fn lt_of(&mut self, a: TermId, b: TermId) -> TermId {
        self.call(self.lt, &[a, b])
    }

    pub fn many(&mut self, name: &str, ty: TermId) -> Binder {
        self.b.written(Written::None, name, ty)
    }

    /// A binder whose type is written `linear T`: a copyable value used once.
    pub fn one(&mut self, name: &str, ty: TermId) -> Binder {
        self.b.written(Written::Once, name, ty)
    }

    /// A binder whose type is written `ghost T`: a ghost.
    pub fn erased(&mut self, name: &str, ty: TermId) -> Binder {
        self.b.erased(name, ty)
    }

    /// A binder with what a test chose written at the head of its type: `ghost`
    /// for `Mark::Erased`, `linear` for `Mark::One`, nothing for `Mark::Many`.
    pub fn marked(&mut self, mark: Mark, name: &str, ty: TermId) -> Binder {
        self.b.binder(mark, name, ty)
    }

    /// `name: ty = value; body` with `written` at the head of `ty`. The body
    /// stands under the binding.
    pub fn binding(
        &mut self,
        name: &str,
        written: Written,
        ty: TermId,
        value: TermId,
        body: TermId,
    ) -> TermId {
        let name = self.b.name(name);
        let id = self.b.store.add_let(LetData {
            name,
            ty,
            written,
            value,
            body,
        });
        self.b.add(Term::Let(id))
    }

    /// A `loop`: a `Fix` of kind `Loop`. It is applied to its first values
    /// where it is written, which the caller does.
    pub fn loop_fix(
        &mut self,
        name: &str,
        state: &[Binder],
        result: TermId,
        body: TermId,
        unfold: Unfold,
    ) -> TermId {
        self.b
            .fix_of_kind(name, FixKind::Loop, state, result, body, unfold)
    }

    /// A decided hole, with the hypotheses it read and its evidence.
    pub fn decided(
        &mut self,
        goal: TermId,
        hypotheses: &[TermId],
        evidence: Option<Evidence>,
    ) -> TermId {
        let hypotheses = self.b.store.add_terms(hypotheses);
        let certificate = evidence.map(|evidence| self.b.store.add_evidence(evidence));
        let id = self.b.store.add_decided(DecidedData {
            goal,
            hypotheses,
            certificate,
        });
        self.b.add(Term::Decided(id))
    }

    /// `evidence` for a hole of the closed `goal` that read `hypotheses`,
    /// each certificate in it with the problem the kernel reads where it is
    /// checked beside it, as the checker writes its own reading (`lang.md`
    /// 3.1). Write each certificate with [`unread`].
    pub fn read(&mut self, goal: TermId, hypotheses: &[TermId], evidence: Evidence) -> Evidence {
        read_with_checker(&mut self.b, goal, hypotheses, evidence)
    }

    /// The evidence of a hole of the closed `goal` that read `hypotheses`,
    /// refuted with `certificate`, with the problem the kernel reads.
    pub fn refuted(
        &mut self,
        goal: TermId,
        hypotheses: &[TermId],
        certificate: Certificate,
    ) -> Evidence {
        self.read(goal, hypotheses, unread(certificate))
    }

    /// A decided hole of `goal` refuted with `certificate`, with the problem
    /// the kernel reads (`Fx::refuted`).
    pub fn decided_refuted(
        &mut self,
        goal: TermId,
        hypotheses: &[TermId],
        certificate: Certificate,
    ) -> TermId {
        let evidence = self.refuted(goal, hypotheses, certificate);
        self.decided(goal, hypotheses, Some(evidence))
    }

    // ---- the answers of the checker ----------------------------------------

    /// The answers a checker that is right about this program gives, as far
    /// as the fixture can tell them: the erased entries as each global was
    /// declared, nothing that may not end, and no parameter marked positive.
    /// A test changes what its program needs. When it runs, an erased entry
    /// the test left as declared follows the class of the global's type
    /// (see `run`).
    pub fn info(&self) -> CheckInfo {
        let store = &self.b.store;
        let signature = &self.b.signature;
        let positive_params = (0..signature.type_con_count())
            .map(|index| {
                let params = signature
                    .type_con(TypeConId::new(index))
                    .map_or(0, |decl| store.telescope_len(decl.own_params));
                vec![false; params as usize]
            })
            .collect();
        let kind = |erased: &bool| match erased {
            true => lus_term::check::Kind::Erased,
            false => lus_term::check::Kind::Runs,
        };
        CheckInfo {
            erased: self.erased.iter().map(kind).collect(),
            may_not_end: vec![false; self.erased.len()],
            positive_params,
            ..CheckInfo::default()
        }
    }

    /// What the kernel says of the whole program, globals in the order they
    /// were declared.
    ///
    /// A definition whose type is of class `ghost` is erased, unless it may not
    /// end (`lang.md` 1.2, 2.8), and a right checker says so: an entry of
    /// the table the test left as the definition was declared follows that.
    /// An entry the test changed, or declared with `define_as`, stays as the
    /// test set it.
    pub fn run(&self, info: &CheckInfo) -> Result<(), Vec<Refusal>> {
        let mut settled = info.clone();
        let mut kernel = Kernel::new(&self.b.store, &self.b.signature, info);
        for (at, declared) in self.erased.iter().enumerate() {
            let Some(&id) = self.order.get(at) else {
                continue;
            };
            let Some(decl) = self.b.signature.global(id) else {
                continue;
            };
            let entry = id.index() as usize;
            let left_alone = info
                .erased
                .get(entry)
                .map(|kind| *kind == lus_term::check::Kind::Erased)
                == Some(*declared);
            let may_not_end = info.may_not_end.get(entry) == Some(&true);
            let pinned = self.pinned.contains(&id);
            if pinned || !left_alone || *declared || may_not_end || decl.lacks_body() {
                continue;
            }
            let by_type = eval(&mut kernel, &Env::new(), decl.ty)
                .and_then(|ty| erased_by_type(&mut kernel, &ty));
            if by_type == Ok(Some(true))
                && let Some(entry) = settled.erased.get_mut(entry)
            {
                *entry = lus_term::check::Kind::Erased;
            }
        }
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| self.b.text(name) == SOME_VALUE;
        // The definition named `main` is `main` (`lang.md` 4.2).
        let mains: Vec<GlobalId> = self
            .order
            .iter()
            .copied()
            .filter(|id| {
                let decl = self.b.signature.global(*id);
                decl.is_some_and(|decl| self.b.text(decl.name) == "main")
            })
            .collect();
        crate::answers::with_decreasing(
            &self.b.store,
            &self.b.signature,
            &mut settled,
            &self.order,
        );
        check_program(
            &self.b.store,
            &self.b.signature,
            &settled,
            &self.order,
            &some_value,
            &mains,
        )
    }

    /// The program with the answers a test gives, and the global the rule is
    /// broken in.
    pub fn case(self, info: CheckInfo, global: GlobalId) -> Case {
        Case {
            fx: self,
            info,
            global,
        }
    }
}

/// A program a test built, the answers it gives with it, and the global that
/// breaks the rule when one does.
pub struct Case {
    /// The program.
    pub fx: Fx,
    /// The answers of the checker, filled by hand.
    pub info: CheckInfo,
    /// The global the rule is broken in.
    pub global: GlobalId,
}

impl Case {
    /// The kernel refuses the program at `HERE` in the case's global, for
    /// that reason.
    pub fn refused(&self, why: Why) {
        let expected = Refusal {
            origin: Origin(HERE),
            global: self.global,
            why,
            error: None,
        };
        // The error the writer is shown is what the refusal says; these
        // tests read where and why the kernel stopped.
        let bare = |refusals: Vec<Refusal>| -> Vec<Refusal> {
            refusals
                .into_iter()
                .map(|refusal| Refusal {
                    error: None,
                    ..refusal
                })
                .collect()
        };
        match self.fx.run(&self.info).map_err(bare) {
            Ok(()) => panic!("the kernel said yes, and should refuse with {expected:?}"),
            Err(refusals) => assert!(
                refusals.contains(&expected),
                "the kernel should refuse with {expected:?}, and said {refusals:?}"
            ),
        }
    }

    /// The kernel says yes.
    pub fn accepted(&self) {
        assert_eq!(self.fx.run(&self.info), Ok(()));
    }

    /// The kernel refuses the case's global for that reason, at whatever
    /// place.
    pub fn refused_for(&self, why: Why) {
        match self.fx.run(&self.info) {
            Ok(()) => panic!("the kernel said yes, and should refuse with {why:?}"),
            Err(refusals) => assert!(
                refusals
                    .iter()
                    .any(|refusal| refusal.global == self.global && refusal.why == why),
                "the kernel should refuse with {why:?}, and said {refusals:?}"
            ),
        }
    }
}

/// A `proposition type` of that name, with no parameter, no index and no
/// constructor yet: a claim (`lang.md` 1.3, rule 4).
fn proposition(b: &mut Builder, name: &str) -> TypeConId {
    let name = b.name(name);
    let params = b.telescope(&[]);
    let indices = b.telescope(&[]);
    let level = b.level();
    b.signature.add_type_con(TypeConDecl {
        tags: Vec::new(),
        name,
        own_params: params,
        own_indices: indices,
        own_level: level,
        class: Some(Class::Zero),
        claim: true,
        ctors: Vec::new(),
        tagged: None,
    })
}

// ---- a count that runs -----------------------------------------------------

/// `Count = free type { stop; more(rest: Count) }`, a count that runs.
pub struct Count {
    pub ty: lus_term::ids::TypeConId,
    pub stop: lus_term::ids::CtorId,
    pub more: lus_term::ids::CtorId,
}

pub fn count(fx: &mut Fx) -> Count {
    let ty =
        fx.b.declare_type_of("Count", &[], &[], Some(lus_term::ids::Class::Many));
    let stop = fx.b.declare_ctor(ty, "stop", &[], &[]);
    let head = fx.b.type_con(ty);
    let rest = fx.many("rest", head);
    let more = fx.b.declare_ctor(ty, "more", &[rest], &[]);
    Count { ty, stop, more }
}

/// The hypotheses of a `match` on the `Count` at index `at` where it
/// stands: `Equal(Count, n, stop)` for the first branch and `Equal(Count, n,
/// more(k))` for the second.
pub fn count_hypotheses(fx: &mut Fx, count: &Count, matched: TermId, at: u32) -> TermId {
    let (ty, n_here, taken) = (fx.b.type_con(count.ty), fx.var(at), fx.ctor(count.stop));
    let own = fx.eq_of(ty, n_here, taken);
    let own = fx.erased("same", own);
    let matched = fx.b.with_hypotheses(matched, 0, &[own]);
    let (ty, n_here, k) = (fx.b.type_con(count.ty), fx.var(at + 1), fx.var(0));
    let taken = fx.ctor_app(count.more, &[k]);
    let own = fx.eq_of(ty, n_here, taken);
    let own = fx.erased("same", own);
    fx.b.with_hypotheses(matched, 1, &[own])
}

// ---- the hypothesis of a branch --------------------------------------------

/// The same `match` with every branch given its hypothesis, the `Equal` between
/// the scrutinee and what the branch takes it apart into (`lang.md` 2.6):
/// `Equal(T, e, c(params, fields))`, or the tuple of the fields for the branch
/// of a tuple. `scrutinee_ty` is `T`, the type of the scrutinee where the
/// `match` stands, a type former applied to its arguments or bare. Each body
/// was written under the fields alone and is read again under the
/// hypothesis too. Every term keeps its place.
pub fn with_eq(b: &mut Builder, term: TermId, scrutinee_ty: TermId) -> TermId {
    let Some(Term::Match(id)) = b.store.term(term) else {
        panic!("with_eq takes a match");
    };
    let Some(data) = b.store.match_data(id) else {
        panic!("the store does not hold that match");
    };
    let Some(eq) = b.signature.builtins().type_con(Known::PreludeEqual) else {
        panic!("with_eq needs Equal");
    };
    let origin = b.store.origin(term).unwrap_or(Origin::CHECKER);
    let (head, args) = match b.store.term(scrutinee_ty) {
        Some(Term::App(head, args)) => (head, b.store.terms(args).to_vec()),
        _ => (scrutinee_ty, Vec::new()),
    };
    let params = match b.store.term(head) {
        Some(Term::TypeCon(type_con, ..)) => b
            .signature
            .type_con(type_con)
            .map_or(0, |decl| b.store.telescope_len(decl.own_params)),
        _ => 0,
    };
    let params: Vec<TermId> = args.into_iter().take(params as usize).collect();
    let mut branches = b.store.branches(data.branches).to_vec();
    for branch in &mut branches {
        let fields = match branch.ctor {
            Some(ctor) => b
                .signature
                .ctor(ctor)
                .map_or(0, |decl| b.store.telescope_len(decl.own_fields)),
            None => b.store.names(branch.names).len() as u32,
        };
        let ty = shift(b, scrutinee_ty, fields);
        let left = shift(b, data.scrutinee, fields);
        let vars: Vec<TermId> = (0..fields).rev().map(|ix| b.var(ix)).collect();
        let right = match branch.ctor {
            Some(ctor) => {
                let mut list: Vec<TermId> = params
                    .iter()
                    .map(|&param| shift(b, param, fields))
                    .collect();
                list.extend(vars);
                let head = b.ctor(ctor);
                if list.is_empty() {
                    head
                } else {
                    b.app(head, &list)
                }
            }
            None => b.tuple(ty, &vars),
        };
        let eq_head = b.type_con(eq);
        let same = b.app(eq_head, &[ty, left, right]);
        let binder = b.erased("same", same);
        branch.hypotheses = b.telescope(&[binder]);
        branch.body = shift(b, branch.body, 1);
    }
    let branches = b.store.add_branches(&branches);
    let made = b.store.add_match(MatchData { branches, ..data });
    let term = b.add_at(Term::Match(made), origin);
    traced(b, term, scrutinee_ty)
}

/// The same `match` with the traces the checker writes (`lang.md` 2.6): one
/// for each branch, and the run of the constructors it omits, found by the
/// core's index unification against `scrutinee_ty`, the type of the
/// scrutinee where the `match` stands. A trace names equations by number,
/// so the type is read under any context deep enough for it.
pub fn traced(b: &mut Builder, term: TermId, scrutinee_ty: TermId) -> TermId {
    const DEPTH: u32 = 64;
    let Some(Term::Match(id)) = b.store.term(term) else {
        panic!("traced takes a match");
    };
    let Some(data) = b.store.match_data(id) else {
        panic!("the store does not hold that match");
    };
    let origin = b.store.origin(term).unwrap_or(Origin::CHECKER);
    let mut branches = b.store.branches(data.branches).to_vec();
    let taken: Vec<CtorId> = branches.iter().filter_map(|branch| branch.ctor).collect();
    let region = lus_core::region::Region::new();
    let mut cx = b.take_cx(&region);
    let env = (0..DEPTH).fold(lus_core::value::Env::empty(), |env, level| {
        env.push(
            &region,
            lus_core::value::Value::var(lus_term::ids::Lvl(level)),
        )
    });
    let found = lus_core::eval::eval(&cx, &env, scrutinee_ty).and_then(|ty| {
        lus_core::index_unify::traces_at(&mut cx, lus_term::ids::Lvl(DEPTH), &ty, &taken)
    });
    b.store = std::mem::take(cx.store_mut());
    b.signature = std::mem::take(cx.signature_mut());
    let (traces, omitted) = found.unwrap_or_else(|error| panic!("no traces: {error}"));
    let mut traces = traces.into_iter();
    for branch in branches.iter_mut().filter(|branch| branch.ctor.is_some()) {
        if let Some(trace) = traces.next() {
            branch.trace = trace;
        }
    }
    let branches = b.store.add_branches(&branches);
    let made = b.store.add_match(MatchData {
        branches,
        omitted,
        ..data
    });
    b.add_at(Term::Match(made), origin)
}

/// `term` read under `by` more binders, bound inside every binder it was
/// written under: each variable free in it moves out by `by`. Every node
/// keeps its place.
pub fn shift(b: &mut Builder, term: TermId, by: u32) -> TermId {
    shift_from(b, term, by, 0)
}

/// [`shift`] of the variables at `cutoff` and above, the ones free in `term`
/// once `cutoff` binders of its own are passed.
fn shift_from(b: &mut Builder, term: TermId, by: u32, cutoff: u32) -> TermId {
    let Some(node) = b.store.term(term) else {
        panic!("the store does not hold that term");
    };
    let origin = b.store.origin(term).unwrap_or(Origin::CHECKER);
    let made = match node {
        Term::Var(ix) if ix.0 >= cutoff => Term::Var(Ix(ix.0 + by)),
        Term::Form(id) => {
            let Some(form) = b.store.form(id) else {
                panic!("the store does not hold that form");
            };
            let form = match form {
                Form::Bytes(_)
                | Form::Frozen(_)
                | Form::ConstantRef(_)
                | Form::ConstantFrozen(_) => return term,
                Form::Cell(ty) => Form::Cell(shift_from(b, ty, by, cutoff)),
                Form::Frame(at) => Form::Frame(shift_from(b, at, by, cutoff)),
                Form::ValueRef(ty, value) => Form::ValueRef(
                    shift_from(b, ty, by, cutoff),
                    shift_from(b, value, by, cutoff),
                ),
                Form::ValueFrozen(ty, value) => Form::ValueFrozen(
                    shift_from(b, ty, by, cutoff),
                    shift_from(b, value, by, cutoff),
                ),
                Form::End(frame, access) => Form::End(
                    shift_from(b, frame, by, cutoff),
                    shift_from(b, access, by, cutoff),
                ),
                Form::Field(at, field, name) => {
                    Form::Field(shift_from(b, at, by, cutoff), field, name)
                }
                Form::Arm(at, ctor, field) => {
                    Form::Arm(shift_from(b, at, by, cutoff), ctor, field)
                }
                Form::Cut(access) => Form::Cut(shift_from(b, access, by, cutoff)),
                Form::Begin(at, access, ctor) => Form::Begin(
                    shift_from(b, at, by, cutoff),
                    shift_from(b, access, by, cutoff),
                    ctor,
                ),
                Form::View(place, access) => Form::View(
                    shift_from(b, place, by, cutoff),
                    shift_from(b, access, by, cutoff),
                ),
                Form::Outer(place, field, proof) => Form::Outer(
                    shift_from(b, place, by, cutoff),
                    shift_from(b, field, by, cutoff),
                    shift_from(b, proof, by, cutoff),
                ),
                Form::Empty(access, parts) => {
                    let access = shift_from(b, access, by, cutoff);
                    Form::Empty(access, shift_list(b, parts, by, cutoff))
                }
                Form::Mend(content, parts) => {
                    let content = shift_from(b, content, by, cutoff);
                    Form::Mend(content, shift_list(b, parts, by, cutoff))
                }
                Form::At(place, values) => {
                    let place = shift_from(b, place, by, cutoff);
                    Form::At(place, shift_list(b, values, by, cutoff))
                }
                Form::Sized(list, proof) => Form::Sized(
                    shift_from(b, list, by, cutoff),
                    shift_from(b, proof, by, cutoff),
                ),
            };
            Term::Form(b.store.add_form(form))
        }
        Term::Var(_)
        | Term::Global(..)
        | Term::TypeCon(..)
        | Term::Ctor(..)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_)
        // A decided hole is closed.
        | Term::Decided(_) => return term,
        Term::Pi(telescope, body, class) => {
            let (telescope, len) = shift_telescope(b, telescope, by, cutoff);
            Term::Pi(telescope, shift_from(b, body, by, cutoff + len), class)
        }
        Term::Lam(telescope, body) => {
            let (telescope, len) = shift_telescope(b, telescope, by, cutoff);
            Term::Lam(telescope, shift_from(b, body, by, cutoff + len))
        }
        Term::TupleTy(telescope, class) => {
            Term::TupleTy(shift_telescope(b, telescope, by, cutoff).0, class)
        }
        Term::App(head, args) => {
            let head = shift_from(b, head, by, cutoff);
            let args = shift_list(b, args, by, cutoff);
            Term::App(head, args)
        }
        Term::Tuple(ty, fields) => {
            let ty = shift_from(b, ty, by, cutoff);
            Term::Tuple(ty, shift_list(b, fields, by, cutoff))
        }
        Term::Proj(base, field, name) => Term::Proj(shift_from(b, base, by, cutoff), field, name),
        Term::Let(id) => {
            let Some(mut data) = b.store.let_data(id) else {
                panic!("the store does not hold that let");
            };
            data.ty = shift_from(b, data.ty, by, cutoff);
            data.value = shift_from(b, data.value, by, cutoff);
            data.body = shift_from(b, data.body, by, cutoff + 1);
            Term::Let(b.store.add_let(data))
        }
        Term::Match(id) => {
            let Some(mut data) = b.store.match_data(id) else {
                panic!("the store does not hold that match");
            };
            data.scrutinee = shift_from(b, data.scrutinee, by, cutoff);
            data.motive = shift_from(b, data.motive, by, cutoff + 1);
            let mut branches = b.store.branches(data.branches).to_vec();
            for branch in &mut branches {
                let fields = match branch.ctor {
                    Some(ctor) => b
                        .signature
                        .ctor(ctor)
                        .map_or(0, |decl| b.store.telescope_len(decl.own_fields)),
                    None => b.store.names(branch.names).len() as u32,
                };
                let (hypotheses, len) =
                    shift_telescope(b, branch.hypotheses, by, cutoff + fields);
                branch.hypotheses = hypotheses;
                branch.body = shift_from(b, branch.body, by, cutoff + fields + len);
            }
            data.branches = b.store.add_branches(&branches);
            data.default = data
                .default
                .map(|default| shift_from(b, default, by, cutoff));
            if let Some(place) = &mut data.place {
                place.at = shift_from(b, place.at, by, cutoff);
                place.access = shift_from(b, place.access, by, cutoff);
            }
            Term::Match(b.store.add_match(data))
        }
        Term::Fix(id) => {
            let Some(mut data) = b.store.fix_data(id) else {
                panic!("the store does not hold that local function");
            };
            let (telescope, len) = shift_telescope(b, data.telescope, by, cutoff);
            data.telescope = telescope;
            data.result = shift_from(b, data.result, by, cutoff + len);
            data.body = shift_from(b, data.body, by, cutoff + len + 1);
            Term::Fix(b.store.add_fix(data))
        }
        _ => panic!("no fixture shifts an array, a list or a constant yet"),
    };
    b.add_at(made, origin)
}

fn shift_list(b: &mut Builder, list: Range<TermId>, by: u32, cutoff: u32) -> Range<TermId> {
    let terms = b.store.terms(list).to_vec();
    let terms: Vec<TermId> = terms
        .into_iter()
        .map(|term| shift_from(b, term, by, cutoff))
        .collect();
    b.store.add_terms(&terms)
}

/// A telescope shifted, each binder under the ones before it, and its
/// length.
fn shift_telescope(
    b: &mut Builder,
    telescope: TelescopeId,
    by: u32,
    cutoff: u32,
) -> (TelescopeId, u32) {
    let Some(list) = b.store.telescope(telescope) else {
        panic!("the store does not hold that telescope");
    };
    let mut list = list.to_vec();
    for (at, binder) in (0u32..).zip(list.iter_mut()) {
        binder.ty = shift_from(b, binder.ty, by, cutoff + at);
        if let lus_term::term::Default::Given(default) = &mut binder.default {
            *default = shift_from(b, *default, by, cutoff + at);
        }
    }
    let len = list.len() as u32;
    (b.store.add_telescope(&list), len)
}

impl Fx {
    /// [`traced`] on the fixture's program.
    pub fn traced(&mut self, term: TermId, scrutinee_ty: TermId) -> TermId {
        traced(&mut self.b, term, scrutinee_ty)
    }

    /// [`with_eq`] on the fixture's program.
    pub fn with_eq(&mut self, term: TermId, scrutinee_ty: TermId) -> TermId {
        with_eq(&mut self.b, term, scrutinee_ty)
    }
}
