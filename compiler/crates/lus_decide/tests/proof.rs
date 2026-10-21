//! What the closure's table stands for, and whether the terms it hands back
//! have the types of their goals (`lang.md` 3.2).
//!
//! Everything here is written against the pieces of `prelude.lus` a decided
//! equality needs: `Eq` with `refl`, `sym`, `trans` and `cong`, with the
//! parameter lists the library writes. The lemmas are declared by their types
//! alone, since only their types are read here.
//!
//! Every proof term is checked the same way: its type is read with `type_of`
//! and compared with `Eq(T, a, b)` by conversion.

use lus_core::check::typing::{Locals, type_of};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{CtorId, GlobalId, Lvl, Mark, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::signature::Builtins;
use lus_core::term::{DecidedData, Range, Term};
use lus_core::testing::Builder;
use lus_core::value::Value;
use lus_decide::closure::{Closure, Node, Reason, Shape};
use lus_decide::proof::{Reasons, Terms, curry, proof};

// ---- the library the tests are written against -------------------------------

/// Where the locals of the fixture stand. Each one is a de Bruijn level.
mod local {
    /// `a: Nat`.
    pub const A: u32 = 0;
    /// `b: Nat`.
    pub const B: u32 = 1;
    /// `c: Nat`.
    pub const C: u32 = 2;
    /// `d: Nat`.
    pub const D: u32 = 3;
    /// `hab: Eq(Nat, a, b)`.
    pub const HAB: u32 = 4;
    /// `hbc: Eq(Nat, b, c)`.
    pub const HBC: u32 = 5;
    /// `hac: Eq(Nat, a, c)`.
    pub const HAC: u32 = 6;
    /// `hbd: Eq(Nat, b, d)`.
    pub const HBD: u32 = 7;
    /// `hcd: Eq(Nat, c, d)`.
    pub const HCD: u32 = 8;
    /// `haf: Eq(Nat, a, f(zero))`.
    pub const HAF: u32 = 9;
    /// `hfd: Eq(Nat, f(succ(zero)), d)`.
    pub const HFD: u32 = 10;
    /// `p: Below(a)`, the argument of `pick` that its first one is under.
    pub const P: u32 = 11;
    /// `q: Below(b)`.
    pub const Q: u32 = 12;
    /// `r: Below(c)`.
    pub const R: u32 = 13;
    /// `hff: Eq(function (n: Nat) -> Nat, f, f2)`, an equality between two
    /// functions.
    pub const HFF: u32 = 14;
    /// `hcb: Eq(Nat, c, b)`, which is `hbc` written the other way round.
    pub const HCB: u32 = 15;
    /// How many locals there are.
    pub const COUNT: u32 = 16;
}

/// Which hypothesis each reason stands for.
mod why {
    use lus_decide::closure::Reason;

    /// `a = b`.
    pub const AB: Reason = Reason::Hypothesis(0);
    /// `b = c`.
    pub const BC: Reason = Reason::Hypothesis(1);
    /// `a = c`.
    pub const AC: Reason = Reason::Hypothesis(2);
    /// `b = d`.
    pub const BD: Reason = Reason::Hypothesis(3);
    /// `c = d`.
    pub const CD: Reason = Reason::Hypothesis(4);
    /// `a = f(zero)`.
    pub const AF: Reason = Reason::Hypothesis(5);
    /// `f(succ(zero)) = d`.
    pub const FD: Reason = Reason::Hypothesis(6);
    /// `f = f2`.
    pub const FF: Reason = Reason::Hypothesis(7);
    /// `c = b`.
    pub const CB: Reason = Reason::Hypothesis(8);
    /// What decided arithmetic proved: `f(zero) = f(succ(zero))`.
    pub const ARITHMETIC: Reason = Reason::Arithmetic(0);
}

/// The declarations, the scope and the context every test runs in.
struct Fixture {
    cx: Cx,
    levels: LevelGraph,
    locals: Locals,
    nat: TermId,
    eq: TypeConId,
    f: GlobalId,
    f2: GlobalId,
    g: GlobalId,
    pick: GlobalId,
    hold: GlobalId,
    vec_of: CtorId,
    succ: CtorId,
    zero: CtorId,
    reasons: Reasons,
}

impl Fixture {
    fn new() -> Fixture {
        let mut b = Builder::new();

        // Nat = type Nat { zero; succ(* pred: Nat); };
        let nat_con = b.declare_type("Nat", &[], &[]);
        let nat = b.type_con(nat_con);
        let zero = b.declare_ctor(nat_con, "zero", &[], &[]);
        let pred = b.binder(Mark::Many, "pred", nat);
        let succ = b.declare_ctor(nat_con, "succ", &[pred], &[]);

        // Eq = type Eq(T: Type, left: T, right: T) { refl: Eq(T, left, left); };
        // `right` is the one parameter a constructor does not give back, so it
        // is the index of the type.
        let sort = b.sort();
        let t_param = b.erased("T", sort);
        let under_t = b.var(0);
        let left_param = b.binder(Mark::Many, "left", under_t);
        let under_left = b.var(1);
        let right_index = b.binder(Mark::Many, "right", under_left);
        let eq = b.declare_type("Eq", &[t_param, left_param], &[right_index]);
        let left_again = b.var(0);
        b.declare_ctor(eq, "refl", &[], &[left_again]);

        let sym = declare_sym(&mut b, eq);
        let trans = declare_trans(&mut b, eq);
        let cong = declare_cong(&mut b, eq);

        // f, f2: function (n: Nat) -> Nat; g: function (a: Nat, b: Nat) -> Nat;
        let n = b.binder(Mark::Many, "n", nat);
        let one_to_one = b.pi(&[n], nat);
        let f = b.declare("f", one_to_one);
        let f2 = b.declare("f2", one_to_one);
        let first = b.binder(Mark::Many, "a", nat);
        let second = b.binder(Mark::Many, "b", nat);
        let ty = b.pi(&[first, second], nat);
        let g = b.declare("g", ty);

        // Below = type Below(n: Nat) { below; };
        let n = b.binder(Mark::Many, "n", nat);
        let below = b.declare_type("Below", &[n], &[]);
        b.declare_ctor(below, "below", &[], &[]);

        // pick: function (n: Nat, below: Below(n)) -> Nat;
        // Nothing may be proved by congruence at `n`: the type of `below`
        // mentions it (`lang.md` 3.2).
        let n = b.binder(Mark::Many, "n", nat);
        let under_n = b.var(0);
        let head = b.type_con(below);
        let below_of_n = b.app(head, &[under_n]);
        let proof_of = b.binder(Mark::Erased, "below", below_of_n);
        let ty = b.pi(&[n, proof_of], nat);
        let pick = b.declare("pick", ty);

        // hold: function (acc: Nat, n: Nat, below: Below(n)) -> Nat;
        // Nothing depends on `acc` and on `below`, and `n` is between them, so
        // it is the head that shows a free position after a dependent one.
        let acc = b.binder(Mark::Many, "acc", nat);
        let n = b.binder(Mark::Many, "n", nat);
        let under_n = b.var(0);
        let head = b.type_con(below);
        let below_of_n = b.app(head, &[under_n]);
        let proof_of = b.binder(Mark::Erased, "below", below_of_n);
        let ty = b.pi(&[acc, n, proof_of], nat);
        let hold = b.declare("hold", ty);

        // Vec = type Vec(T: Type, n: Nat) { vec(item: T, len: Nat, fits: Below(len)); };
        let sort = b.sort();
        let t_param = b.erased("T", sort);
        let n_param = b.binder(Mark::Many, "n", nat);
        let vector = b.declare_type("Vec", &[t_param, n_param], &[]);
        let under_params = b.var(1);
        let item = b.binder(Mark::Many, "item", under_params);
        let len = b.binder(Mark::Many, "len", nat);
        let under_len = b.var(0);
        let head = b.type_con(below);
        let below_of_len = b.app(head, &[under_len]);
        let fits = b.binder(Mark::Erased, "fits", below_of_len);
        let vec_of = b.declare_ctor(vector, "vec", &[item, len, fits], &[]);

        let library = Library {
            eq,
            nat,
            below,
            f,
            f2,
            one_to_one,
            zero,
            succ,
        };
        let types = local_types(&mut b, &library);
        let decided = arithmetic_goal(&mut b, eq, nat, f, zero, succ);

        {
            let builtins = b.signature.builtins_mut();
            builtins.nat = Some(nat_con);
            builtins.zero = Some(zero);
            builtins.succ = Some(succ);
            builtins.eq = Some(eq);
            builtins.sym = Some(sym);
            builtins.trans = Some(trans);
            builtins.cong = Some(cong);
        }

        let levels = b.level_graph();
        let cx = b.take_cx();
        let mut locals = Locals::new();
        for ty in types {
            let value = eval(&cx, locals.env(), ty).expect("the type of a local");
            locals.push_bound(value);
        }
        let depth = locals.depth();
        assert_eq!(depth, Lvl(local::COUNT));

        let mut fixture = Fixture {
            cx,
            levels,
            locals,
            nat,
            eq,
            f,
            f2,
            g,
            pick,
            hold,
            vec_of,
            succ,
            zero,
            reasons: Reasons::new(),
        };
        let hypotheses = [
            local::HAB,
            local::HBC,
            local::HAC,
            local::HBD,
            local::HCD,
            local::HAF,
            local::HFD,
            local::HFF,
            local::HCB,
        ];
        fixture.reasons.hypotheses = hypotheses.iter().map(|&at| fixture.var(at)).collect();
        fixture.reasons.arithmetic = vec![decided];
        fixture
    }

    fn depth(&self) -> Lvl {
        self.locals.depth()
    }

    fn add(&mut self, term: Term) -> TermId {
        self.cx.store_mut().add(term, Origin::CHECKER)
    }

    /// A call with every argument (`lang.md` 2.3).
    fn app(&mut self, head: Term, args: &[TermId]) -> TermId {
        let head = self.add(head);
        let range = self.cx.store_mut().add_terms(args);
        self.add(Term::App(head, range))
    }

    /// The term of a local, where the scope of the fixture stands.
    fn var(&mut self, level: u32) -> TermId {
        let ix = Lvl(level).to_index(self.depth()).expect("a local in scope");
        self.add(Term::Var(ix))
    }

    /// The value of a term of the scope of the fixture.
    fn value(&mut self, term: TermId) -> Value {
        eval(&self.cx, self.locals.env(), term).expect("a value")
    }

    /// The value of a local.
    fn local(&self, level: u32) -> Value {
        Value::var(Lvl(level))
    }

    /// `Eq(T, a, b)` as a term.
    fn eq_type(&mut self, ty: TermId, a: TermId, b: TermId) -> TermId {
        self.app(Term::TypeCon(self.eq), &[ty, a, b])
    }

    /// `f(x)`.
    fn f_of(&mut self, x: TermId) -> TermId {
        self.app(Term::Global(self.f), &[x])
    }

    /// `g(x, y)`.
    fn g_of(&mut self, x: TermId, y: TermId) -> TermId {
        self.app(Term::Global(self.g), &[x, y])
    }

    /// `hold(acc, n, below)` over three locals.
    fn hold_of(&mut self, acc: u32, n: u32, below: u32) -> TermId {
        let (acc, n, below) = (self.var(acc), self.var(n), self.var(below));
        self.app(Term::Global(self.hold), &[acc, n, below])
    }

    /// `f(n)` for a closed number, written out as `succ` over `zero`.
    fn f_of_number(&mut self, value: u32) -> TermId {
        let mut number = self.add(Term::Ctor(self.zero));
        for _ in 0..value {
            number = self.app(Term::Ctor(self.succ), &[number]);
        }
        self.f_of(number)
    }

    /// What decided arithmetic would hand the closure for two closed terms: a
    /// decided term whose goal is the equation itself (`lang.md` 3.1).
    fn decide(&mut self, terms: &Terms, left: Node, right: Node) -> Reason {
        let (Some(from), Some(to), Some(ty)) =
            (terms.term(left), terms.term(right), terms.ty(left))
        else {
            panic!("a node of the table has no term");
        };
        let goal = self.eq_type(ty, from, to);
        let term = self.decided(goal);
        let at = u32::try_from(self.reasons.arithmetic.len()).unwrap_or(0);
        self.reasons.arithmetic.push(term);
        Reason::Arithmetic(at)
    }

    /// A hole the checker decided, with the goal it proves.
    fn decided(&mut self, goal: TermId) -> TermId {
        let id = self.cx.store_mut().add_decided(DecidedData {
            goal,
            hypotheses: Range::empty(),
            certificate: None,
        });
        self.add(Term::Decided(id))
    }

    fn curry(&mut self, closure: &mut Closure, terms: &mut Terms, value: &Value) -> Node {
        let depth = self.depth();
        curry(
            &mut self.cx,
            &mut self.levels,
            &mut self.locals,
            closure,
            terms,
            value,
            depth,
        )
        .expect("the value goes into the table")
    }

    /// The node of a term of the scope.
    fn node(&mut self, closure: &mut Closure, terms: &mut Terms, term: TermId) -> Node {
        let value = self.value(term);
        self.curry(closure, terms, &value)
    }

    fn proof(
        &mut self,
        closure: &mut Closure,
        terms: &Terms,
        from: Node,
        to: Node,
    ) -> Result<Option<TermId>, CoreError> {
        let depth = self.depth();
        let reasons = std::mem::take(&mut self.reasons);
        let made = proof(&mut self.cx, closure, terms, &reasons, from, to, depth);
        self.reasons = reasons;
        made
    }

    /// Reads the type of a term and compares it with the goal it is meant to
    /// prove.
    fn has_type(&mut self, term: TermId, goal: TermId) {
        let found = type_of(&mut self.cx, &mut self.levels, &mut self.locals, term)
            .expect("the term has a type");
        let wanted = self.value(goal);
        let at = ConvAt {
            depth: self.depth(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let answer = convert(
            &mut self.cx,
            &mut self.levels,
            at,
            &found,
            &wanted,
            &mut NoSolving,
        )
        .expect("the two types are compared");
        assert!(
            answer.is_equal(),
            "the term does not have the type of its goal: {answer:?}"
        );
    }

    /// The proof of two nodes being equal, checked against `Eq(Nat, a, b)`.
    fn proved(&mut self, closure: &mut Closure, terms: &Terms, from: Node, to: Node) -> TermId {
        let term = self
            .proof(closure, terms, from, to)
            .expect("the proof is built")
            .expect("the two nodes are equal");
        let (Some(start), Some(end), Some(ty)) = (terms.term(from), terms.term(to), terms.ty(from))
        else {
            panic!("a node of the table has no term");
        };
        let goal = self.eq_type(ty, start, end);
        self.has_type(term, goal);
        term
    }
}

/// `sym = function (T: Type, a: T, b: T, eq: Eq(T, a, b)) -> Eq(T, b, a);`
fn declare_sym(b: &mut Builder, eq: TypeConId) -> GlobalId {
    let sort = b.sort();
    let t = b.erased("T", sort);
    let under_t = b.var(0);
    let a = b.binder(Mark::Many, "a", under_t);
    let under_a = b.var(1);
    let second = b.binder(Mark::Many, "b", under_a);
    let (ty, left, right) = (b.var(2), b.var(1), b.var(0));
    let head = b.type_con(eq);
    let equation = b.app(head, &[ty, left, right]);
    let hypothesis = b.erased("eq", equation);
    let (ty, left, right) = (b.var(3), b.var(1), b.var(2));
    let head = b.type_con(eq);
    let result = b.app(head, &[ty, left, right]);
    let ty = b.pi(&[t, a, second, hypothesis], result);
    b.declare("sym", ty)
}

/// `trans = function (T: Type, a: T, b: T, c: T, ab: Eq(T, a, b), bc: Eq(T, b, c)) -> Eq(T, a, c);`
fn declare_trans(b: &mut Builder, eq: TypeConId) -> GlobalId {
    let sort = b.sort();
    let t = b.erased("T", sort);
    let under_t = b.var(0);
    let a = b.binder(Mark::Many, "a", under_t);
    let under_a = b.var(1);
    let second = b.binder(Mark::Many, "b", under_a);
    let under_b = b.var(2);
    let third = b.binder(Mark::Many, "c", under_b);
    let (ty, left, right) = (b.var(3), b.var(2), b.var(1));
    let head = b.type_con(eq);
    let first_equation = b.app(head, &[ty, left, right]);
    let ab = b.erased("ab", first_equation);
    let (ty, left, right) = (b.var(4), b.var(2), b.var(1));
    let head = b.type_con(eq);
    let second_equation = b.app(head, &[ty, left, right]);
    let bc = b.erased("bc", second_equation);
    let (ty, left, right) = (b.var(5), b.var(4), b.var(2));
    let head = b.type_con(eq);
    let result = b.app(head, &[ty, left, right]);
    let ty = b.pi(&[t, a, second, third, ab, bc], result);
    b.declare("trans", ty)
}

/// `cong = function (A: Type, B: Type, f: function (x: A) -> B, a: A, b: A, eq: Eq(A, a, b))
/// -> Eq(B, f(a), f(b));`
fn declare_cong(b: &mut Builder, eq: TypeConId) -> GlobalId {
    let sort = b.sort();
    let a_type = b.erased("A", sort);
    let sort = b.sort();
    let b_type = b.erased("B", sort);
    let under_types = b.var(1);
    let x = b.binder(Mark::Many, "x", under_types);
    let result_of_x = b.var(1);
    let family_ty = b.pi(&[x], result_of_x);
    let family = b.erased("f", family_ty);
    let under_family = b.var(2);
    let a = b.binder(Mark::Many, "a", under_family);
    let under_a = b.var(3);
    let second = b.binder(Mark::Many, "b", under_a);
    let (ty, left, right) = (b.var(4), b.var(1), b.var(0));
    let head = b.type_con(eq);
    let equation = b.app(head, &[ty, left, right]);
    let hypothesis = b.erased("eq", equation);
    let (ty, shape, left, right) = (b.var(4), b.var(3), b.var(2), b.var(1));
    let applied_left = b.app(shape, &[left]);
    let shape = b.var(3);
    let applied_right = b.app(shape, &[right]);
    let head = b.type_con(eq);
    let result = b.app(head, &[ty, applied_left, applied_right]);
    let ty = b.pi(&[a_type, b_type, family, a, second, hypothesis], result);
    b.declare("cong", ty)
}

/// The pieces of the library the types of the locals are written with.
struct Library {
    eq: TypeConId,
    nat: TermId,
    below: TypeConId,
    f: GlobalId,
    f2: GlobalId,
    one_to_one: TermId,
    zero: CtorId,
    succ: CtorId,
}

/// The type of each local of the fixture, each one where it stands.
fn local_types(b: &mut Builder, library: &Library) -> Vec<TermId> {
    let (eq, nat) = (library.eq, library.nat);
    let mut types = vec![nat, nat, nat, nat];
    // `Eq(Nat, x, y)` where `x` and `y` are locals, seen from where the
    // hypothesis stands.
    let equation = |b: &mut Builder, at: u32, left: u32, right: u32| {
        let head = b.type_con(eq);
        let left = b.var(at - left - 1);
        let right = b.var(at - right - 1);
        b.app(head, &[nat, left, right])
    };
    types.push(equation(b, local::HAB, local::A, local::B));
    types.push(equation(b, local::HBC, local::B, local::C));
    types.push(equation(b, local::HAC, local::A, local::C));
    types.push(equation(b, local::HBD, local::B, local::D));
    types.push(equation(b, local::HCD, local::C, local::D));
    // `haf: Eq(Nat, a, f(zero))` and `hfd: Eq(Nat, f(succ(zero)), d)`: the two
    // ends of what decided arithmetic proves in the middle.
    let head = b.type_con(eq);
    let a = b.var(local::HAF - local::A - 1);
    let low = call_f(b, library.f, library.zero, library.succ, 0);
    types.push(b.app(head, &[nat, a, low]));
    let head = b.type_con(eq);
    let high = call_f(b, library.f, library.zero, library.succ, 1);
    let d = b.var(local::HFD - local::D - 1);
    types.push(b.app(head, &[nat, high, d]));
    // One proof of `Below` for each of the first three numbers, so that a call
    // of `hold` at each of them is written the way its type asks.
    for (at, of) in [
        (local::P, local::A),
        (local::Q, local::B),
        (local::R, local::C),
    ] {
        let head = b.type_con(library.below);
        let subject = b.var(at - of - 1);
        types.push(b.app(head, &[subject]));
    }
    // `hff: Eq(function (n: Nat) -> Nat, f, f2)`: an equality between what is
    // called, not between an argument.
    let head = b.type_con(eq);
    let left = b.global(library.f);
    let right = b.global(library.f2);
    types.push(b.app(head, &[library.one_to_one, left, right]));
    types.push(equation(b, local::HCB, local::C, local::B));
    types
}

/// `f(zero)` or `f(succ(zero))`, which are closed and not convertible.
fn call_f(b: &mut Builder, f: GlobalId, zero: CtorId, succ: CtorId, times: u32) -> TermId {
    let mut number = b.ctor(zero);
    for _ in 0..times {
        let head = b.ctor(succ);
        number = b.app(head, &[number]);
    }
    let head = b.global(f);
    b.app(head, &[number])
}

/// The decided term that stands for what arithmetic proved: its goal is
/// closed, as a decided hole's goal always is (`lang.md` 3.1).
fn arithmetic_goal(
    b: &mut Builder,
    eq: TypeConId,
    nat: TermId,
    f: GlobalId,
    zero: CtorId,
    succ: CtorId,
) -> TermId {
    let head = b.type_con(eq);
    let low = call_f(b, f, zero, succ, 0);
    let high = call_f(b, f, zero, succ, 1);
    let goal = b.app(head, &[nat, low, high]);
    b.decided(goal)
}

// ---- the four names this adds to the checker ---------------------------------

#[test]
fn the_checker_knows_the_lemmas_a_decided_equality_is_written_with() {
    let fixture = Fixture::new();
    let builtins = *fixture.cx.signature().builtins();
    assert!(builtins.eq.is_some());
    assert!(builtins.sym.is_some());
    assert!(builtins.trans.is_some());
    assert!(builtins.cong.is_some());
    // `cast` is the one of the four this fixture does not declare, so the
    // default still holds for it.
    assert_eq!(Builtins::default().cast, None);
}

// ---- currying ----------------------------------------------------------------

#[test]
fn the_same_value_twice_is_one_node() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let a = fixture.var(local::A);
    let call = fixture.f_of(a);
    let first = fixture.node(&mut closure, &mut terms, call);
    let a = fixture.var(local::A);
    let again = fixture.f_of(a);
    let second = fixture.node(&mut closure, &mut terms, again);
    assert_eq!(first, second);
    assert_eq!(terms.depth(), Some(fixture.depth()));
    assert!(terms.term(first).is_some());
    assert!(terms.ty(first).is_some());
}

#[test]
fn two_calls_of_one_function_share_the_arguments_before_the_one_that_differs() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let (a, b) = (fixture.var(local::A), fixture.var(local::B));
    let left = fixture.g_of(a, b);
    let (a, c) = (fixture.var(local::A), fixture.var(local::C));
    let right = fixture.g_of(a, c);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    assert_ne!(left, right);
    let (Some(Shape::Apply { fun: one, .. }), Some(Shape::Apply { fun: two, .. })) =
        (closure.shape(left), closure.shape(right))
    else {
        panic!("a call is an application node");
    };
    assert_eq!(one, two, "`g(a)` is one node under both calls");
    // The node they share is a call short of its argument, so it has no term
    // of its own (`lang.md` 2.3).
    assert_eq!(terms.term(one), None);
}

#[test]
fn a_variable_and_a_number_are_each_a_leaf_of_their_own() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let a = fixture.local(local::A);
    let variable = fixture.curry(&mut closure, &mut terms, &a);
    let number = Value::Nat(1u32.into());
    let literal = fixture.curry(&mut closure, &mut terms, &number);
    assert_ne!(variable, literal);
    assert!(matches!(closure.shape(variable), Some(Shape::Const(_))));
    assert!(matches!(closure.shape(literal), Some(Shape::Const(_))));
}

/// A head is found by conversion whatever it is filed under: read as
/// written, a constant defined as a constructor is a head of its own kind,
/// and is still the constructor (`lang.md` 3.2).
#[test]
fn a_constant_read_as_written_is_the_constructor_it_is_defined_as() {
    // Nat = type Nat { zero }; nothing = zero;
    let mut b = Builder::new();
    let nat_con = b.declare_type("Nat", &[], &[]);
    let zero = b.declare_ctor(nat_con, "zero", &[], &[]);
    let nat = b.type_con(nat_con);
    let body = b.add(Term::Ctor(zero));
    let nothing = b.define("nothing", nat, body);
    let mut cx = b.take_cx();
    let mut levels = LevelGraph::new();
    let mut locals = Locals::new();
    let mut closure = Closure::new();
    let mut terms = Terms::folded();
    let mut node = |cx: &mut Cx, term: Term| {
        let term = cx.store_mut().add(term, Origin::CHECKER);
        let value = eval(cx, locals.env(), term).expect("a value");
        curry(
            cx,
            &mut levels,
            &mut locals,
            &mut closure,
            &mut terms,
            &value,
            Lvl(0),
        )
        .expect("the value goes into the table")
    };
    let written = node(&mut cx, Term::Ctor(zero));
    let constant = node(&mut cx, Term::Global(nothing));
    assert_eq!(written, constant);
}

#[test]
fn a_successor_of_zero_and_the_number_one_are_one_node() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    // A value is brought to normal form before it is numbered (`lang.md` 3.2),
    // and `succ(zero)` is the number one there (`lang.md` 2.11).
    let zero = fixture.add(Term::Ctor(fixture.zero));
    let one = fixture.app(Term::Ctor(fixture.succ), &[zero]);
    let written = fixture.node(&mut closure, &mut terms, one);
    let literal = fixture.curry(&mut closure, &mut terms, &Value::Nat(1u32.into()));
    assert_eq!(written, literal);
}

#[test]
fn congruence_is_taken_only_where_nothing_depends_on_the_argument() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();

    // `pick(n, below)`: the type of `below` mentions `n`, so congruence is not
    // taken at `n` (`lang.md` 3.2).
    let (a, p) = (fixture.var(local::A), fixture.var(local::P));
    let call = fixture.app(Term::Global(fixture.pick), &[a, p]);
    let node = fixture.node(&mut closure, &mut terms, call);
    assert_eq!(flags(&closure, node), vec![false, true]);

    // `g(a, b)`: nothing depends on either argument.
    let (a, b) = (fixture.var(local::A), fixture.var(local::B));
    let call = fixture.g_of(a, b);
    let node = fixture.node(&mut closure, &mut terms, call);
    assert_eq!(flags(&closure, node), vec![true, true]);

    // `vec(T, n, item, len, fits)`: the result of a constructor is its type
    // applied to its parameters, so `T` and `n` are positions something
    // depends on; so is `len`, which the type of `fits` mentions.
    let nat = fixture.nat;
    let (b, a, p) = (
        fixture.var(local::B),
        fixture.var(local::A),
        fixture.var(local::P),
    );
    let first = fixture.var(local::A);
    let call = fixture.app(Term::Ctor(fixture.vec_of), &[nat, first, b, a, p]);
    let node = fixture.node(&mut closure, &mut terms, call);
    assert_eq!(flags(&closure, node), vec![false, false, true, false, true]);

    // `Eq(T, left, right)`: the type of `left` mentions `T`.
    let (a, b) = (fixture.var(local::A), fixture.var(local::B));
    let equation = fixture.eq_type(nat, a, b);
    let node = fixture.node(&mut closure, &mut terms, equation);
    assert_eq!(flags(&closure, node), vec![false, true, true]);
}

/// Whether congruence may be taken at each argument of a call, read off the
/// application nodes the table made.
fn flags(closure: &Closure, node: Node) -> Vec<bool> {
    let mut out = Vec::new();
    let mut at = node;
    while let Some(Shape::Apply { fun, congruent, .. }) = closure.shape(at) {
        out.push(congruent);
        at = fun;
    }
    out.reverse();
    out
}

// ---- the proof terms ---------------------------------------------------------

#[test]
fn one_hypothesis_is_its_own_proof() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let (a, b) = (fixture.local(local::A), fixture.local(local::B));
    let a = fixture.curry(&mut closure, &mut terms, &a);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    closure.merge(a, b, why::AB);
    let term = fixture.proved(&mut closure, &terms, a, b);
    let hypothesis = fixture.var(local::HAB);
    assert_eq!(
        fixture.cx.store().term(term),
        fixture.cx.store().term(hypothesis),
        "the proof of a hypothesis is the hypothesis"
    );
}

#[test]
fn a_hypothesis_read_backwards_is_turned_with_sym() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let (a, b) = (fixture.local(local::A), fixture.local(local::B));
    let a = fixture.curry(&mut closure, &mut terms, &a);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    closure.merge(a, b, why::AB);
    let term = fixture.proved(&mut closure, &terms, b, a);
    assert_eq!(
        head_of(&fixture, term),
        Some(Term::Global(sym_of(&fixture)))
    );
}

#[test]
fn two_hypotheses_are_joined_with_trans() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let values = [
        fixture.local(local::A),
        fixture.local(local::B),
        fixture.local(local::C),
    ];
    let a = fixture.curry(&mut closure, &mut terms, &values[0]);
    let b = fixture.curry(&mut closure, &mut terms, &values[1]);
    let c = fixture.curry(&mut closure, &mut terms, &values[2]);
    let d = fixture.local(local::D);
    let d = fixture.curry(&mut closure, &mut terms, &d);
    closure.merge(a, b, why::AB);
    closure.merge(b, c, why::BC);
    closure.merge(c, d, why::CD);
    let term = fixture.proved(&mut closure, &terms, a, d);
    assert_eq!(
        head_of(&fixture, term),
        Some(Term::Global(trans_of(&fixture)))
    );
}

#[test]
fn a_function_of_two_equal_arguments_is_proved_with_cong() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let (a, b) = (fixture.var(local::A), fixture.var(local::B));
    let left = fixture.f_of(a);
    let right = fixture.f_of(b);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    let a = fixture.local(local::A);
    let b = fixture.local(local::B);
    let a = fixture.curry(&mut closure, &mut terms, &a);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    closure.merge(a, b, why::AB);
    assert!(closure.same(left, right));
    let term = fixture.proved(&mut closure, &terms, left, right);
    assert_eq!(
        head_of(&fixture, term),
        Some(Term::Global(cong_of(&fixture)))
    );
}

#[test]
fn a_call_of_two_arguments_is_proved_one_argument_at_a_time() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let (a, b) = (fixture.var(local::A), fixture.var(local::B));
    let left = fixture.g_of(a, b);
    let (c, d) = (fixture.var(local::C), fixture.var(local::D));
    let right = fixture.g_of(c, d);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    for (one, two, reason) in [(local::A, local::C, why::AC), (local::B, local::D, why::BD)] {
        let one = fixture.local(one);
        let two = fixture.local(two);
        let one = fixture.curry(&mut closure, &mut terms, &one);
        let two = fixture.curry(&mut closure, &mut terms, &two);
        closure.merge(one, two, reason);
    }
    assert!(closure.same(left, right));
    // Two steps of `cong`, one for each argument, joined by `trans`.
    let term = fixture.proved(&mut closure, &terms, left, right);
    assert_eq!(
        head_of(&fixture, term),
        Some(Term::Global(trans_of(&fixture)))
    );
}

#[test]
fn a_congruence_under_a_congruence_is_proved_too() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    // g(f(a), b) = g(f(c), b) from a = c.
    let (a, b) = (fixture.var(local::A), fixture.var(local::B));
    let inner = fixture.f_of(a);
    let left = fixture.g_of(inner, b);
    let (c, b) = (fixture.var(local::C), fixture.var(local::B));
    let inner = fixture.f_of(c);
    let right = fixture.g_of(inner, b);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    let a = fixture.local(local::A);
    let c = fixture.local(local::C);
    let a = fixture.curry(&mut closure, &mut terms, &a);
    let c = fixture.curry(&mut closure, &mut terms, &c);
    closure.merge(a, c, why::AC);
    assert!(closure.same(left, right));
    fixture.proved(&mut closure, &terms, left, right);
}

#[test]
fn a_decided_leaf_stands_in_a_chain_like_any_other_reason() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let a = fixture.local(local::A);
    let a = fixture.curry(&mut closure, &mut terms, &a);
    let d = fixture.local(local::D);
    let d = fixture.curry(&mut closure, &mut terms, &d);
    let zero = fixture.add(Term::Ctor(fixture.zero));
    let low = fixture.f_of(zero);
    let zero = fixture.add(Term::Ctor(fixture.zero));
    let one = fixture.app(Term::Ctor(fixture.succ), &[zero]);
    let high = fixture.f_of(one);
    let low = fixture.node(&mut closure, &mut terms, low);
    let high = fixture.node(&mut closure, &mut terms, high);
    closure.merge(a, low, why::AF);
    // What decided arithmetic proved, as a decided term (`lang.md` 3.1).
    closure.merge(low, high, why::ARITHMETIC);
    closure.merge(high, d, why::FD);
    assert!(closure.same(a, d));
    fixture.proved(&mut closure, &terms, a, d);
}

#[test]
fn two_calls_of_equal_functions_are_proved_at_the_function() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let a = fixture.var(local::A);
    let left = fixture.f_of(a);
    let a = fixture.var(local::A);
    let right = fixture.app(Term::Global(fixture.f2), &[a]);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    let one = fixture.add(Term::Global(fixture.f));
    let other = fixture.add(Term::Global(fixture.f2));
    let one = fixture.node(&mut closure, &mut terms, one);
    let other = fixture.node(&mut closure, &mut terms, other);
    // Equal functions applied to equal arguments (`lang.md` 3.2).
    closure.merge(one, other, why::FF);
    assert!(closure.same(left, right));
    let term = fixture.proved(&mut closure, &terms, left, right);
    assert_eq!(
        head_of(&fixture, term),
        Some(Term::Global(cong_of(&fixture)))
    );
}

#[test]
fn a_free_position_before_a_dependent_one_is_still_proved() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    // hold(b, a, p) and hold(c, a, p): only the first argument differs, and
    // nothing depends on it, so the dependent one in the middle does not stand
    // in the way (`lang.md` 3.2).
    let left = fixture.hold_of(local::B, local::A, local::P);
    let right = fixture.hold_of(local::C, local::A, local::P);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    let b = fixture.local(local::B);
    let c = fixture.local(local::C);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    let c = fixture.curry(&mut closure, &mut terms, &c);
    closure.merge(b, c, why::BC);
    assert!(closure.same(left, right));
    let term = fixture.proved(&mut closure, &terms, left, right);
    assert_eq!(
        head_of(&fixture, term),
        Some(Term::Global(cong_of(&fixture)))
    );
}

#[test]
fn a_dependent_position_with_two_equal_arguments_merges_nothing() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    // hold(a, b, q) and hold(a, c, r): `b` and `c` are equal, but something
    // depends on that position, so the two calls stay apart (`lang.md` 3.2).
    let left = fixture.hold_of(local::A, local::B, local::Q);
    let right = fixture.hold_of(local::A, local::C, local::R);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    let b = fixture.local(local::B);
    let c = fixture.local(local::C);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    let c = fixture.curry(&mut closure, &mut terms, &c);
    closure.merge(b, c, why::BC);
    assert!(closure.same(b, c));
    assert!(!closure.same(left, right));
    assert_eq!(fixture.proof(&mut closure, &terms, left, right), Ok(None));
}

/// A call that is no term gives a new value each time (rule 6 of `lang.md`
/// 1.3): two calls of one action with equal arguments are two values, so
/// congruence is taken at none of its arguments and nothing proves them
/// equal.
#[test]
fn two_calls_of_an_action_with_equal_arguments_merge_nothing() {
    let mut fixture = Fixture::new();
    let f = fixture.f;
    assert_eq!(fixture.cx.signature_mut().set_action(f), Ok(()));
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    // f(b) and f(c), with `b` and `c` equal.
    let (b, c) = (fixture.var(local::B), fixture.var(local::C));
    let left = fixture.f_of(b);
    let right = fixture.f_of(c);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    assert_eq!(flags(&closure, left), vec![false]);
    let b = fixture.local(local::B);
    let c = fixture.local(local::C);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    let c = fixture.curry(&mut closure, &mut terms, &c);
    closure.merge(b, c, why::BC);
    assert!(closure.same(b, c));
    assert!(!closure.same(left, right));
    assert_eq!(fixture.proof(&mut closure, &terms, left, right), Ok(None));

    // The same function, no action, is one of its arguments: the two calls
    // merge.
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let (b, c) = (fixture.var(local::B), fixture.var(local::C));
    let left = fixture.f_of(b);
    let right = fixture.f_of(c);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    assert_eq!(flags(&closure, left), vec![true]);
    let b = fixture.local(local::B);
    let c = fixture.local(local::C);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    let c = fixture.curry(&mut closure, &mut terms, &c);
    closure.merge(b, c, why::BC);
    assert!(closure.same(left, right));
}

#[test]
fn a_step_in_the_middle_read_backwards_is_turned_with_sym() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let mut nodes = Vec::new();
    for level in [local::A, local::B, local::C, local::D] {
        let value = fixture.local(level);
        nodes.push(fixture.curry(&mut closure, &mut terms, &value));
    }
    closure.merge(nodes[0], nodes[1], why::AB);
    // Written the other way round, so the step through it is turned.
    closure.merge(nodes[2], nodes[1], why::CB);
    closure.merge(nodes[2], nodes[3], why::CD);
    let term = fixture.proved(&mut closure, &terms, nodes[0], nodes[3]);
    assert_eq!(
        head_of(&fixture, term),
        Some(Term::Global(trans_of(&fixture)))
    );
    assert!(
        calls(&fixture, term, sym_of(&fixture)),
        "the step in the middle is read the other way round"
    );
}

#[test]
fn a_call_of_two_calls_is_proved_through_both() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    // g(f(a), f(b)) = g(f(c), f(d)) from a = c and b = d.
    let (a, b) = (fixture.var(local::A), fixture.var(local::B));
    let (a, b) = (fixture.f_of(a), fixture.f_of(b));
    let left = fixture.g_of(a, b);
    let (c, d) = (fixture.var(local::C), fixture.var(local::D));
    let (c, d) = (fixture.f_of(c), fixture.f_of(d));
    let right = fixture.g_of(c, d);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    for (one, two, reason) in [(local::A, local::C, why::AC), (local::B, local::D, why::BD)] {
        let one = fixture.local(one);
        let two = fixture.local(two);
        let one = fixture.curry(&mut closure, &mut terms, &one);
        let two = fixture.curry(&mut closure, &mut terms, &two);
        closure.merge(one, two, reason);
    }
    assert!(closure.same(left, right));
    fixture.proved(&mut closure, &terms, left, right);
}

#[test]
fn two_nodes_that_are_not_equal_have_no_proof() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let a = fixture.local(local::A);
    let a = fixture.curry(&mut closure, &mut terms, &a);
    let b = fixture.local(local::B);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    assert_eq!(
        fixture.proof(&mut closure, &terms, a, b),
        Ok(None),
        "nothing says they are equal"
    );
}

#[test]
fn a_node_is_equal_to_itself_by_refl() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    let a = fixture.local(local::A);
    let a = fixture.curry(&mut closure, &mut terms, &a);
    fixture.proved(&mut closure, &terms, a, a);
}

#[test]
fn an_argument_something_depends_on_merges_nothing() {
    let mut fixture = Fixture::new();
    let mut closure = Closure::new();
    let mut terms = Terms::new();
    // `pick(a, p)` and `pick(b, p)` with `a = b`: congruence at the first
    // argument is not taken, so the closure says nothing (`lang.md` 3.2).
    let (a, p) = (fixture.var(local::A), fixture.var(local::P));
    let left = fixture.app(Term::Global(fixture.pick), &[a, p]);
    let (b, p) = (fixture.var(local::B), fixture.var(local::P));
    let right = fixture.app(Term::Global(fixture.pick), &[b, p]);
    let left = fixture.node(&mut closure, &mut terms, left);
    let right = fixture.node(&mut closure, &mut terms, right);
    let a = fixture.local(local::A);
    let b = fixture.local(local::B);
    let a = fixture.curry(&mut closure, &mut terms, &a);
    let b = fixture.curry(&mut closure, &mut terms, &b);
    closure.merge(a, b, why::AB);
    assert!(!closure.same(left, right));
    assert_eq!(fixture.proof(&mut closure, &terms, left, right), Ok(None));
}

// ---- the same closure, computed the slow way ---------------------------------

/// A small generator, so that the same run gives the same problems.
struct Rolls {
    state: u64,
}

impl Rolls {
    fn next(&mut self, under: u32) -> u32 {
        self.state = self
            .state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        if under == 0 {
            return 0;
        }
        ((self.state >> 33) as u32) % under
    }
}

/// The same closure by saturation: merge what was asked for, then merge any two
/// applications with congruence whose parts agree, until nothing changes.
struct Slow {
    parent: Vec<u32>,
    /// Every application: its node, its parts, and whether congruence is taken
    /// at its argument.
    apps: Vec<(u32, u32, u32, bool)>,
}

impl Slow {
    fn new(closure: &Closure) -> Slow {
        let count = closure.count();
        let mut apps = Vec::new();
        for node in 0..count {
            if let Some(Shape::Apply {
                fun,
                arg,
                congruent,
            }) = closure.shape(Node(node))
            {
                apps.push((node, fun.0, arg.0, congruent));
            }
        }
        Slow {
            parent: (0..count).collect(),
            apps,
        }
    }

    fn find(&mut self, node: u32) -> u32 {
        let mut at = node;
        while let Some(&up) = self.parent.get(at as usize) {
            if up == at {
                return at;
            }
            at = up;
        }
        at
    }

    fn join(&mut self, a: u32, b: u32) -> bool {
        let (one, two) = (self.find(a), self.find(b));
        if one == two {
            return false;
        }
        if let Some(slot) = self.parent.get_mut(one as usize) {
            *slot = two;
        }
        true
    }

    fn saturate(&mut self) {
        let mut again = true;
        while again {
            again = false;
            for first in 0..self.apps.len() {
                for second in (first + 1)..self.apps.len() {
                    let (
                        Some(&(one, fun, arg, congruent)),
                        Some(&(two, other_fun, other_arg, other_congruent)),
                    ) = (self.apps.get(first), self.apps.get(second))
                    else {
                        continue;
                    };
                    if congruent != other_congruent {
                        continue;
                    }
                    // At a position something depends on the two arguments have
                    // to be the same node (`lang.md` 3.2).
                    let parts = if congruent {
                        self.find(arg) == self.find(other_arg)
                    } else {
                        arg == other_arg
                    };
                    if self.find(fun) == self.find(other_fun) && parts && self.join(one, two) {
                        again = true;
                    }
                }
            }
        }
    }
}

#[test]
fn many_problems_agree_with_the_slow_closure_and_every_proof_is_well_typed() {
    let mut fixture = Fixture::new();
    let mut rolls = Rolls { state: 0x1ea5_5eed };
    let mut proved = 0_u32;
    for problem in 0..500 {
        let mut closure = Closure::new();
        let mut terms = Terms::new();

        // The closed side: calls of `f` over numbers, none of them convertible
        // with another. What a merge between two of these proves is written
        // down as a decided term, whose goal is closed (`lang.md` 3.1).
        let atoms: Vec<TermId> = (0..4).map(|count| fixture.f_of_number(count)).collect();
        let mut closed = Vec::new();
        for &atom in &atoms {
            closed.push(fixture.node(&mut closure, &mut terms, atom));
        }
        for &atom in atoms.iter().take(3) {
            let call = fixture.f_of(atom);
            closed.push(fixture.node(&mut closure, &mut terms, call));
        }
        for (left, right) in [(0, 1), (2, 3)] {
            let (Some(&left), Some(&right)) = (atoms.get(left), atoms.get(right)) else {
                panic!("the atoms are there");
            };
            let call = fixture.g_of(left, right);
            closed.push(fixture.node(&mut closure, &mut terms, call));
        }
        let Some(&first) = atoms.first() else {
            panic!("the atoms are there");
        };
        let nested = fixture.f_of(first);
        let nested = fixture.f_of(nested);
        closed.push(fixture.node(&mut closure, &mut terms, nested));
        let call = fixture.app(Term::Global(fixture.f2), &[first]);
        closed.push(fixture.node(&mut closure, &mut terms, call));

        // Heads whose positions are not all free: `hold` carries a position
        // something depends on between two free ones, `vec` is a constructor
        // whose parameters its result depends on, and `pick` has a dependent
        // position first.
        for &atom in atoms.iter().take(3) {
            let (n, below) = (fixture.var(local::A), fixture.var(local::P));
            let call = fixture.app(Term::Global(fixture.hold), &[atom, n, below]);
            fixture.node(&mut closure, &mut terms, call);
            let nat = fixture.nat;
            let (n, len, fits) = (
                fixture.var(local::A),
                fixture.var(local::A),
                fixture.var(local::P),
            );
            let call = fixture.app(Term::Ctor(fixture.vec_of), &[nat, n, atom, len, fits]);
            fixture.node(&mut closure, &mut terms, call);
        }
        for (n, below) in [(local::A, local::P), (local::B, local::Q)] {
            let (n, below) = (fixture.var(n), fixture.var(below));
            let call = fixture.app(Term::Global(fixture.pick), &[n, below]);
            fixture.node(&mut closure, &mut terms, call);
        }

        // The merges a hypothesis of the scope states, each between the very
        // two terms its type speaks of.
        let mut known = Vec::new();
        for (left, right, why) in [
            (local::A, local::B, why::AB),
            (local::B, local::C, why::BC),
            (local::A, local::C, why::AC),
            (local::B, local::D, why::BD),
            (local::C, local::D, why::CD),
            (local::C, local::B, why::CB),
        ] {
            let (left, right) = (fixture.local(left), fixture.local(right));
            let left = fixture.curry(&mut closure, &mut terms, &left);
            let right = fixture.curry(&mut closure, &mut terms, &right);
            known.push((left, right, why));
        }
        // Two of them join the locals to the closed numbers, and one is an
        // equality between what is called.
        let a = fixture.local(local::A);
        let a = fixture.curry(&mut closure, &mut terms, &a);
        let low = fixture.f_of_number(0);
        let low = fixture.node(&mut closure, &mut terms, low);
        known.push((a, low, why::AF));
        let high = fixture.f_of_number(1);
        let high = fixture.node(&mut closure, &mut terms, high);
        let d = fixture.local(local::D);
        let d = fixture.curry(&mut closure, &mut terms, &d);
        known.push((high, d, why::FD));
        let one = fixture.add(Term::Global(fixture.f));
        let other = fixture.add(Term::Global(fixture.f2));
        let one = fixture.node(&mut closure, &mut terms, one);
        let other = fixture.node(&mut closure, &mut terms, other);
        known.push((one, other, why::FF));

        let closed_count = u32::try_from(closed.len()).unwrap_or(0);
        let known_count = u32::try_from(known.len()).unwrap_or(0);
        let mut slow = Slow::new(&closure);
        for _ in 0..6 {
            let (left, right, why) = if rolls.next(2) == 0 {
                let Some(&(left, right, why)) = known.get(rolls.next(known_count) as usize) else {
                    panic!("a hypothesis of the scope");
                };
                (left, right, why)
            } else {
                let (Some(&left), Some(&right)) = (
                    closed.get(rolls.next(closed_count) as usize),
                    closed.get(rolls.next(closed_count) as usize),
                ) else {
                    panic!("a closed term");
                };
                let why = fixture.decide(&terms, left, right);
                (left, right, why)
            };
            closure.merge(left, right, why);
            slow.join(left.0, right.0);
            slow.saturate();
        }

        for one in 0..closure.count() {
            for two in 0..closure.count() {
                assert_eq!(
                    closure.same(Node(one), Node(two)),
                    slow.find(one) == slow.find(two),
                    "problem {problem}: the two closures differ on {one} and {two}"
                );
            }
        }
        // Every pair of nodes, not only the ones a merge named. A node that
        // stands for a call short of its arguments has no term of its own
        // (`lang.md` 2.3), so there is nothing to state about it.
        for one in 0..closure.count() {
            for two in 0..closure.count() {
                let (left, right) = (Node(one), Node(two));
                if terms.term(left).is_none() || terms.term(right).is_none() {
                    continue;
                }
                if !closure.same(left, right) {
                    assert_eq!(fixture.proof(&mut closure, &terms, left, right), Ok(None));
                    continue;
                }
                fixture.proved(&mut closure, &terms, left, right);
                proved += 1;
            }
        }
    }
    // The runs have to reach the congruences, not only the merges that were
    // asked for.
    assert!(proved > 5_000, "only {proved} pairs were proved");
}

// ---- reading a built term ----------------------------------------------------

fn head_of(fixture: &Fixture, term: TermId) -> Option<Term> {
    match fixture.cx.store().term(term)? {
        Term::App(fun, _) => fixture.cx.store().term(fun),
        other => Some(other),
    }
}

/// Whether a term calls a global anywhere inside it. A proof term is a call of
/// calls, so the walk only has to go through the arguments.
fn calls(fixture: &Fixture, term: TermId, global: GlobalId) -> bool {
    match fixture.cx.store().term(term) {
        Some(Term::Global(found)) => found == global,
        Some(Term::App(fun, args)) => {
            if calls(fixture, fun, global) {
                return true;
            }
            fixture
                .cx
                .store()
                .terms(args)
                .to_vec()
                .into_iter()
                .any(|arg| calls(fixture, arg, global))
        }
        _ => false,
    }
}

fn sym_of(fixture: &Fixture) -> GlobalId {
    fixture.cx.signature().builtins().sym.expect("`sym`")
}

fn trans_of(fixture: &Fixture) -> GlobalId {
    fixture.cx.signature().builtins().trans.expect("`trans`")
}

fn cong_of(fixture: &Fixture) -> GlobalId {
    fixture.cx.signature().builtins().cong.expect("`cong`")
}
