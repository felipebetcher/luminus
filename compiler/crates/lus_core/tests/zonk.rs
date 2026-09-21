//! `zonk`: a copy of a term with every solved metavariable replaced and
//! nothing else changed (m2.md A6, the last bullet), on terms built by hand
//! with `lus_core::testing`.
//!
//! The snapshot is under `tests/snapshots/zonk/`. Run the tests with
//! `LUS_BLESS=1` to write it.

use std::path::PathBuf;

use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{CtorId, LevelId, Lvl, Mark, MetaId, Origin, TermId, TypeConId};
use lus_core::meta::MetaMode;
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::{Term, Unfold};
use lus_core::testing::{Arm, Builder};
use lus_core::value::{Args, Elim, Env, Head, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// An environment of `depth` variables: the context a term stands in.
fn context(depth: u32) -> Env {
    (0..depth).fold(Env::empty(), |env, level| env.push(Value::var(Lvl(level))))
}

/// A meta with a solution. Metas are made in order, so the one made first is
/// `?0`, which `Builder::meta(0)` writes; the number is asserted here so that a
/// test that builds its terms in another order fails at once.
fn solve_next(cx: &mut Cx, number: u32, solution: Value) -> MetaId {
    let meta = fresh_next(cx, number);
    assert!(cx.metas_mut().solve(meta, solution).is_ok());
    meta
}

/// A meta with no solution, the same way.
fn fresh_next(cx: &mut Cx, number: u32) -> MetaId {
    let ty = Value::Sort(LevelId::new(0));
    let meta = cx.metas_mut().fresh(ty, MetaMode::Runtime, Origin::CHECKER);
    assert_eq!(meta.index(), number, "the metas were made in another order");
    meta
}

// ---- the fixture -----------------------------------------------------------

/// `Nat` of the prelude, written out: the checker does not know it by name, so
/// `zero` and `succ` stay constructors and nothing computes in binary.
struct Fixture {
    b: Builder,
    nat: TypeConId,
    nat_ty: TermId,
    zero: CtorId,
    succ: CtorId,
}

impl Fixture {
    fn new() -> Fixture {
        let mut b = Builder::new();
        let nat = b.declare_type("Nat", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "zero", &[], &[]);
        let pred = b.binder(Mark::Many, "pred", nat_ty);
        let succ = b.declare_ctor(nat, "succ", &[pred], &[]);
        Fixture {
            b,
            nat,
            nat_ty,
            zero,
            succ,
        }
    }

    /// `succ(succ(...zero))`, the number written out.
    fn unary(&mut self, value: u32) -> TermId {
        let mut term = self.b.ctor(self.zero);
        for _ in 0..value {
            let head = self.b.ctor(self.succ);
            term = self.b.app(head, &[term]);
        }
        term
    }

    /// The value of a closed term.
    fn value(&self, cx: &Cx, term: TermId) -> Value {
        ok(eval(cx, &Env::empty(), term))
    }

    /// The zonked term of a term that stands under `depth` variables, written
    /// in the surface syntax.
    fn zonked(&self, cx: &mut Cx, depth: u32, term: TermId) -> String {
        let term = ok(zonk(cx, Lvl(depth), term));
        self.b.print_in(cx, term)
    }
}

// ---- what is copied and what is not ----------------------------------------

#[test]
fn a_term_with_no_meta_comes_back_as_the_same_id() {
    let mut f = Fixture::new();
    // function (* n: Nat) { match n { zero => zero, succ(pred) => pred, }; }
    let n = f.b.binder(Mark::Many, "n", f.nat_ty);
    let scrutinee = f.b.var(0);
    let zero_body = f.b.ctor(f.zero);
    let pred = f.b.var(0);
    let body = f.b.match_on(
        scrutinee,
        f.nat,
        f.nat_ty,
        &[(f.zero, zero_body), (f.succ, pred)],
    );
    let term = f.b.lam(&[n], body);
    let mut cx = f.b.take_cx();
    let before = cx.store().term_count();
    assert_eq!(zonk(&mut cx, Lvl(0), term), Ok(term));
    // Nothing was copied: most of a definition has no meta in it.
    assert_eq!(cx.store().term_count(), before);
}

#[test]
fn a_node_that_is_copied_keeps_the_origin_it_had() {
    let mut f = Fixture::new();
    // `succ(?0)`, with the call itself at a place in the source.
    let head = f.b.ctor(f.succ);
    let meta = f.b.meta(0);
    let range = f.b.store.add_terms(&[meta]);
    let term = f.b.add_at(Term::App(head, range), Origin(12));
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx();
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 0, solution);
    let zonked = ok(zonk(&mut cx, Lvl(0), term));
    assert_ne!(zonked, term);
    assert_eq!(cx.store().origin(zonked), Some(Origin(12)));
    assert_eq!(f.b.print_in(&cx, zonked), "succ(zero)");
}

// ---- where a solved meta may stand -----------------------------------------

#[test]
fn a_solved_meta_at_the_top_is_its_solution() {
    let mut f = Fixture::new();
    let term = f.b.meta(0);
    let one = f.unary(1);
    let mut cx = f.b.take_cx();
    let solution = f.value(&cx, one);
    solve_next(&mut cx, 0, solution);
    assert_eq!(f.zonked(&mut cx, 0, term), "succ(zero)");
}

#[test]
fn a_solved_meta_under_a_lambda_is_its_solution() {
    let mut f = Fixture::new();
    let n = f.b.binder(Mark::Many, "n", f.nat_ty);
    let body = f.b.meta(0);
    let term = f.b.lam(&[n], body);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx();
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 0, solution);
    assert_eq!(f.zonked(&mut cx, 0, term), "function (* n: Nat) { zero; }");
}

#[test]
fn a_let_is_still_a_let_after_its_value_is_replaced() {
    let mut f = Fixture::new();
    // { x: Nat = ?0; succ(x); }
    let value = f.b.meta(0);
    let head = f.b.ctor(f.succ);
    let x = f.b.var(0);
    let body = f.b.app(head, &[x]);
    let term = f.b.let_in("x", f.nat_ty, value, body);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx();
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 0, solution);
    let text = f.zonked(&mut cx, 0, term);
    assert_eq!(text, "{ x: Nat = zero; succ(x); }");
}

#[test]
fn a_let_whose_value_is_a_constructor_keeps_the_match_on_it() {
    let mut f = Fixture::new();
    // { x: Nat = succ(zero); match x { zero => ?0, succ(pred) => pred, }; }
    // Evaluating this term would run the `match`; zonking leaves it standing,
    // because the body is what gets compiled.
    let one = f.unary(1);
    let scrutinee = f.b.var(0);
    let zero_body = f.b.meta(0);
    let pred = f.b.var(0);
    let inside = f.b.match_on(
        scrutinee,
        f.nat,
        f.nat_ty,
        &[(f.zero, zero_body), (f.succ, pred)],
    );
    let term = f.b.let_in("x", f.nat_ty, one, inside);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx();
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 0, solution);
    let text = f.zonked(&mut cx, 0, term);
    assert_eq!(
        text,
        "{ x: Nat = succ(zero); match x { zero => zero, succ(pred) => pred, }; }"
    );
}

#[test]
fn a_branch_of_a_constructor_nobody_declared_is_a_bad_id() {
    let mut f = Fixture::new();
    // match x { <constructor 99> => x, }, under one variable. With no fields
    // counted for it, the body would be read under too few binders.
    let unknown = CtorId::new(99);
    let scrutinee = f.b.var(0);
    let body = f.b.var(0);
    let term = f.b.match_full(
        scrutinee,
        Some(f.nat),
        "s",
        f.nat_ty,
        &[Arm {
            ctor: Some(unknown),
            names: &[],
            body,
        }],
        None,
    );
    let mut cx = f.b.take_cx();
    assert!(cx.signature().ctor(unknown).is_none());
    assert_eq!(zonk(&mut cx, Lvl(1), term).err(), Some(CoreError::BadId));
    // Quoting the stuck `match` reads the branches the same way.
    let value = ok(eval(&cx, &context(1), term));
    assert_eq!(
        quote(&mut cx, Lvl(1), &value, QuoteMode::Folded).err(),
        Some(CoreError::BadId)
    );
}

#[test]
fn the_branch_of_a_tuple_binds_the_fields_its_pattern_names() {
    // A tuple branch names no constructor, so the count of fields it binds can
    // only come from the names the pattern wrote. It is the rule quoting
    // follows as well.
    let mut f = Fixture::new();
    // function (* p: tuple (first: Nat, second: Nat)) {
    //     match p { (first, second) => ?0, };
    // }
    let first = f.b.binder(Mark::Many, "first", f.nat_ty);
    let second = f.b.binder(Mark::Many, "second", f.nat_ty);
    let tuple_ty = f.b.tuple_ty(&[first, second]);
    let p = f.b.binder(Mark::Many, "p", tuple_ty);
    let scrutinee = f.b.var(0);
    let body = f.b.meta(0);
    let inside = f.b.match_full(
        scrutinee,
        None,
        "p",
        f.nat_ty,
        &[Arm {
            ctor: None,
            names: &["first", "second"],
            body,
        }],
        None,
    );
    let term = f.b.lam(&[p], inside);
    let mut cx = f.b.take_cx();
    // The binder is level 0 and the two fields are levels 1 and 2.
    solve_next(&mut cx, 0, Value::var(Lvl(2)));
    assert_eq!(
        f.zonked(&mut cx, 0, term),
        "function (* p: tuple (* first: Nat, * second: Nat)) \
         { match p { (first, second) => second, }; }"
    );
}

#[test]
fn the_solution_of_a_spine_is_read_where_the_meta_stood() {
    // The de Bruijn case that goes wrong first: the solution is a function of
    // the meta's context, and what it gives back is a variable of the spine,
    // two binders in.
    let mut f = Fixture::new();
    // function (* x: Nat, * y: Nat) { ?0(x, y); } with ?0 = function (u, v) { u; }
    let x = f.b.binder(Mark::Many, "x", f.nat_ty);
    let y = f.b.binder(Mark::Many, "y", f.nat_ty);
    let meta = f.b.meta(0);
    let x_use = f.b.var(1);
    let y_use = f.b.var(0);
    let call = f.b.app(meta, &[x_use, y_use]);
    let term = f.b.lam(&[x, y], call);

    let u = f.b.binder(Mark::Many, "u", f.nat_ty);
    let v = f.b.binder(Mark::Many, "v", f.nat_ty);
    let first = f.b.var(1);
    let identity = f.b.lam(&[u, v], first);

    let mut cx = f.b.take_cx();
    let solution = f.value(&cx, identity);
    solve_next(&mut cx, 0, solution);
    assert_eq!(
        f.zonked(&mut cx, 0, term),
        "function (* x: Nat, * y: Nat) { x; }"
    );
}

#[test]
fn a_meta_at_the_head_of_a_call_takes_the_arguments_with_it() {
    let mut f = Fixture::new();
    // ?0(?1), with ?0 = function (* k: Nat) { succ(k); } and ?1 = zero.
    let fun = f.b.meta(0);
    let argument = f.b.meta(1);
    let term = f.b.app(fun, &[argument]);
    let k = f.b.binder(Mark::Many, "k", f.nat_ty);
    let head = f.b.ctor(f.succ);
    let k_use = f.b.var(0);
    let next_body = f.b.app(head, &[k_use]);
    let next = f.b.lam(&[k], next_body);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx();
    let function = f.value(&cx, next);
    let nothing = f.value(&cx, zero);
    solve_next(&mut cx, 0, function);
    solve_next(&mut cx, 1, nothing);
    assert_eq!(f.zonked(&mut cx, 0, term), "succ(zero)");
}

#[test]
fn a_meta_solved_by_another_solved_meta_comes_out_solved() {
    let mut f = Fixture::new();
    let term = f.b.meta(0);
    let one = f.unary(1);
    let mut cx = f.b.take_cx();
    let inner = fresh_next(&mut cx, 0);
    // `?0 = ?1` and `?1 = succ(zero)`: quoting writes a solved meta as its
    // solution, however many of them stand in a row.
    let outer = fresh_next(&mut cx, 1);
    let solution = f.value(&cx, one);
    assert!(cx.metas_mut().solve(outer, solution).is_ok());
    assert!(
        cx.metas_mut()
            .solve(inner, Value::Flex(outer, Vec::new()))
            .is_ok()
    );
    assert_eq!(f.zonked(&mut cx, 0, term), "succ(zero)");
}

// ---- unsolved metas --------------------------------------------------------

#[test]
fn an_unsolved_meta_is_kept_and_found() {
    let mut f = Fixture::new();
    // function (* n: Nat) { ?0(n); }
    let n = f.b.binder(Mark::Many, "n", f.nat_ty);
    let meta = f.b.meta(0);
    let n_use = f.b.var(0);
    let call = f.b.app(meta, &[n_use]);
    let term = f.b.lam(&[n], call);
    let mut cx = f.b.take_cx();
    let unsolved = fresh_next(&mut cx, 0);
    // Nothing changed, so nothing was copied.
    assert_eq!(zonk(&mut cx, Lvl(0), term), Ok(term));
    assert_eq!(f.b.print_in(&cx, term), "function (* n: Nat) { ?0(n); }");
    assert_eq!(has_unsolved_meta(&cx, term), Some(unsolved));
}

#[test]
fn an_unsolved_meta_keeps_its_arguments_zonked() {
    let mut f = Fixture::new();
    // ?0(?1), with ?1 alone solved.
    let fun = f.b.meta(0);
    let argument = f.b.meta(1);
    let term = f.b.app(fun, &[argument]);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx();
    let unsolved = fresh_next(&mut cx, 0);
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 1, solution);
    assert_eq!(f.zonked(&mut cx, 0, term), "?0(zero)");
    assert_eq!(has_unsolved_meta(&cx, term), Some(unsolved));
}

#[test]
fn a_term_whose_metas_are_all_solved_has_none_left() {
    let mut f = Fixture::new();
    let term = f.b.meta(0);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx();
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 0, solution);
    assert_eq!(has_unsolved_meta(&cx, term), None);
}

#[test]
fn an_unsolved_meta_inside_a_solution_is_found_through_it() {
    let mut f = Fixture::new();
    let term = f.b.meta(0);
    let mut cx = f.b.take_cx();
    // `?0 = succ(?1)` with `?1` open: the hole is still there, one step in.
    let solved = fresh_next(&mut cx, 0);
    let open = fresh_next(&mut cx, 1);
    let inside = Value::Ctor(f.succ, Args::from(vec![Value::Flex(open, Vec::new())]));
    assert!(cx.metas_mut().solve(solved, inside).is_ok());
    assert_eq!(has_unsolved_meta(&cx, term), Some(open));
}

// ---- what the zonked term means --------------------------------------------

#[test]
fn a_zonked_term_means_what_the_term_it_came_from_meant() {
    // Conversion is not built yet, so the two are compared as the full normal
    // form each one evaluates to.
    let mut f = Fixture::new();

    // ?0 at the top.
    let top = f.b.meta(0);

    // A solved meta under a lambda.
    let n = f.b.binder(Mark::Many, "n", f.nat_ty);
    let head = f.b.ctor(f.succ);
    let meta = f.b.meta(1);
    let body = f.b.app(head, &[meta]);
    let under_lambda = f.b.lam(&[n], body);

    // A `Let` whose value is a solved meta.
    let value = f.b.meta(2);
    let head = f.b.ctor(f.succ);
    let x = f.b.var(0);
    let let_body = f.b.app(head, &[x]);
    let under_let = f.b.let_in("x", f.nat_ty, value, let_body);

    // A solved meta at the head of a call whose argument holds another one.
    let fun = f.b.meta(3);
    let argument = f.b.meta(4);
    let call = f.b.app(fun, &[argument]);

    // A meta applied to the variables in scope, two binders in.
    let a = f.b.binder(Mark::Many, "a", f.nat_ty);
    let second = f.b.binder(Mark::Many, "b", f.nat_ty);
    let spine_meta = f.b.meta(5);
    let a_use = f.b.var(1);
    let b_use = f.b.var(0);
    let spine_call = f.b.app(spine_meta, &[a_use, b_use]);
    let under_two = f.b.lam(&[a, second], spine_call);

    // The solutions: a number, a function that adds one, and a function of two
    // arguments that gives the first one back.
    let one = f.unary(1);
    let k = f.b.binder(Mark::Many, "k", f.nat_ty);
    let head = f.b.ctor(f.succ);
    let k_use = f.b.var(0);
    let next_body = f.b.app(head, &[k_use]);
    let next = f.b.lam(&[k], next_body);
    let u = f.b.binder(Mark::Many, "u", f.nat_ty);
    let v = f.b.binder(Mark::Many, "v", f.nat_ty);
    let first = f.b.var(1);
    let left = f.b.lam(&[u, v], first);

    let mut cx = f.b.take_cx();
    let one = f.value(&cx, one);
    let next = f.value(&cx, next);
    let left = f.value(&cx, left);
    solve_next(&mut cx, 0, one.clone());
    solve_next(&mut cx, 1, one.clone());
    solve_next(&mut cx, 2, one);
    solve_next(&mut cx, 3, next);
    solve_next(&mut cx, 4, Value::Ctor(f.zero, Args::from(Vec::new())));
    solve_next(&mut cx, 5, left);

    for (depth, term) in [
        (0, top),
        (0, under_lambda),
        (0, under_let),
        (0, call),
        (0, under_two),
    ] {
        let zonked = ok(zonk(&mut cx, Lvl(depth), term));
        assert_eq!(
            normal_form(&f, &mut cx, depth, term),
            normal_form(&f, &mut cx, depth, zonked),
            "the zonked term means something else"
        );
    }
}

/// The full normal form of a term that stands under `depth` variables, written
/// in the surface syntax.
fn normal_form(f: &Fixture, cx: &mut Cx, depth: u32, term: TermId) -> String {
    let value = ok(eval(cx, &context(depth), term));
    let quoted = ok(quote(cx, Lvl(depth), &value, QuoteMode::Unfolded));
    f.b.print_in(cx, quoted)
}

// ---- the printed form of the harder places ---------------------------------

/// What one snapshot file holds: a label and the text for each case.
#[derive(Default)]
struct Cases {
    out: String,
}

impl Cases {
    fn new() -> Self {
        Cases::default()
    }

    fn add(&mut self, label: &str, text: &str) {
        self.out.push_str("-- ");
        self.out.push_str(label);
        self.out.push('\n');
        self.out.push_str(text);
        self.out.push_str("\n\n");
    }

    fn check(&self, name: &str) {
        let path: PathBuf = lus_testkit::repo_root()
            .join("compiler/crates/lus_core/tests/snapshots/zonk")
            .join(format!("{name}.txt"));
        lus_testkit::snapshot(&path, &self.out);
    }
}

#[test]
fn what_zonking_writes_where_binders_stand() {
    use lus_core::print::PrintOptions;

    let mut f = Fixture::new();
    let mut cases = Cases::new();

    // ?0 in the type of the second binder of a telescope, solved by the first
    // binder: function (T: Type, * x: ?0) -> T.
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let meta_ty = f.b.meta(0);
    let x = f.b.binder(Mark::Many, "x", meta_ty);
    let result = f.b.var(1);
    let telescope_case = f.b.pi(&[t, x], result);

    // A `match` whose motive, whose branches and whose catch-all are metas:
    // function (* n: Nat) {
    //     match n as m return ?1 { zero => ?2, succ(pred) => ?3, _ => ?4, };
    // }
    let n = f.b.binder(Mark::Many, "n", f.nat_ty);
    let scrutinee = f.b.var(0);
    let motive = f.b.meta(1);
    let zero_body = f.b.meta(2);
    let succ_body = f.b.meta(3);
    let default = f.b.meta(4);
    let inside = f.b.match_full(
        scrutinee,
        Some(f.nat),
        "m",
        motive,
        &[
            Arm {
                ctor: Some(f.zero),
                names: &[],
                body: zero_body,
            },
            Arm {
                ctor: Some(f.succ),
                names: &["pred"],
                body: succ_body,
            },
        ],
        Some(default),
    );
    let match_case = f.b.lam(&[n], inside);

    // A `Fix` whose body is a meta solved by a call of the function itself on
    // its binder: the body stands under the binders and then the function.
    let m = f.b.binder(Mark::Many, "m", f.nat_ty);
    let fix_body = f.b.meta(5);
    let fix_case =
        f.b.fix("again", &[m], f.nat_ty, fix_body, Unfold::Transparent);

    // A tuple whose type term is a meta.
    let first = f.b.binder(Mark::Many, "first", f.nat_ty);
    let second = f.b.binder(Mark::Many, "second", f.nat_ty);
    let tuple_ty = f.b.tuple_ty(&[first, second]);
    let meta_tuple_ty = f.b.meta(6);
    let left = f.b.ctor(f.zero);
    let right = f.unary(1);
    let tuple_case = f.b.tuple(meta_tuple_ty, &[left, right]);

    let mut cx = f.b.take_cx();
    let tuple_ty = f.value(&cx, tuple_ty);
    let nat = f.value(&cx, f.nat_ty);

    // `?0` is the first binder of the telescope it stands in.
    solve_next(&mut cx, 0, Value::var(Lvl(0)));
    // The motive of the match stands under one binder, the scrutinee.
    solve_next(&mut cx, 1, nat);
    // The branch of `zero` binds nothing, so `n` is still the innermost.
    solve_next(&mut cx, 2, Value::var(Lvl(0)));
    // The branch of `succ` binds one field, which is the variable after `n`.
    solve_next(&mut cx, 3, Value::var(Lvl(1)));
    // The catch-all stands under no binder.
    solve_next(&mut cx, 4, Value::var(Lvl(0)));
    // In the body of the `Fix` the binder is level 0 and the function is level
    // 1, so this is `again(m)`.
    let itself = Value::Rigid(
        Head::Var(Lvl(1)),
        vec![Elim::App(Args::from(vec![Value::var(Lvl(0))]))],
    );
    solve_next(&mut cx, 5, itself);
    solve_next(&mut cx, 6, tuple_ty);

    let with_motives = PrintOptions {
        implicits: false,
        motives: true,
    };

    cases.add(
        "a meta in the type of a later binder",
        &f.zonked(&mut cx, 0, telescope_case),
    );

    let zonked = ok(zonk(&mut cx, Lvl(0), match_case));
    cases.add(
        "a meta in the motive, in each branch and in the catch-all",
        &f.b.print_in_with(&cx, zonked, with_motives),
    );

    let zonked = ok(zonk(&mut cx, Lvl(0), fix_case));
    cases.add(
        "a meta in the body of a local function",
        &f.b.print_in(&cx, zonked),
    );

    let zonked = ok(zonk(&mut cx, Lvl(0), tuple_case));
    cases.add(
        "a meta as the type term of a tuple",
        &f.b.print_in(&cx, zonked),
    );
    let ty = match cx.store().term(zonked) {
        Some(Term::Tuple(ty, _)) => ty,
        other => panic!("a tuple zonked as {other:?}"),
    };
    cases.add("the type that tuple now carries", &f.b.print_in(&cx, ty));

    cases.check("terms");
}
