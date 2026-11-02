//! `zonk`: a copy of a term with every solved metavariable replaced and
//! nothing else changed, on terms built by hand
//! with `lus_core::testing`.
//!
//! The snapshot is under `tests/snapshots/zonk/`. Run the tests with
//! `LUS_BLESS=1` to write it.

use std::path::PathBuf;

use lus_core::error::CoreError;
use lus_core::eval::{Cx, LocalDef, eval};
use lus_core::ids::{CtorId, Ix, LevelId, LocalId, Lvl, Mark, MetaId, Origin};
use lus_core::ids::{Name, TelescopeId, TermId, TypeConId};
use lus_core::meta::MetaMode;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::term::{Range, ScopeArg, SortClass, Term, Unfold};
use lus_core::testing::{Arm, Builder};
use lus_core::value::{Elim, Env, Head, Spine, Value};
use lus_core::zonk::{has_unsolved_meta, zonk, zonk_telescope, zonk_terms, zonk_type_con};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// An environment of `depth` variables: the context a term stands in.
fn context(region: &Region, depth: u32) -> Env<'_> {
    (0..depth).fold(Env::empty(), |env, level| {
        env.push(region, Value::var(Lvl(level)))
    })
}

/// A meta with a solution that names no local. Metas are made in order, so
/// the one made first is `?0`, which `Builder::meta(0)` writes; the number is
/// asserted here so that a test that builds its terms in another order fails
/// at once.
fn solve_next<'r>(cx: &mut Cx<'r>, number: u32, solution: Value<'r>) -> MetaId {
    solve_over(cx, number, &[], solution)
}

/// A meta made over `locals`, with a solution that names them.
fn solve_over<'r>(cx: &mut Cx<'r>, number: u32, locals: &[LocalId], solution: Value<'r>) -> MetaId {
    let meta = fresh_over(cx, number, locals);
    assert!(lus_core::meta::solve_with_value(cx, meta, solution).is_ok());
    meta
}

/// A meta with no solution, the same way, of an empty scope.
fn fresh_next(cx: &mut Cx, number: u32) -> MetaId {
    fresh_over(cx, number, &[])
}

/// A meta whose scope is `locals`, each a variable.
fn fresh_over(cx: &mut Cx, number: u32, locals: &[LocalId]) -> MetaId {
    let ty = Value::Sort(LevelId::new(0), SortClass::Any);
    let mut node = None;
    for local in locals {
        node = Some(
            cx.metas_mut()
                .push_scope(node, *local, Name(0), ty, Mark::Many, None),
        );
    }
    let scope = lus_core::meta::MetaScope {
        node,
        defined: false,
    };
    let meta = cx
        .metas_mut()
        .fresh_in(ty, MetaMode::Runtime, Origin::CHECKER, scope);
    assert_eq!(meta.index(), number, "the metas were made in another order");
    meta
}

/// `count` locals of the elaborator, each a variable. Locals are made in
/// order, so the first is `LocalId(0)`, which a term built before the
/// context names; it is asserted here.
fn locals(cx: &mut Cx, count: u32) -> Vec<LocalId> {
    let ty = Value::Sort(LevelId::new(0), SortClass::Any);
    let made: Vec<LocalId> = (0..count)
        .map(|_| cx.declare_local(Name(0), ty, LocalDef::Bound))
        .collect();
    let expected: Vec<LocalId> = (0..count).map(LocalId).collect();
    assert_eq!(made, expected, "the locals were made in another order");
    made
}

/// `?number` read where some locals of its scope are given variables, as a
/// term closed over those locals writes it: `(local, index)` each.
fn meta_in(f: &mut Fixture, number: u32, given: &[(u32, u32)]) -> TermId {
    let args: Vec<ScopeArg> = given
        .iter()
        .map(|&(local, ix)| ScopeArg {
            local: LocalId(local),
            term: f.b.var(ix),
        })
        .collect();
    let args = f.b.store.add_scope_args(&args);
    f.b.add(Term::MetaIn(MetaId::new(number), args))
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
    fn value<'r>(&self, cx: &Cx<'r>, term: TermId) -> Value<'r> {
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
    let region = Region::new();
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
    let mut cx = f.b.take_cx(&region);
    let before = cx.store().term_count();
    assert_eq!(zonk(&mut cx, Lvl(0), term), Ok(term));
    // Nothing was copied: most of a definition has no meta in it.
    assert_eq!(cx.store().term_count(), before);
}

#[test]
fn a_node_that_is_copied_keeps_the_origin_it_had() {
    let region = Region::new();
    let mut f = Fixture::new();
    // `succ(?0)`, with the call itself at a place in the source.
    let head = f.b.ctor(f.succ);
    let meta = f.b.meta(0);
    let range = f.b.store.add_terms(&[meta]);
    let term = f.b.add_at(Term::App(head, range), Origin(12));
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx(&region);
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 0, solution);
    let zonked = ok(zonk(&mut cx, Lvl(0), term));
    assert_ne!(zonked, term);
    assert_eq!(cx.store().origin(zonked), Some(Origin(12)));
    assert_eq!(f.b.print_in(&cx, zonked), "succ(zero)");
}

// ---- where a solved meta may stand -----------------------------------------

#[test]
fn a_let_is_still_a_let_after_its_value_is_replaced() {
    let region = Region::new();
    let mut f = Fixture::new();
    // { x: Nat = ?0; succ(x); }
    let value = f.b.meta(0);
    let head = f.b.ctor(f.succ);
    let x = f.b.var(0);
    let body = f.b.app(head, &[x]);
    let term = f.b.let_in("x", f.nat_ty, value, body);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx(&region);
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 0, solution);
    let text = f.zonked(&mut cx, 0, term);
    assert_eq!(text, "{ x: Nat = zero; succ(x); }");
}

#[test]
fn a_let_whose_value_is_a_constructor_keeps_the_match_on_it() {
    let region = Region::new();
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
    let mut cx = f.b.take_cx(&region);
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
    let region = Region::new();
    let mut f = Fixture::new();
    // match x { <constructor 99> => ?0, }, under one variable, with ?0
    // solved, so that zonk enters the branch. With no fields counted for
    // it, the body would be read under too few binders.
    let unknown = CtorId::new(99);
    let scrutinee = f.b.var(0);
    let body = f.b.meta(0);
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
    let mut cx = f.b.take_cx(&region);
    solve_next(&mut cx, 0, Value::Ctor(f.zero, region.run(Vec::new())));
    assert!(cx.signature().ctor(unknown).is_none());
    assert_eq!(zonk(&mut cx, Lvl(1), term).err(), Some(CoreError::BadId));
    // Quoting the stuck `match` reads the branches the same way.
    let value = ok(eval(&cx, &context(&region, 1), term));
    assert_eq!(
        quote(&mut cx, Lvl(1), &value, QuoteMode::Folded).err(),
        Some(CoreError::BadId)
    );
}

#[test]
fn the_branch_of_a_tuple_binds_the_fields_its_pattern_names() {
    let region = Region::new();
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
    // `?0` is read with its one local given the second field.
    let body = meta_in(&mut f, 0, &[(0, 0)]);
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
    let mut cx = f.b.take_cx(&region);
    let local = locals(&mut cx, 1);
    solve_over(&mut cx, 0, &local, Value::free(LocalId(0)));
    assert_eq!(
        f.zonked(&mut cx, 0, term),
        "function (p: (first: Nat, second: Nat)) \
         { match p { (first, second) => second, }; }"
    );
}

#[test]
fn the_solution_of_a_spine_is_read_where_the_meta_stood() {
    let region = Region::new();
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

    let mut cx = f.b.take_cx(&region);
    let solution = f.value(&cx, identity);
    solve_next(&mut cx, 0, solution);
    assert_eq!(
        f.zonked(&mut cx, 0, term),
        "function (x: Nat, y: Nat) { x; }"
    );
}

#[test]
fn a_meta_at_the_head_of_a_call_takes_the_arguments_with_it() {
    let region = Region::new();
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
    let mut cx = f.b.take_cx(&region);
    let function = f.value(&cx, next);
    let nothing = f.value(&cx, zero);
    solve_next(&mut cx, 0, function);
    solve_next(&mut cx, 1, nothing);
    assert_eq!(f.zonked(&mut cx, 0, term), "succ(zero)");
}

#[test]
fn a_meta_solved_by_another_solved_meta_comes_out_solved() {
    let region = Region::new();
    let mut f = Fixture::new();
    let term = f.b.meta(0);
    let one = f.unary(1);
    let mut cx = f.b.take_cx(&region);
    let inner = fresh_next(&mut cx, 0);
    // `?0 = ?1` and `?1 = succ(zero)`: quoting writes a solved meta as its
    // solution, however many of them stand in a row.
    let outer = fresh_next(&mut cx, 1);
    let solution = f.value(&cx, one);
    assert!(lus_core::meta::solve_with_value(&mut cx, outer, solution).is_ok());
    assert!(
        lus_core::meta::solve_with_value(&mut cx, inner, Value::Flex(outer, Spine::new())).is_ok()
    );
    assert_eq!(f.zonked(&mut cx, 0, term), "succ(zero)");
}

// ---- unsolved metas --------------------------------------------------------

#[test]
fn an_unsolved_meta_is_kept_and_found() {
    let region = Region::new();
    let mut f = Fixture::new();
    // function (* n: Nat) { ?0(n); }
    let n = f.b.binder(Mark::Many, "n", f.nat_ty);
    let meta = f.b.meta(0);
    let n_use = f.b.var(0);
    let call = f.b.app(meta, &[n_use]);
    let term = f.b.lam(&[n], call);
    let mut cx = f.b.take_cx(&region);
    let unsolved = fresh_next(&mut cx, 0);
    // Nothing changed, so nothing was copied.
    assert_eq!(zonk(&mut cx, Lvl(0), term), Ok(term));
    assert_eq!(f.b.print_in(&cx, term), "function (n: Nat) { ?0(n); }");
    assert_eq!(has_unsolved_meta(&cx, term), Some(unsolved));
}

#[test]
fn an_unsolved_meta_keeps_its_arguments_zonked() {
    let region = Region::new();
    let mut f = Fixture::new();
    // ?0(?1), with ?1 alone solved.
    let fun = f.b.meta(0);
    let argument = f.b.meta(1);
    let term = f.b.app(fun, &[argument]);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx(&region);
    let unsolved = fresh_next(&mut cx, 0);
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 1, solution);
    assert_eq!(f.zonked(&mut cx, 0, term), "?0(zero)");
    assert_eq!(has_unsolved_meta(&cx, term), Some(unsolved));
}

#[test]
fn a_term_whose_metas_are_all_solved_has_none_left() {
    let region = Region::new();
    let mut f = Fixture::new();
    let term = f.b.meta(0);
    let zero = f.b.ctor(f.zero);
    let mut cx = f.b.take_cx(&region);
    let solution = f.value(&cx, zero);
    solve_next(&mut cx, 0, solution);
    assert_eq!(has_unsolved_meta(&cx, term), None);
}

#[test]
fn an_unsolved_meta_inside_a_solution_is_found_through_it() {
    let region = Region::new();
    let mut f = Fixture::new();
    let term = f.b.meta(0);
    let mut cx = f.b.take_cx(&region);
    // `?0 = succ(?1)` with `?1` open: the hole is still there, one step in.
    let solved = fresh_next(&mut cx, 0);
    let open = fresh_next(&mut cx, 1);
    let inside = Value::Ctor(f.succ, region.run(vec![Value::Flex(open, Spine::new())]));
    assert!(lus_core::meta::solve_with_value(&mut cx, solved, inside).is_ok());
    assert_eq!(has_unsolved_meta(&cx, term), Some(open));
}

// ---- what the zonked term means --------------------------------------------

#[test]
fn a_zonked_term_means_what_the_term_it_came_from_meant() {
    let region = Region::new();
    // The two are compared as the full normal form each one evaluates to, so
    // the test reads evaluation alone and no conversion.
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

    let mut cx = f.b.take_cx(&region);
    let one = f.value(&cx, one);
    let next = f.value(&cx, next);
    let left = f.value(&cx, left);
    solve_next(&mut cx, 0, one);
    solve_next(&mut cx, 1, one);
    solve_next(&mut cx, 2, one);
    solve_next(&mut cx, 3, next);
    solve_next(&mut cx, 4, Value::Ctor(f.zero, region.run(Vec::new())));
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
    let value = ok(eval(cx, &context(cx.region(), depth), term));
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
    let region = Region::new();
    use lus_core::print::PrintOptions;

    let mut f = Fixture::new();
    let mut cases = Cases::new();

    // ?0 in the type of the second binder of a telescope, solved by the first
    // binder: function (T: Type, * x: ?0) -> T.
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let meta_ty = meta_in(&mut f, 0, &[(0, 0)]);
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
    let zero_body = meta_in(&mut f, 2, &[(0, 0)]);
    let succ_body = meta_in(&mut f, 3, &[(0, 1), (1, 0)]);
    let default = meta_in(&mut f, 4, &[(0, 0)]);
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
    let fix_body = meta_in(&mut f, 5, &[(0, 1), (1, 0)]);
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

    let mut cx = f.b.take_cx(&region);
    let tuple_ty = f.value(&cx, tuple_ty);
    let nat = f.value(&cx, f.nat_ty);
    let both = locals(&mut cx, 2);
    let (first_local, second_local) = (LocalId(0), LocalId(1));
    let one = [first_local];

    // `?0` is the first binder of the telescope it stands in.
    solve_over(&mut cx, 0, &one, Value::free(first_local));
    // The motive of the match stands under one binder, the scrutinee.
    solve_next(&mut cx, 1, nat);
    // The branch of `zero` binds nothing, so `n` is still the innermost.
    solve_over(&mut cx, 2, &one, Value::free(first_local));
    // The branch of `succ` binds one field, which is the variable after `n`.
    solve_over(&mut cx, 3, &both, Value::free(second_local));
    // The catch-all binds nothing either.
    solve_over(&mut cx, 4, &one, Value::free(first_local));
    // In the body of the `Fix` the first local is the binder and the second
    // the function, so this is `again(m)`.
    let itself = Value::Rigid(
        Head::Free(second_local),
        Spine::of(
            &region,
            &[Elim::App(region.run([Value::free(first_local)]))],
        ),
    );
    solve_over(&mut cx, 5, &both, itself);
    solve_next(&mut cx, 6, tuple_ty);

    let with_motives = PrintOptions {
        implicits: false,
        motives: true,
        ..PrintOptions::default()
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

// ---- the telescopes and the terms a declaration stores ---------------------

#[test]
fn the_type_of_a_binder_is_read_under_the_binders_before_it() {
    let region = Region::new();
    let mut f = Fixture::new();
    // (T: Type, * x: ?0) with ?0 solved by the first binder of the telescope.
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let meta = meta_in(&mut f, 0, &[(0, 0)]);
    let x = f.b.binder(Mark::Many, "x", meta);
    let telescope = f.b.telescope(&[t, x]);
    let mut cx = f.b.take_cx(&region);
    let local = locals(&mut cx, 1);
    solve_over(&mut cx, 0, &local, Value::free(LocalId(0)));

    let zonked = ok(zonk_telescope(&mut cx, Lvl(0), telescope));
    assert_ne!(zonked, telescope);
    let binders = cx.store().telescope(zonked).unwrap_or(&[]).to_vec();
    assert_eq!(binders.len(), 2);
    // The second binder stands under the first, so `T` is the index 0 there.
    let second = binders.get(1).copied();
    assert_eq!(
        second.and_then(|binder| cx.store().term(binder.ty)),
        Some(Term::Var(Ix(0)))
    );
    // The mark, the name and the implicit flag are what they were.
    assert_eq!(second.map(|binder| binder.mark_shim()), Some(Mark::Many));
    assert_eq!(second.map(|binder| binder.implicit), Some(false));
    let first = binders.first().copied();
    assert_eq!(first.map(|binder| binder.mark_shim()), Some(Mark::Erased));
    assert_eq!(
        first.map(|binder| f.b.text(binder.name)),
        Some("T".to_string())
    );
}

#[test]
fn a_telescope_that_stands_deeper_reads_its_own_binders_the_same_way() {
    let region = Region::new();
    let mut f = Fixture::new();
    // The same telescope under two binders of a caller: a solution that is
    // its first binder is still the index 0 in the type of its second.
    let sort = f.b.sort();
    let t = f.b.erased("T", sort);
    let meta = meta_in(&mut f, 0, &[(0, 0)]);
    let x = f.b.binder(Mark::Many, "x", meta);
    let telescope = f.b.telescope(&[t, x]);
    let mut cx = f.b.take_cx(&region);
    let local = locals(&mut cx, 1);
    solve_over(&mut cx, 0, &local, Value::free(LocalId(0)));

    let zonked = ok(zonk_telescope(&mut cx, Lvl(2), telescope));
    let binders = cx.store().telescope(zonked).unwrap_or(&[]).to_vec();
    assert_eq!(
        binders.get(1).and_then(|binder| cx.store().term(binder.ty)),
        Some(Term::Var(Ix(0)))
    );
}

#[test]
fn a_telescope_with_nothing_solved_is_the_id_it_was() {
    let region = Region::new();
    let mut f = Fixture::new();
    let n = f.b.binder(Mark::Many, "n", f.nat_ty);
    let m = f.b.binder(Mark::Many, "m", f.nat_ty);
    let telescope = f.b.telescope(&[n, m]);
    let mut cx = f.b.take_cx(&region);
    let before = cx.store().term_count();
    assert_eq!(zonk_telescope(&mut cx, Lvl(0), telescope), Ok(telescope));
    assert_eq!(cx.store().term_count(), before);
}

#[test]
fn an_unsolved_meta_in_a_telescope_stays_and_is_found() {
    let region = Region::new();
    let mut f = Fixture::new();
    let meta = f.b.meta(0);
    let x = f.b.binder(Mark::Many, "x", meta);
    let telescope = f.b.telescope(&[x]);
    let mut cx = f.b.take_cx(&region);
    let open = fresh_next(&mut cx, 0);
    assert_eq!(zonk_telescope(&mut cx, Lvl(0), telescope), Ok(telescope));
    assert_eq!(cx.store().term(meta), Some(Term::Meta(open)));
    let ty = cx
        .store()
        .telescope(telescope)
        .and_then(|binders| binders.first())
        .map(|binder| binder.ty);
    assert_eq!(ty.and_then(|ty| has_unsolved_meta(&cx, ty)), Some(open));
}

#[test]
fn a_list_of_terms_is_read_at_one_depth() {
    let region = Region::new();
    let mut f = Fixture::new();
    // The result indices of a constructor: `zero` and `succ(?0)`, both under
    // the same binders.
    let zero = f.b.ctor(f.zero);
    let head = f.b.ctor(f.succ);
    // `?0` is read with its one local given the inner binder.
    let meta = meta_in(&mut f, 0, &[(0, 0)]);
    let one = f.b.app(head, &[meta]);
    let terms = f.b.store.add_terms(&[zero, one]);
    let untouched = f.b.store.add_terms(&[zero, zero]);
    let mut cx = f.b.take_cx(&region);
    let local = locals(&mut cx, 1);
    solve_over(&mut cx, 0, &local, Value::free(LocalId(0)));

    // Nothing to replace: the range that was given comes back.
    assert_eq!(zonk_terms(&mut cx, Lvl(2), untouched), Ok(untouched));

    let zonked = ok(zonk_terms(&mut cx, Lvl(2), terms));
    assert_ne!(zonked, terms);
    let written = cx.store().terms(zonked).to_vec();
    assert_eq!(written.len(), 2);
    // The first term held no meta, so it is the node it was.
    assert_eq!(written.first().copied(), Some(zero));
    // The local is given the index 0, and the solution is that local.
    let arguments = call_args(&cx, written.get(1).copied().unwrap_or(zero));
    assert_eq!(
        arguments.first().and_then(|&id| cx.store().term(id)),
        Some(Term::Var(Ix(0)))
    );
}

#[test]
fn a_type_former_holds_no_solved_meta_once_it_is_zonked() {
    let region = Region::new();
    let mut f = Fixture::new();
    // type Vec(T: Type)(n: Nat) {
    //     nil: Vec(T, zero);
    //     cons(* k: Nat, * head: T, * rest: Vec(T, ?0)): Vec(T, succ(?1));
    // }
    // `?0` and `?1` stand for the implicit length that unification solves
    // later in the same definition: both of them are the field `k`.
    let sort = f.b.sort();
    let t_param = f.b.erased("T", sort);
    let n_index = f.b.binder(Mark::Many, "n", f.nat_ty);
    let vec = f.b.declare_type("Vec", &[t_param], &[n_index]);

    let zero = f.b.ctor(f.zero);
    let nil = f.b.declare_ctor(vec, "nil", &[], &[zero]);

    // The fields stand under the parameters: `T` is level 0, `k` is level 1,
    // `head` is level 2 and `rest` is level 3.
    let k = f.b.binder(Mark::Many, "k", f.nat_ty);
    let t_in_head = f.b.var(1);
    let head_field = f.b.binder(Mark::Many, "head", t_in_head);
    let vec_head = f.b.type_con(vec);
    let t_in_rest = f.b.var(2);
    // Each is read with its one local given the field `k`.
    let length = meta_in(&mut f, 0, &[(0, 1)]);
    let rest_ty = f.b.app(vec_head, &[t_in_rest, length]);
    let rest = f.b.binder(Mark::Many, "rest", rest_ty);
    let succ_head = f.b.ctor(f.succ);
    let result_length = meta_in(&mut f, 1, &[(0, 2)]);
    let result = f.b.app(succ_head, &[result_length]);
    let cons =
        f.b.declare_ctor(vec, "cons", &[k, head_field, rest], &[result]);

    // A value of the type, which evaluation takes apart by the counts the
    // declaration gives: cons(Nat, zero, zero, nil(Nat)).
    let nil_head = f.b.ctor(nil);
    let nat_of_nil = f.b.type_con(f.nat);
    let empty = f.b.app(nil_head, &[nat_of_nil]);
    let cons_head = f.b.ctor(cons);
    let nat_arg = f.b.type_con(f.nat);
    let k_arg = f.b.ctor(f.zero);
    let head_arg = f.b.ctor(f.zero);
    let call = f.b.app(cons_head, &[nat_arg, k_arg, head_arg, empty]);

    let mut cx = f.b.take_cx(&region);
    let local = locals(&mut cx, 1);
    solve_over(&mut cx, 0, &local, Value::free(LocalId(0)));
    solve_over(&mut cx, 1, &local, Value::free(LocalId(0)));

    // Before: the declaration holds two metas, and both are solved.
    let before = metas_of_type_con(&cx, vec);
    assert_eq!(before.len(), 2);
    assert!(before.iter().all(|&meta| cx.metas().is_solved(meta)));
    let value_before = normal_form(&f, &mut cx, 0, call);

    ok(zonk_type_con(&mut cx, vec));

    // After: no meta is left anywhere in what the declaration stores.
    let after = metas_of_type_con(&cx, vec);
    assert!(
        after.is_empty(),
        "the declaration still holds the metas {after:?}"
    );

    // The field `rest` stands under `T`, `k` and `head`, so the length is the
    // index 1 there; the result index stands under one binder more, so it is
    // the index 2. A wrong depth gives the other one.
    let fields = cx
        .signature()
        .ctor(cons)
        .map(|decl| decl.fields)
        .and_then(|id| cx.store().telescope(id))
        .unwrap_or(&[])
        .to_vec();
    assert_eq!(fields.len(), 3);
    let rest_ty = fields.get(2).map(|binder| binder.ty).unwrap_or(call);
    let arguments = call_args(&cx, rest_ty);
    assert_eq!(
        arguments.get(1).and_then(|&id| cx.store().term(id)),
        Some(Term::Var(Ix(1)))
    );
    let indices = cx
        .signature()
        .ctor(cons)
        .map(|decl| decl.result_indices)
        .unwrap_or(Range::empty());
    let written = cx.store().terms(indices).to_vec();
    assert_eq!(written.len(), 1);
    let arguments = call_args(&cx, written.first().copied().unwrap_or(call));
    assert_eq!(
        arguments.first().and_then(|&id| cx.store().term(id)),
        Some(Term::Var(Ix(2)))
    );

    // The names, the marks and the counts are what they were, so a value of
    // the type is taken apart exactly as it was before.
    assert_eq!(
        fields.get(2).map(|binder| f.b.text(binder.name)),
        Some("rest".to_string())
    );
    assert_eq!(
        fields.get(2).map(|binder| binder.mark_shim()),
        Some(Mark::Many)
    );
    assert_eq!(normal_form(&f, &mut cx, 0, call), value_before);

    // The constructor that held no meta was left as it stood.
    assert!(metas_of_ctor(&cx, nil).is_empty());
}

#[test]
fn a_type_former_with_nothing_solved_is_left_as_it_stands() {
    let region = Region::new();
    let mut f = Fixture::new();
    let nat = f.nat;
    let mut cx = f.b.take_cx(&region);
    let before = cx.signature().type_con(nat).map(|decl| decl.params);
    let count = cx.store().term_count();
    ok(zonk_type_con(&mut cx, nat));
    assert_eq!(cx.signature().type_con(nat).map(|decl| decl.params), before);
    assert_eq!(cx.store().term_count(), count);
}

/// The arguments of a call, or nothing when the term is no call.
fn call_args(cx: &Cx, term: TermId) -> Vec<TermId> {
    match cx.store().term(term) {
        Some(Term::App(_, args)) => cx.store().terms(args).to_vec(),
        _ => Vec::new(),
    }
}

/// Every meta that the stored parts of a type former mention: its parameters,
/// its indices, and the fields and the result indices of each constructor.
fn metas_of_type_con(cx: &Cx, id: TypeConId) -> Vec<MetaId> {
    let Some(decl) = cx.signature().type_con(id) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    metas_of_telescope(cx, decl.params, &mut found);
    metas_of_telescope(cx, decl.indices, &mut found);
    for &ctor in &decl.ctors.clone() {
        found.extend(metas_of_ctor(cx, ctor));
    }
    found
}

/// The same for one constructor.
fn metas_of_ctor(cx: &Cx, id: CtorId) -> Vec<MetaId> {
    let Some(decl) = cx.signature().ctor(id) else {
        return Vec::new();
    };
    let (fields, indices) = (decl.fields, decl.result_indices);
    let mut found = Vec::new();
    metas_of_telescope(cx, fields, &mut found);
    for &term in &cx.store().terms(indices).to_vec() {
        metas_of_term(cx, term, &mut found);
    }
    found
}

/// The same for the types of a telescope's binders.
fn metas_of_telescope(cx: &Cx, id: TelescopeId, found: &mut Vec<MetaId>) {
    for binder in cx.store().telescope(id).unwrap_or(&[]).to_vec() {
        metas_of_term(cx, binder.ty, found);
    }
}

/// Every meta a term mentions, in the order the term is written. The test
/// walks a declaration with this instead of asking `zonk` again, so that a
/// node `zonk` forgot would still be seen.
fn metas_of_term(cx: &Cx, term: TermId, found: &mut Vec<MetaId>) {
    let Some(node) = cx.store().term(term) else {
        return;
    };
    match node {
        Term::Var(_)
        | Term::Free(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_) => {}
        Term::Meta(meta) => found.push(meta),
        Term::MetaIn(meta, args) => {
            found.push(meta);
            for argument in &cx.store().scope_args(args).to_vec() {
                metas_of_term(cx, argument.term, found);
            }
        }
        Term::App(fun, args) => {
            metas_of_term(cx, fun, found);
            for &argument in &cx.store().terms(args).to_vec() {
                metas_of_term(cx, argument, found);
            }
        }
        Term::Pi(telescope, body, _) | Term::Lam(telescope, body) => {
            metas_of_telescope(cx, telescope, found);
            metas_of_term(cx, body, found);
        }
        Term::Let(id) => {
            if let Some(data) = cx.store().let_data(id) {
                metas_of_term(cx, data.ty, found);
                metas_of_term(cx, data.value, found);
                metas_of_term(cx, data.body, found);
            }
        }
        Term::TupleTy(telescope, _) => metas_of_telescope(cx, telescope, found),
        Term::Tuple(ty, fields) => {
            metas_of_term(cx, ty, found);
            for &field in &cx.store().terms(fields).to_vec() {
                metas_of_term(cx, field, found);
            }
        }
        Term::Proj(base, _, _) => metas_of_term(cx, base, found),
        // A memory term, a built-in form or a `const` binds nothing: its parts
        // are part of the term.
        Term::Form(_) | Term::Array(..) | Term::List(..) | Term::Repeat(..) | Term::Const(..) => {
            for part in cx.store().flat_parts(node).unwrap_or_default() {
                metas_of_term(cx, part, found);
            }
        }
        // The goal of a decided hole is part of the term.
        Term::Decided(id) => {
            if let Some(data) = cx.store().decided(id) {
                metas_of_term(cx, data.goal, found);
            }
        }
        Term::Match(id) => {
            if let Some(data) = cx.store().match_data(id) {
                metas_of_term(cx, data.scrutinee, found);
                metas_of_term(cx, data.motive, found);
                for branch in cx.store().branches(data.branches).to_vec() {
                    metas_of_term(cx, branch.body, found);
                }
                if let Some(body) = data.default {
                    metas_of_term(cx, body, found);
                }
            }
        }
        Term::Fix(id) => {
            if let Some(data) = cx.store().fix_data(id) {
                metas_of_telescope(cx, data.telescope, found);
                metas_of_term(cx, data.result, found);
                metas_of_term(cx, data.body, found);
            }
        }
    }
}
