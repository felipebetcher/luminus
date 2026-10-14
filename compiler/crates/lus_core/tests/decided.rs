//! The decided hole: what `Term::Decided` evaluates to,
//! how it is quoted, compared, printed and zonked, and what each pass of
//! `check/` makes of a term that holds one.
//!
//! A decided hole carries the goal it proves and nothing else. The goal is a
//! closed type, so the term stands wherever it is put, and two decided holes
//! are one proof whatever their ids (`lang.md` 3.1).

use lus_core::check::ends::term_may_not_end;
use lus_core::check::recursion::check_term;
use lus_core::check::typing::{Locals, type_of};
use lus_core::check::{CheckInfo, positivity};
use lus_core::conv::{Conv, ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval, force};
use lus_core::ids::{DecidedId, Lvl, Mark, MetaId, Origin, TermId, TypeConId};
use lus_core::integer::IntegerType;
use lus_core::level::LevelGraph;
use lus_core::meta::{MetaMode, MetaStore};
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::{SortClass, Term};
use lus_core::testing::{Builder, Prelude};
use lus_core::value::{Env, Head, Value};
use lus_core::zonk::{has_unsolved_meta, zonk};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A comparison under no binder, in `Full` mode, made by the checker.
fn at() -> ConvAt {
    ConvAt {
        depth: Lvl(0),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    }
}

/// What kind of answer a comparison gave.
fn kind(answer: &Conv) -> &'static str {
    match answer {
        Conv::Equal => "equal",
        Conv::Different { .. } => "different",
        Conv::Stuck(_) => "stuck",
    }
}

/// `Le(m, n)` as a declared type former, and the prelude around it. It stands
/// for the goal of a hole: nothing of the core reads which type it is.
struct Goals {
    p: Prelude,
    le: TypeConId,
}

impl Goals {
    fn new() -> Goals {
        let mut p = Prelude::new(true);
        let nat = p.nat_ty;
        let m = p.b.binder(Mark::Many, "m", nat);
        let nat = p.nat_ty;
        let n = p.b.binder(Mark::Many, "n", nat);
        let le = p.b.declare_type("Le", &[m, n], &[]);
        Goals { p, le }
    }

    /// The type `Le(left, right)` on two closed numbers.
    fn le(&mut self, left: u64, right: u64) -> TermId {
        let head = self.p.b.type_con(self.le);
        let left = self.p.b.nat_lit(left);
        let right = self.p.b.nat_lit(right);
        self.p.b.app(head, &[left, right])
    }

    /// A decided hole that stood under `binders` names of type `Nat`: its
    /// goal is the `Pi` over them of `Le(x, 5)`, where `x` is the name
    /// `reads` binders out from the goal.
    fn hole_under(&mut self, binders: u32, reads: u32) -> TermId {
        let mut scope = Vec::new();
        for _ in 0..binders {
            let nat = self.p.nat_ty;
            scope.push(self.p.b.binder(Mark::Erased, "x", nat));
        }
        let head = self.p.b.type_con(self.le);
        let read = self.p.b.var(reads);
        let five = self.p.b.nat_lit(5);
        let result = self.p.b.app(head, &[read, five]);
        let goal = self.p.b.pi(&scope, result);
        self.p.b.decided(goal)
    }

    /// A decided hole of that goal.
    fn hole(&mut self, left: u64, right: u64) -> TermId {
        let goal = self.le(left, right);
        self.p.b.decided(goal)
    }
}

// ---- evaluation and quoting -------------------------------------------------

#[test]
fn a_decided_hole_is_a_rigid_head_with_no_spine() {
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let cx = g.p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), hole));
    match value {
        Value::Rigid(Head::Decided(_), spine) => assert!(spine.is_empty()),
        other => panic!("a decided hole evaluated to {other:?}"),
    }
}

#[test]
fn forcing_a_decided_hole_gives_it_back() {
    // It has nothing to compute, so it is already in head normal form.
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let cx = g.p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), hole));
    assert!(matches!(
        ok(force(&cx, value)),
        Value::Rigid(Head::Decided(_), _)
    ));
    assert_eq!(cx.forces(), 0, "nothing was unfolded");
}

#[test]
fn quoting_a_decided_hole_gives_the_term_it_came_from() {
    // Its goal is closed, so nothing is built again and the id is the one it
    // had.
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let Some(Term::Decided(id)) = g.p.b.store.term(hole) else {
        panic!("the builder made no decided hole");
    };
    let mut cx = g.p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), hole));
    let back = ok(quote(&mut cx, Lvl(0), &value, QuoteMode::Folded));
    assert_eq!(cx.store().term(back), Some(Term::Decided(id)));
}

#[test]
fn a_decided_hole_applied_to_its_context_is_a_stuck_call() {
    // A hole that stood under locals is a function of them: the meta is
    // solved with the `Decided` and the call applies it.
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let one = g.p.b.nat_lit(1);
    let call = g.p.b.app(hole, &[one]);
    let mut cx = g.p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), call));
    let Value::Rigid(Head::Decided(_), spine) = &value else {
        panic!("a call of a decided hole is not stuck: {value:?}");
    };
    assert_eq!(spine.len(), 1);
    let back = ok(quote(&mut cx, Lvl(0), &value, QuoteMode::Folded));
    assert!(matches!(cx.store().term(back), Some(Term::App(..))));
}

// ---- conversion -------------------------------------------------------------

/// Whether two terms are convertible, both ways, which have to agree.
fn compare(g: &mut Goals, left: TermId, right: TermId) -> &'static str {
    let mut levels = g.p.b.level_graph();
    let mut cx = g.p.b.take_cx();
    let left = ok(eval(&cx, &Env::empty(), left));
    let right = ok(eval(&cx, &Env::empty(), right));
    let there = ok(convert(
        &mut cx,
        &mut levels,
        at(),
        &left,
        &right,
        &mut NoSolving,
    ));
    let back = ok(convert(
        &mut cx,
        &mut levels,
        at(),
        &right,
        &left,
        &mut NoSolving,
    ));
    assert_eq!(kind(&there), kind(&back), "the two directions disagree");
    kind(&there)
}

#[test]
fn two_decided_holes_are_one_proof_whatever_their_ids() {
    let mut g = Goals::new();
    let one = g.hole(1, 2);
    let other = g.hole(1, 2);
    assert_ne!(one, other, "the two holes are two terms");
    assert_eq!(compare(&mut g, one, other), "equal");
}

#[test]
fn two_decided_holes_of_different_goals_are_different() {
    // Conversion compares the goals of the two, and nothing else of them
    // (`lang.md` 3.1).
    let mut g = Goals::new();
    let one = g.hole(1, 2);
    let other = g.hole(3, 4);
    assert_eq!(compare(&mut g, one, other), "different");
}

#[test]
fn a_decided_hole_against_anything_else_is_different() {
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let number = g.p.b.nat_lit(1);
    assert_eq!(compare(&mut g, hole, number), "different");
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let ctor = g.p.b.ctor(g.p.zero);
    assert_eq!(compare(&mut g, hole, ctor), "different");
}

/// Two holes of the goal `Le(x, 5)` compared, each applied to the scope it
/// was decided under. The left one stood under two names and reads the first;
/// the right one is the same hole when it is given two arguments, and otherwise
/// a hole that stood under one name alone.
fn compare_under(left: [u64; 2], right: &[u64]) -> &'static str {
    let mut g = Goals::new();
    let wide = g.hole_under(2, 1);
    let other = match right.len() {
        2 => wide,
        _ => g.hole_under(1, 0),
    };
    let left: Vec<TermId> = left.iter().map(|n| g.p.b.nat_lit(*n)).collect();
    let right: Vec<TermId> = right.iter().map(|n| g.p.b.nat_lit(*n)).collect();
    let here = g.p.b.app(wide, &left);
    let there = g.p.b.app(other, &right);
    compare(&mut g, here, there)
}

#[test]
fn two_calls_of_decided_holes_compare_their_goals_there() {
    // A hole decided under binders is applied to them, and its goal is the
    // result of its `Pi` at what it is applied to (`lang.md` 3.1).
    // One goal, `Le(1, 5)`, decided under two scopes: the same proof.
    assert_eq!(compare_under([1, 2], &[1]), "equal");
    // One hole at two scopes that differ where the goal does not look.
    assert_eq!(compare_under([1, 2], &[1, 3]), "equal");
    // The goals differ once applied, `Le(1, 5)` and `Le(3, 5)`: two proofs,
    // of one hole and of two.
    assert_eq!(compare_under([1, 2], &[3, 2]), "different");
    assert_eq!(compare_under([1, 2], &[3]), "different");
}

#[test]
fn a_match_on_a_decided_hole_is_stuck() {
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let zero = g.p.b.nat_lit(0);
    let one = g.p.b.nat_lit(1);
    let nat = g.p.nat_ty;
    let (zero_ctor, succ_ctor) = (g.p.zero, g.p.succ);
    let type_con = g.p.nat;
    let taken =
        g.p.b
            .match_on(hole, type_con, nat, &[(zero_ctor, zero), (succ_ctor, one)]);
    let cx = g.p.b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), taken));
    let Value::Rigid(Head::Decided(_), spine) = &value else {
        panic!("a match on a decided hole is not stuck: {value:?}");
    };
    assert_eq!(spine.len(), 1, "the match waits on the hole");
}

// ---- printing ---------------------------------------------------------------

#[test]
fn a_decided_hole_prints_as_the_hole_the_source_wrote() {
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    assert_eq!(g.p.b.print(hole), "_");
}

#[test]
fn a_decided_hole_applied_to_its_context_still_prints_as_one_hole() {
    // The arguments are the context it stood in, which its goal holds
    // already, so they add nothing a reader wants.
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let one = g.p.b.nat_lit(1);
    let call = g.p.b.app(hole, &[one]);
    assert_eq!(g.p.b.print(call), "_");
}

// ---- zonking ----------------------------------------------------------------

/// A store with one solved meta whose solution is `3`, and a decided hole
/// whose goal mentions it.
fn with_a_solved_meta() -> (Cx, TermId, MetaId) {
    let mut b = Builder::new();
    let nat = b.declare_type("Nat", &[], &[]);
    let nat_ty = b.type_con(nat);
    let m = b.binder(Mark::Many, "m", nat_ty);
    let le = b.declare_type("Le", &[m], &[]);
    let head = b.type_con(le);
    let mut metas = MetaStore::new();
    let meta = metas.fresh(
        Value::Sort(b.level(), SortClass::Any),
        MetaMode::Erased,
        Origin::CHECKER,
    );
    let hole = b.meta(meta.index());
    let goal = b.app(head, &[hole]);
    let term = b.decided(goal);
    let mut cx = b.take_cx();
    let three = Value::Integer(IntegerType::U64, 3);
    let (store, signature, _) = cx.into_parts();
    cx = Cx::new(store, signature, metas);
    ok(cx.metas_mut().solve(meta, three));
    (cx, term, meta)
}

#[test]
fn zonking_a_decided_hole_goes_through_its_goal() {
    let (mut cx, term, _) = with_a_solved_meta();
    let zonked = ok(zonk(&mut cx, Lvl(0), term));
    assert_ne!(zonked, term, "the goal held a solved unknown");
    let Some(Term::Decided(id)) = cx.store().term(zonked) else {
        panic!("zonking a decided hole gave something else");
    };
    let goal = cx.store().decided(id).map(|data| data.goal);
    let Some(goal) = goal else {
        panic!("the hole lost its goal");
    };
    assert!(has_unsolved_meta(&cx, goal).is_none());
}

#[test]
fn a_decided_hole_with_nothing_to_replace_comes_back_as_it_was() {
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let mut cx = g.p.b.take_cx();
    assert_eq!(ok(zonk(&mut cx, Lvl(0), hole)), hole);
}

#[test]
fn an_unsolved_unknown_in_a_goal_is_found() {
    // A goal is part of the term, so a hole nothing settled is still open.
    let mut b = Builder::new();
    let mut metas = MetaStore::new();
    let level = b.level();
    let meta = metas.fresh(
        Value::Sort(level, SortClass::Any),
        MetaMode::Erased,
        Origin::CHECKER,
    );
    let goal = b.meta(meta.index());
    let term = b.decided(goal);
    let cx = b.take_cx();
    let (store, signature, _) = cx.into_parts();
    let cx = Cx::new(store, signature, metas);
    assert_eq!(has_unsolved_meta(&cx, term), Some(meta));
}

// ---- the passes of `check/` --------------------------------------------------

#[test]
fn the_type_of_a_decided_hole_is_its_goal() {
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let goal = g.le(1, 2);
    let mut levels = g.p.b.level_graph();
    let mut cx = g.p.b.take_cx();
    let mut locals = Locals::new();
    let found = ok(type_of(&mut cx, &mut levels, &mut locals, hole));
    let written = ok(quote(&mut cx, Lvl(0), &found, QuoteMode::Folded));
    assert_eq!(g.p.b.print_in(&cx, written), g.p.b.print_in(&cx, goal));
}

#[test]
fn the_goal_is_read_in_no_environment() {
    // The goal is closed, so the type of a hole under binders is the same
    // type it has anywhere else.
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let nat = g.p.nat_ty;
    let mut levels = g.p.b.level_graph();
    let mut cx = g.p.b.take_cx();
    let mut locals = Locals::new();
    let nat_value = ok(eval(&cx, &Env::empty(), nat));
    locals.push_bound(nat_value);
    let found = ok(type_of(&mut cx, &mut levels, &mut locals, hole));
    let written = ok(quote(&mut cx, Lvl(1), &found, QuoteMode::Folded));
    assert_eq!(g.p.b.print_in(&cx, written), "Le(1, 2)");
}

#[test]
fn a_decided_hole_always_ends() {
    // It holds a goal, which is a type and never runs, so it can never
    // hold an unbounded loop (lang.md 2.8).
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let info = CheckInfo::default();
    assert_eq!(
        ok(term_may_not_end(
            &g.p.b.store,
            &g.p.b.signature,
            &info,
            hole
        )),
        None
    );
}

#[test]
fn a_decided_hole_that_holds_a_spinner_in_its_goal_still_ends() {
    // The goal of a hole is a type, so what may not end is looked for in the
    // term around it and never inside it.
    let mut b = Builder::new();
    let sort = b.sort();
    let spinner = b.declare("spin", sort);
    let goal = b.global(spinner);
    let hole = b.decided(goal);
    let mut may_not_end = vec![false; spinner.index() as usize + 1];
    if let Some(slot) = may_not_end.get_mut(spinner.index() as usize) {
        *slot = true;
    }
    let info = CheckInfo {
        may_not_end,
        ..CheckInfo::default()
    };
    assert_eq!(
        ok(term_may_not_end(&b.store, &b.signature, &info, hole)),
        None
    );
}

#[test]
fn recursion_finds_no_call_in_a_decided_hole() {
    let mut g = Goals::new();
    let hole = g.hole(1, 2);
    let mut cx = g.p.b.take_cx();
    assert!(ok(check_term(&mut cx, &mut LevelGraph::new(), hole)).is_empty());
}

#[test]
fn positivity_finds_no_occurrence_in_a_decided_hole() {
    // A hole that stands in an index of a field type is no occurrence of the
    // type being defined, whatever its goal says.
    let mut b = Builder::new();
    let sort = b.sort();
    let param = b.erased("p", sort);
    let boxed = b.declare_type("Box", &[param], &[]);
    let d = b.declare_type("D", &[], &[]);
    let self_ty = b.type_con(d);
    let hole = b.decided(self_ty);
    let head = b.type_con(boxed);
    let field_ty = b.app(head, &[hole]);
    let field = b.binder(Mark::Many, "f", field_ty);
    let _ = b.declare_ctor(d, "d", &[field], &[]);
    let cx = b.take_cx();
    let mut info = CheckInfo::default();
    let errors = match positivity::check(&cx, &[d], &mut info) {
        Ok(errors) => errors,
        Err(error) => panic!("the core said: {error}"),
    };
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_decided_hole_the_store_does_not_hold_is_an_error_and_not_a_panic() {
    let mut b = Builder::new();
    let term = b.add(Term::Decided(DecidedId::new(9)));
    let mut levels = b.level_graph();
    let mut cx = b.take_cx();
    let mut locals = Locals::new();
    assert_eq!(
        type_of(&mut cx, &mut levels, &mut locals, term).err(),
        Some(CoreError::BadId)
    );
    // Evaluation never reads the goal, so it answers all the same.
    assert!(matches!(
        eval(&cx, &Env::empty(), term),
        Ok(Value::Rigid(Head::Decided(_), _))
    ));
}
