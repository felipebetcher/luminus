//! Unification on values built by hand with `lus_core::testing`.
//!
//! Every test writes the equation the elaborator would make, runs it through
//! [`Unifier`], and reads the solution back in the surface syntax.

use std::rc::Rc;

use lus_core::eval::{Cx, apply, eval};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaMode;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::Prelude;
use lus_core::value::{Elim, Env, Spine, Value};
use lus_elab::unify::{EndError, NoHoles, Unifier, UnifyAt, UnifyError};
use lus_term::error::CoreError;
use lus_term::ids::{Ix, Lvl, Mark, MetaId, Name, Origin, TermId};
use lus_term::term::{Binder, PiClass, Term, Written};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// An environment of `depth` variables: the context a term is read in.
fn context(region: &Region, depth: u32) -> Env<'_> {
    (0..depth).fold(Env::empty(), |env, level| {
        env.push(region, Value::var(Lvl(level)))
    })
}

/// The prelude, moved into a context, with the metavariables and the equations
/// of one definition.
struct Run<'r> {
    region: &'r Region,
    p: Prelude,
    cx: Cx<'r>,
    levels: LevelGraph,
    unifier: Unifier<'r>,
    /// The term `Natural`, which every binder a test makes is given as its type.
    nat: TermId,
}

impl<'r> Run<'r> {
    fn of(region: &'r Region, mut p: Prelude) -> Run<'r> {
        let levels = p.b.level_graph();
        let mut cx = p.b.take_cx(region);
        let nat = cx
            .store_mut()
            .add(Term::own_type_con(p.nat), Origin::CHECKER);
        let mut unifier = Unifier::new();
        unifier.begin_definition(&cx);
        Run {
            region,
            p,
            cx,
            levels,
            unifier,
            nat,
        }
    }

    /// The value of a term under `depth` fresh variables.
    fn value(&mut self, term: TermId, depth: u32) -> Value<'r> {
        ok(eval(&self.cx, &context(self.region, depth), term))
    }

    /// A fresh meta that is a function of one binder for each name, as the
    /// elaborator makes one.
    fn meta(&mut self, binders: &[&str], mode: MetaMode) -> MetaId {
        let ty = self.meta_type(binders);
        let meta = self.cx.metas_mut().fresh(ty, mode, Origin::CHECKER);
        // The elaborator announces every runtime meta where it makes it.
        if mode == MetaMode::Runtime {
            self.unifier.made_runtime(&self.cx, meta);
        }
        meta
    }

    /// The type of such a meta: a `Pi` of one `Natural` binder for each name, and
    /// `Natural` itself when there is none.
    fn meta_type(&mut self, binders: &[&str]) -> Value<'r> {
        let nat = self.nat;
        let written: Vec<Binder> = binders
            .iter()
            .map(|text| {
                Binder::new(
                    self.p.b.name(text),
                    nat,
                    Written::from_mark(Mark::Many),
                    false,
                )
            })
            .collect();
        let ty = if written.is_empty() {
            nat
        } else {
            let telescope = self.cx.store_mut().add_telescope(&written);
            self.cx
                .store_mut()
                .add(Term::Pi(telescope, nat, PiClass::Computed), Origin::CHECKER)
        };
        ok(eval(&self.cx, &Env::empty(), ty))
    }

    /// The meta applied to the variables at these levels, which is how the
    /// elaborator writes it into a term.
    fn applied(&self, meta: MetaId, levels: &[u32]) -> Value<'r> {
        if levels.is_empty() {
            return Value::Flex(meta, Spine::new());
        }
        let args = self
            .region
            .run(levels.iter().map(|&level| Value::var(Lvl(level))));
        Value::Flex(meta, Spine::one(Elim::App(args)))
    }

    /// Where an equation of a context of these names stands.
    fn at(&mut self, names: &[&str]) -> UnifyAt {
        let names: Vec<Name> = names.iter().map(|text| self.p.b.name(text)).collect();
        UnifyAt {
            origin: Origin(1),
            names: Rc::from(names),
        }
    }

    /// One equation.
    fn unify(
        &mut self,
        names: &[&str],
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<(), UnifyError<'r>> {
        let at = self.at(names);
        self.unifier.unify(
            &mut self.cx,
            &mut self.levels,
            at,
            Default::default(),
            left,
            right,
        )
    }

    /// One equation with a place of its own, so that an error says which of
    /// several equations it stands on.
    fn unify_at(
        &mut self,
        origin: Origin,
        names: &[&str],
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<(), UnifyError<'r>> {
        let at = UnifyAt {
            origin,
            ..self.at(names)
        };
        self.unifier.unify(
            &mut self.cx,
            &mut self.levels,
            at,
            Default::default(),
            left,
            right,
        )
    }

    /// One equation with a place of its own that has to hold or to wait.
    fn assert_unify_at(
        &mut self,
        origin: Origin,
        names: &[&str],
        left: &Value<'r>,
        right: &Value<'r>,
    ) {
        if let Err(error) = self.unify_at(origin, names, left, right) {
            panic!("the equation failed: {}", self.show_error(&error));
        }
    }

    /// One equation that has to hold or to wait.
    fn assert_unify(&mut self, names: &[&str], left: &Value<'r>, right: &Value<'r>) {
        if let Err(error) = self.unify(names, left, right) {
            panic!("the equation failed: {}", self.show_error(&error));
        }
    }

    /// The end of the definition, with no hole decided.
    fn end(&mut self) -> Result<(), EndError<'r>> {
        self.unifier
            .end_of_definition(&mut self.cx, &mut self.levels, &mut NoHoles)
    }

    /// The solution of a meta, in the surface syntax.
    fn solution(&mut self, meta: MetaId) -> String {
        let Some(solution) = self.cx.metas().lookup(meta).cloned() else {
            return "<unsolved>".to_string();
        };
        self.show(&solution, 0)
    }

    /// A value under `depth` binders, in the surface syntax.
    fn show(&mut self, value: &Value<'r>, depth: u32) -> String {
        let term = ok(quote(&mut self.cx, Lvl(depth), value, QuoteMode::Folded));
        self.p.b.print_in(&self.cx, term)
    }

    /// What a failed equation says, for a test that did not expect one.
    fn show_error(&mut self, error: &UnifyError<'r>) -> String {
        match error {
            UnifyError::Core(error) => error.to_string(),
            UnifyError::Mismatch(mismatch) => {
                let depth = mismatch.at.depth().0;
                let (left, right) = (mismatch.left, mismatch.right);
                format!(
                    "{} against {}",
                    self.show(&left, depth),
                    self.show(&right, depth)
                )
            }
        }
    }

    /// True when the meta has a solution.
    fn solved(&self, meta: MetaId) -> bool {
        self.cx.metas().is_solved(meta)
    }

    /// A meta the elaborator never announced, for the rule that covers one.
    fn unannounced(&mut self, binders: &[&str], mode: MetaMode) -> MetaId {
        let ty = self.meta_type(binders);
        self.cx.metas_mut().fresh(ty, mode, Origin::CHECKER)
    }

    /// Solves a meta of one binder with the identity, as something that is not
    /// `unify` would: no further pass over the waiting equations follows it.
    fn solve_with_identity(&mut self, meta: MetaId) {
        let nat = self.nat;
        let name = self.p.b.name("a");
        let binder = Binder::new(name, nat, Written::from_mark(Mark::Many), false);
        let telescope = self.cx.store_mut().add_telescope(&[binder]);
        let body = self.cx.store_mut().add(Term::Var(Ix(0)), Origin::CHECKER);
        let lam = self
            .cx
            .store_mut()
            .add(Term::Lam(telescope, body), Origin::CHECKER);
        let value = ok(eval(&self.cx, &Env::empty(), lam));
        ok(lus_core::meta::solve_with_value(&mut self.cx, meta, value));
    }
}

// ---- solving ----------------------------------------------------------------

#[test]
fn a_meta_applied_to_a_variable_is_the_identity() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[0]);
    run.assert_unify(&["x"], &left, &Value::var(Lvl(0)));
    assert_eq!(run.solution(meta), "function (a: Natural) { a; }");
    assert_eq!(run.unifier.postponed(), 0);
    assert!(run.end().is_ok());
}

#[test]
fn a_meta_whose_solution_uses_no_argument_is_a_constant() {
    let mut p = Prelude::new(true);
    let c = p.b.declare("c", p.nat_ty);
    let c = p.b.global(c);
    let region = Region::new();
    let mut run = Run::of(&region, p);
    let c = run.value(c, 0);
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[0]);
    run.assert_unify(&["x"], &left, &c);
    assert_eq!(run.solution(meta), "function (a: Natural) { c; }");
}

#[test]
fn a_solution_may_stand_under_binders_of_its_own() {
    let mut p = Prelude::new(true);
    // axiom f: function (x: Natural, y: Natural) -> Natural;
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let ty = p.b.pi(&[x, y], p.nat_ty);
    let f = p.b.declare("f", ty);
    // function (y: Natural) { f(x, y); }, with `x` the one variable of the context.
    let head = p.b.global(f);
    let outer = p.b.var(1);
    let inner = p.b.var(0);
    let call = p.b.app(head, &[outer, inner]);
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let lambda = p.b.lam(&[y], call);

    let region = Region::new();
    let mut run = Run::of(&region, p);
    let lambda = run.value(lambda, 1);
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[0]);
    run.assert_unify(&["x"], &left, &lambda);
    assert_eq!(
        run.solution(meta),
        "function (a: Natural) { function (y: Natural) { f(a, y); }; }"
    );
}

#[test]
fn a_solution_may_be_a_function_type_or_a_tuple_type() {
    let mut p = Prelude::new(true);
    // function (y: Natural) -> Natural, and tuple (first: Natural, second: Natural), both with
    // the variable of the context in them.
    let x = p.b.var(0);
    let y = p.b.binder(Mark::Many, "y", x);
    let x = p.b.var(1);
    let function_type = p.b.pi(&[y], x);
    let x = p.b.var(0);
    let first = p.b.binder(Mark::Many, "first", x);
    let x = p.b.var(1);
    let second = p.b.binder(Mark::Many, "second", x);
    let tuple_type = p.b.tuple_ty(&[first, second]);

    let region = Region::new();
    let mut run = Run::of(&region, p);
    let function_type = run.value(function_type, 1);
    let tuple_type = run.value(tuple_type, 1);
    let first_meta = run.meta(&["a"], MetaMode::Erased);
    let left = run.applied(first_meta, &[0]);
    run.assert_unify(&["x"], &left, &function_type);
    assert_eq!(
        run.solution(first_meta),
        "function (a: Natural) { function (y: a) -> a; }"
    );
    let second_meta = run.meta(&["a"], MetaMode::Erased);
    let left = run.applied(second_meta, &[0]);
    run.assert_unify(&["x"], &left, &tuple_type);
    assert_eq!(
        run.solution(second_meta),
        "function (a: Natural) { (first: a, second: a); }"
    );
}

#[test]
fn a_solution_may_be_a_match_that_is_stuck_on_a_variable() {
    let mut p = Prelude::new(true);
    // match x { zero => zero; succ(k) => k; }
    let scrutinee = p.b.var(0);
    let zero = p.b.ctor(p.zero);
    let field = p.b.var(0);
    let nat_ty = p.nat_ty;
    let (nat, zero_ctor, succ_ctor) = (p.nat, p.zero, p.succ);
    let matched = p.b.match_on(
        scrutinee,
        nat,
        nat_ty,
        &[(zero_ctor, zero), (succ_ctor, field)],
    );

    let region = Region::new();
    let mut run = Run::of(&region, p);
    let matched = run.value(matched, 1);
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[0]);
    run.assert_unify(&["x"], &left, &matched);
    assert_eq!(
        run.solution(meta),
        "function (a: Natural) { match a { zero => 0, successor(predecessor) => predecessor, }; }"
    );
}

// ---- the checks -------------------------------------------------------------

#[test]
fn a_meta_that_occurs_in_its_own_solution_waits() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[0]);
    // ?m x = succ(?m x)
    let bigger = Value::own_ctor(run.p.succ, region.run([left]));
    run.assert_unify(&["x"], &left, &bigger);
    assert!(!run.solved(meta));
    assert_eq!(run.unifier.postponed(), 1);
    // It waits on `?m`, and nothing showed it false, so the error is the meta
    // and not the equation (`lang.md` 2.3).
    assert!(matches!(run.end(), Err(EndError::Unsolved(left)) if left == meta));
}

#[test]
fn a_solution_that_would_mention_a_variable_the_meta_cannot_see_waits() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    // ?m y = x, where the meta is a function of `y` only.
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[1]);
    run.assert_unify(&["x", "y"], &left, &Value::var(Lvl(0)));
    assert!(!run.solved(meta));
    assert_eq!(run.unifier.postponed(), 1);
}

#[test]
fn an_unapplied_local_function_that_captured_too_much_waits() {
    let mut p = Prelude::new(true);
    // function spin(n: Natural) -> Natural { y; }, never applied. Under the context
    // [x, y] its body stands in the scope [x, y, n, spin], so `y` is index 2.
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let captured = p.b.var(2);
    let spin = p.b.fix(
        "spin",
        &[n],
        p.nat_ty,
        captured,
        lus_term::term::Unfold::Transparent,
    );

    let region = Region::new();
    let mut run = Run::of(&region, p);
    let spin = run.value(spin, 2);
    // ?m x = spin, where the meta is a function of `x` only. Forcing gives the
    // function back, so there is nothing more to look at and the equation
    // waits instead of asking a function of one binder for its body.
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[0]);
    run.assert_unify(&["x", "y"], &left, &spin);
    assert!(!run.solved(meta));
    assert_eq!(run.unifier.postponed(), 1);
}

#[test]
fn a_spine_that_is_not_distinct_variables_waits_and_another_equation_solves_it() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let meta = run.meta(&["a"], MetaMode::Runtime);
    // ?m zero = zero: the argument is no variable, so the equation waits.
    let zero = Value::Nat(region.nat(0u32.into()));
    let applied_to_zero = Value::Flex(meta, Spine::of(&region, &[Elim::App(region.run([zero]))]));
    run.assert_unify(&["x"], &applied_to_zero, &zero);
    assert_eq!(run.unifier.postponed(), 1);
    assert!(!run.solved(meta));
    // ?m x = x solves it, and the following pass discharges the first.
    let left = run.applied(meta, &[0]);
    run.assert_unify(&["x"], &left, &Value::var(Lvl(0)));
    assert_eq!(run.solution(meta), "function (a: Natural) { a; }");
    assert_eq!(run.unifier.postponed(), 0);
    assert!(run.end().is_ok());
}

#[test]
fn the_same_meta_twice_against_two_values_is_a_mismatch() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    // Pair(?m, ?m) against Pair(a, b): the first place solves ?m with `a`, and
    // the second then compares `a` with `b`.
    let meta = run.meta(&["p", "q"], MetaMode::Runtime);
    let applied = run.applied(meta, &[0, 1]);
    let left = Value::own_type_con(run.p.pair, region.run([applied, applied]));
    let right = Value::own_type_con(
        run.p.pair,
        region.run([Value::var(Lvl(0)), Value::var(Lvl(1))]),
    );
    let answer = run.unify(&["a", "b"], &left, &right);
    assert!(matches!(answer, Err(UnifyError::Mismatch(_))));
    assert_eq!(
        run.solution(meta),
        "function (p: Natural, q: Natural) { p; }"
    );
}

// ---- local definitions ------------------------------------------------------

#[test]
fn a_spine_variable_that_a_match_defined_is_still_a_variable() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    // In a branch, `n` at level 0 is `successor(k)` with `k` at level 1.
    let refined = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(1))]));
    run.cx.push_def(Lvl(0), refined);
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[0]);
    // ?m n = succ(n). The argument `n` is read as it stands, so the spine is a
    // pattern, and `n` inside the value becomes that binder and not `successor(k)`,
    // which the meta could not even mention.
    let successor = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(0))]));
    run.assert_unify(&["n", "k"], &left, &successor);
    assert_eq!(
        run.solution(meta),
        "function (a: Natural) { successor(a); }"
    );
}

#[test]
fn a_value_that_mentions_a_defined_variable_is_read_through_its_definition() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let refined = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(1))]));
    run.cx.push_def(Lvl(0), refined);
    // ?m k = n, where `n` is no binder of the meta but is `successor(k)` here.
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[1]);
    run.assert_unify(&["n", "k"], &left, &Value::var(Lvl(0)));
    assert_eq!(
        run.solution(meta),
        "function (a: Natural) { successor(a); }"
    );
}

#[test]
fn an_equation_that_waited_is_tried_again_under_the_definitions_it_was_made_with() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    // In a branch, `n` at level 0 is `successor(zero)`.
    let refined = Value::own_ctor(
        run.p.succ,
        region.run([Value::Nat(region.nat(0u32.into()))]),
    );
    run.cx.push_def(Lvl(0), refined);
    let meta = run.meta(&["a"], MetaMode::Runtime);
    // ?m zero = n: the argument is no variable, so it waits.
    let zero = Value::Nat(region.nat(0u32.into()));
    let applied_to_zero = Value::Flex(meta, Spine::of(&region, &[Elim::App(region.run([zero]))]));
    run.assert_unify(&["n", "k"], &applied_to_zero, &Value::var(Lvl(0)));
    assert_eq!(run.unifier.postponed(), 1);
    // The branch is left, and the definition with it.
    assert!(run.cx.pop_def());
    // ?m k = succ(k) solves the meta, and the equation that waited is tried
    // again with `n` defined once more: `successor(zero)` against `successor(zero)`.
    let left = run.applied(meta, &[1]);
    let successor = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(1))]));
    run.assert_unify(&["n", "k"], &left, &successor);
    assert_eq!(
        run.solution(meta),
        "function (a: Natural) { successor(a); }"
    );
    assert_eq!(run.unifier.postponed(), 0);
    assert!(run.end().is_ok());
}

// ---- two metas --------------------------------------------------------------

#[test]
fn of_two_metas_the_one_made_later_is_solved() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let older = run.meta(&["a"], MetaMode::Runtime);
    let newer = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(older, &[0]);
    let right = run.applied(newer, &[0]);
    run.assert_unify(&["x"], &left, &right);
    assert!(!run.solved(older));
    assert_eq!(run.solution(newer), "function (a: Natural) { ?0(a); }");
}

#[test]
fn the_other_meta_is_solved_when_the_scope_check_refuses_the_first() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    // ?m x y = ?n x, with ?n made later. Solving ?n would need `y`, which ?n
    // cannot see, so ?m is solved instead.
    let older = run.meta(&["p", "q"], MetaMode::Runtime);
    let newer = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(older, &[0, 1]);
    let right = run.applied(newer, &[0]);
    run.assert_unify(&["x", "y"], &left, &right);
    assert!(!run.solved(newer));
    assert_eq!(
        run.solution(older),
        "function (p: Natural, q: Natural) { ?1(p); }"
    );
}

// ---- the speculative attempt ------------------------------------------------

#[test]
fn the_speculative_attempt_never_solves_a_meta() {
    let mut p = Prelude::new(true);
    // f = function (a: Natural) { zero; }: a call of it says nothing about `a`.
    let a = p.b.binder(Mark::Many, "a", p.nat_ty);
    let ty = p.b.pi(&[a], p.nat_ty);
    let a = p.b.binder(Mark::Many, "a", p.nat_ty);
    let zero = p.b.ctor(p.zero);
    let body = p.b.lam(&[a], zero);
    let f = p.b.define("f", ty, body);
    let head = p.b.global(f);
    let meta_node = p.b.meta(0);
    let left = p.b.app(head, &[meta_node]);
    let head = p.b.global(f);
    let zero = p.b.ctor(p.zero);
    let right = p.b.app(head, &[zero]);

    let region = Region::new();
    let mut run = Run::of(&region, p);
    let meta = run.meta(&[], MetaMode::Runtime);
    assert_eq!(meta, MetaId::new(0));
    let (left, right) = (run.value(left, 0), run.value(right, 0));
    run.assert_unify(&[], &left, &right);
    // The two calls are equal once they are unfolded, and the meta the first
    // attempt met is left alone.
    assert!(!run.solved(meta));
    assert_eq!(run.unifier.postponed(), 0);
}

// ---- the pinned step --------------------------------------------------------

/// `natural_sum(?l, ?r)` against `natural_sum(a, b)`, with the metas in the mode the test
/// asks for. It is the equation the pinned step is for (`lang.md` 2.3).
fn stuck_calls_of_one_global(
    region: &Region,
    left_mode: MetaMode,
    right_mode: MetaMode,
) -> (Run<'_>, MetaId, MetaId, Value<'_>, Value<'_>) {
    let mut p = Prelude::new(true);
    // Under two binders, index 1 is the variable at level 0.
    let a = p.b.var(1);
    let b = p.b.var(0);
    let right = p.call(p.add, &[a, b]);
    let mut run = Run::of(region, p);
    let right = run.value(right, 2);
    let left_meta = run.meta(&["p", "q"], left_mode);
    let right_meta = run.meta(&["p", "q"], right_mode);
    let args = region.run([
        run.applied(left_meta, &[0, 1]),
        run.applied(right_meta, &[0, 1]),
    ]);
    // The call is built as a value, since its arguments are metas.
    let add = run.p.add;
    let head = run
        .cx
        .store_mut()
        .add(Term::own_global(add), Origin::CHECKER);
    let head = ok(eval(&run.cx, &Env::empty(), head));
    let call = ok(apply(&run.cx, head, args));
    (run, left_meta, right_meta, call, right)
}

#[test]
fn two_calls_of_one_global_with_erased_metas_are_solved_by_their_arguments_at_once() {
    let region = Region::new();
    let (mut run, left_meta, right_meta, left, right) =
        stuck_calls_of_one_global(&region, MetaMode::Erased, MetaMode::Erased);
    run.assert_unify(&["a", "b"], &left, &right);
    // Pattern unification alone cannot move, since the call is stuck on
    // `?l`; the arguments compared first-order solve both metas where the
    // equation would wait (`lang.md` 2.3).
    assert_eq!(run.unifier.postponed(), 0);
    assert!(run.end().is_ok());
    assert_eq!(
        run.solution(left_meta),
        "function (p: Natural, q: Natural) { p; }"
    );
    assert_eq!(
        run.solution(right_meta),
        "function (p: Natural, q: Natural) { q; }"
    );
}

/// Where each equation of the tests below stands, so that the error says
/// which one it is.
const STEP: Origin = Origin(7);
const HOLDS: Origin = Origin(8);
const FAILS: Origin = Origin(9);

#[test]
fn an_equation_that_fails_after_the_arguments_solve_stands_where_it_was_written() {
    let region = Region::new();
    let (mut run, left_meta, right_meta, left, right) =
        stuck_calls_of_one_global(&region, MetaMode::Erased, MetaMode::Erased);
    // Two equations wait first: a spine of numbers is no list of variables,
    // so pattern unification cannot move on either.
    let zero = Value::Nat(region.nat(0u32.into()));
    let numbers = region.run([zero, zero]);
    let left_at_numbers = Value::Flex(left_meta, Spine::of(&region, &[Elim::App(numbers)]));
    let right_at_numbers = Value::Flex(right_meta, Spine::of(&region, &[Elim::App(numbers)]));
    let one = Value::Nat(region.nat(1u32.into()));
    run.assert_unify_at(HOLDS, &["a", "b"], &right_at_numbers, &zero);
    run.assert_unify_at(FAILS, &["a", "b"], &left_at_numbers, &one);
    assert_eq!(run.unifier.postponed(), 2);
    // The two calls solve both metas by their arguments, the first of the
    // two becomes true and the second becomes false. What is reported is
    // that second equation: its own place, its own values, and the
    // difference the comparison found.
    match run.unify_at(STEP, &["a", "b"], &left, &right) {
        Err(UnifyError::Mismatch(mismatch)) => {
            assert_eq!(mismatch.at.origin, FAILS);
            assert_eq!(run.show(&mismatch.right.clone(), 2), "1");
            assert!(mismatch.found.is_some());
        }
        Err(other) => panic!(
            "the equation that failed should be the error: {}",
            run.show_error(&other)
        ),
        Ok(()) => panic!("the equation that failed should be the error"),
    }
}

#[test]
fn a_failure_among_the_equations_of_the_step_stands_where_the_step_stood() {
    // `natural_sum(?l, 0)` against `natural_sum(a, 1)`: the step replaces it by `?l = a`,
    // which solves, and `0 = 1`, which is false.
    let mut p = Prelude::new(true);
    let a = p.b.var(1);
    let one = p.b.nat_lit(1);
    let written = p.call(p.add, &[a, one]);
    let region = Region::new();
    let mut run = Run::of(&region, p);
    let right = run.value(written, 2);
    let meta = run.meta(&["p", "q"], MetaMode::Erased);
    let args = region.run([
        run.applied(meta, &[0, 1]),
        Value::Nat(region.nat(0u32.into())),
    ]);
    let add = run.p.add;
    let head = run
        .cx
        .store_mut()
        .add(Term::own_global(add), Origin::CHECKER);
    let head = ok(eval(&run.cx, &Env::empty(), head));
    let left = ok(apply(&run.cx, head, args));
    run.assert_unify_at(STEP, &["a", "b"], &left, &right);
    assert_eq!(run.unifier.postponed(), 1);
    // The equations of the arguments carry the place of the equation the step
    // started from, and the error names the argument that differs.
    match run.end() {
        Err(EndError::Mismatch(mismatch)) => {
            assert_eq!(mismatch.at.origin, STEP);
            assert_eq!(run.show(&mismatch.left.clone(), 2), "0");
            assert_eq!(run.show(&mismatch.right.clone(), 2), "1");
        }
        other => panic!(
            "the argument that differs should be the error: {}",
            ended(other)
        ),
    }
}

/// What the end of a definition answered, for a test that expected another
/// answer.
fn ended(answer: Result<(), EndError<'_>>) -> String {
    match answer {
        Ok(()) => "nothing".to_string(),
        Err(EndError::Mismatch(_)) => "a mismatch".to_string(),
        Err(EndError::Unsolved(meta)) => format!("?{} unsolved", meta.index()),
        Err(EndError::Core(error)) => error.to_string(),
    }
}

#[test]
fn the_pinned_step_is_not_taken_for_a_runtime_meta() {
    let region = Region::new();
    let (mut run, left_meta, right_meta, left, right) =
        stuck_calls_of_one_global(&region, MetaMode::Runtime, MetaMode::Runtime);
    run.assert_unify(&["a", "b"], &left, &right);
    assert_eq!(run.unifier.postponed(), 1);
    // The equation waits to the end, and what is reported there is the oldest
    // meta nothing solved.
    assert!(matches!(run.end(), Err(EndError::Unsolved(meta)) if meta == left_meta));
    assert!(!run.solved(left_meta));
    assert!(!run.solved(right_meta));
    // Both metas of the call are what it waits on.
    assert_eq!(run.unifier.waiting_on(left_meta).len(), 1);
    assert_eq!(run.unifier.waiting_on(right_meta).len(), 1);
}

#[test]
fn the_pinned_step_is_not_taken_when_one_unknown_of_the_equation_runs() {
    // `?l` runs and `?r` does not: the step would choose a value for `?l`
    // among several, so the equation does not take it (`lang.md` 2.3).
    let region = Region::new();
    let (mut run, left_meta, right_meta, left, right) =
        stuck_calls_of_one_global(&region, MetaMode::Runtime, MetaMode::Erased);
    run.assert_unify(&["a", "b"], &left, &right);
    assert_eq!(run.unifier.postponed(), 1);
    assert!(matches!(run.end(), Err(EndError::Unsolved(meta)) if meta == left_meta));
    assert!(!run.solved(left_meta));
    assert!(!run.solved(right_meta));
}

// ---- what a final pass catches ---------------------------------------------

#[test]
fn an_equation_that_became_true_is_found_true_at_the_end() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let meta = run.meta(&["a"], MetaMode::Runtime);
    // ?m zero = zero waits: the argument of the spine is no variable.
    let zero = Value::Nat(region.nat(0u32.into()));
    let applied_to_zero = Value::Flex(meta, Spine::of(&region, &[Elim::App(region.run([zero]))]));
    run.assert_unify(&["x"], &applied_to_zero, &zero);
    assert_eq!(run.unifier.postponed(), 1);
    // Something outside `unify` solves the meta with the identity, so no further pass
    // ran. The end has to try the equation again before it reports anything.
    run.solve_with_identity(meta);
    assert!(run.end().is_ok());
    assert_eq!(run.unifier.postponed(), 0);
}

#[test]
fn a_solution_that_is_a_local_function_is_convertible_with_it() {
    let mut p = Prelude::new(true);
    // function go(n: Natural) -> Natural { n; }, never applied. Its body stands under
    // [go's binder, go], so `n` is index 1.
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let body = p.b.var(1);
    let go = p.b.fix(
        "go",
        &[n],
        p.nat_ty,
        body,
        lus_term::term::Unfold::Transparent,
    );

    let region = Region::new();
    let mut run = Run::of(&region, p);
    let go = run.value(go, 1);
    let meta = run.meta(&["a"], MetaMode::Runtime);
    // ?m zero = go waits: the argument of the spine is no variable.
    let zero = Value::Nat(region.nat(0u32.into()));
    let applied_to_zero = Value::Flex(meta, Spine::of(&region, &[Elim::App(region.run([zero]))]));
    run.assert_unify(&["x"], &applied_to_zero, &go);
    // ?m x = go solves it. Renaming makes a new `FixId`, so the pass that
    // follows compares the solution with `go` itself.
    let left = run.applied(meta, &[0]);
    run.assert_unify(&["x"], &left, &go);
    assert!(run.solved(meta));
    assert_eq!(run.unifier.postponed(), 0);
    assert!(run.end().is_ok());
}

// ---- what a branch taught ---------------------------------------------------

#[test]
fn a_runtime_meta_made_outside_a_branch_is_not_solved_inside_it() {
    // In the branch, `b` at level 1 is `a` at level 0. `?m a b = successor(a)` and
    // `?m a b = successor(b)` are one equation there and two programs outside, so
    // a runtime meta made outside takes neither (`lang.md` 2.3).
    for level in [0u32, 1] {
        let region = Region::new();
        let mut run = Run::of(&region, Prelude::new(true));
        let meta = run.meta(&["p", "q"], MetaMode::Runtime);
        run.cx.push_def(Lvl(1), Value::var(Lvl(0)));
        let left = run.applied(meta, &[0, 1]);
        let successor = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(level))]));
        run.assert_unify(&["a", "b"], &left, &successor);
        assert!(!run.solved(meta));
        assert_eq!(run.unifier.postponed(), 1);
        assert!(run.cx.pop_def());
        assert!(matches!(run.end(), Err(EndError::Unsolved(open)) if open == meta));
    }
}

#[test]
fn a_runtime_meta_made_inside_a_branch_is_solved_in_it_and_after_it() {
    // Made inside and solved there: what it rests on is what it was made
    // under.
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    run.cx.push_def(Lvl(1), Value::var(Lvl(0)));
    let meta = run.meta(&["p", "q"], MetaMode::Runtime);
    let left = run.applied(meta, &[0, 1]);
    let successor = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(0))]));
    run.assert_unify(&["a", "b"], &left, &successor);
    assert_eq!(
        run.solution(meta),
        "function (p: Natural, q: Natural) { successor(p); }"
    );

    // Made inside and solved after the branch was left: leaving is fine.
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    run.cx.push_def(Lvl(1), Value::var(Lvl(0)));
    let meta = run.meta(&["p", "q"], MetaMode::Runtime);
    assert!(run.cx.pop_def());
    let left = run.applied(meta, &[0, 1]);
    let successor = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(0))]));
    run.assert_unify(&["a", "b"], &left, &successor);
    assert_eq!(
        run.solution(meta),
        "function (p: Natural, q: Natural) { successor(p); }"
    );
}

#[test]
fn an_erased_meta_is_solved_wherever_the_equation_stands() {
    // The same three places, with nothing that runs: an erased solution is
    // checked by the core where it stands, so no branch stops it.
    let places: [(bool, bool); 3] = [(false, true), (true, true), (true, false)];
    for (inside_when_made, inside_when_solved) in places {
        let region = Region::new();
        let mut run = Run::of(&region, Prelude::new(true));
        if inside_when_made {
            run.cx.push_def(Lvl(1), Value::var(Lvl(0)));
        }
        let meta = run.meta(&["p", "q"], MetaMode::Erased);
        if inside_when_made && !inside_when_solved {
            assert!(run.cx.pop_def());
        }
        if !inside_when_made && inside_when_solved {
            run.cx.push_def(Lvl(1), Value::var(Lvl(0)));
        }
        let left = run.applied(meta, &[0, 1]);
        let successor = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(0))]));
        run.assert_unify(&["a", "b"], &left, &successor);
        assert_eq!(
            run.solution(meta),
            "function (p: Natural, q: Natural) { successor(p); }"
        );
    }
}

#[test]
fn a_runtime_meta_nobody_announced_is_solved_only_under_no_definition() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let quiet = run.unannounced(&["p", "q"], MetaMode::Runtime);
    run.cx.push_def(Lvl(1), Value::var(Lvl(0)));
    let left = run.applied(quiet, &[0, 1]);
    let successor = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(0))]));
    run.assert_unify(&["a", "b"], &left, &successor);
    assert!(!run.solved(quiet));
    // With no definition in force there is nothing a solution could rest on.
    assert!(run.cx.pop_def());
    let left = run.applied(quiet, &[0, 1]);
    run.assert_unify(&["a", "b"], &left, &successor);
    assert_eq!(
        run.solution(quiet),
        "function (p: Natural, q: Natural) { successor(p); }"
    );
}

// ---- the order of the errors ------------------------------------------------

#[test]
fn an_equation_that_only_waits_is_reported_as_the_meta_it_waits_on() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    // A meta that nothing will solve, made first.
    let alone = run.meta(&["a"], MetaMode::Runtime);
    // An equation that cannot be solved and cannot fail: the scope check.
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[1]);
    run.assert_unify(&["x", "y"], &left, &Value::var(Lvl(0)));
    // Nothing showed the equation false, so it is no mismatch of its own: the
    // error is the oldest meta nothing solved (`lang.md` 2.3).
    match run.end() {
        Err(EndError::Unsolved(reported)) => assert_eq!(reported, alone),
        _ => panic!("a meta nothing solved should be reported"),
    }
    // The equations are still there, for the note under LUS2002.
    assert_eq!(run.unifier.postponed(), 1);
    let waiting = run.unifier.waiting_on(meta);
    assert_eq!(waiting.len(), 1);
    assert_eq!(waiting[0].at.origin, Origin(1));
    assert!(waiting[0].found.is_none());
    // The other meta is in no equation, so nothing waits on it.
    assert!(run.unifier.waiting_on(alone).is_empty());
}

#[test]
fn waiting_on_lists_the_equations_of_that_meta_and_no_other() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let first = run.meta(&["a"], MetaMode::Runtime);
    let second = run.meta(&["a"], MetaMode::Runtime);
    // Two equations that wait, one on each meta: the scope check refuses both.
    let left = run.applied(first, &[1]);
    run.assert_unify(&["x", "y"], &left, &Value::var(Lvl(0)));
    let left = run.applied(second, &[1]);
    let successor = Value::own_ctor(run.p.succ, region.run([Value::var(Lvl(0))]));
    run.assert_unify(&["x", "y"], &left, &successor);
    assert_eq!(run.unifier.postponed(), 2);
    assert!(matches!(run.end(), Err(EndError::Unsolved(meta)) if meta == first));

    // Each meta gets its own equation and not the other one's.
    let waiting = run.unifier.waiting_on(first);
    assert_eq!(waiting.len(), 1);
    assert!(matches!(waiting[0].right, Value::Rigid(..)));
    let waiting = run.unifier.waiting_on(second);
    assert_eq!(waiting.len(), 1);
    assert!(matches!(waiting[0].right, Value::Ctor(..)));
}

#[test]
fn an_equation_found_different_when_it_was_tried_again_is_the_mismatch() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let meta = run.meta(&["a"], MetaMode::Runtime);
    // ?m zero = succ(zero) waits: the argument of the spine is no variable.
    let zero = Value::Nat(region.nat(0u32.into()));
    let applied_to_zero = Value::Flex(meta, Spine::of(&region, &[Elim::App(region.run([zero]))]));
    let one = Value::own_ctor(run.p.succ, region.run([zero]));
    run.assert_unify(&["x"], &applied_to_zero, &one);
    assert_eq!(run.unifier.postponed(), 1);
    // ?m x = x solves the meta, and the following pass finds the first
    // equation false: `zero` against `successor(zero)`.
    let left_meta = meta;
    let left = run.applied(meta, &[0]);
    let answer = run.unify(&["x"], &left, &Value::var(Lvl(0)));
    match answer {
        Err(UnifyError::Mismatch(mismatch)) => {
            // The error is the equation that waited, with its own values and
            // the sub-values the comparison that failed found.
            assert_eq!(run.show(&mismatch.right.clone(), 1), "successor(0)");
            assert!(matches!(mismatch.left, Value::Flex(meta, _) if meta == left_meta));
            assert!(mismatch.found.is_some());
        }
        _ => panic!("the equation that was tried again should be the mismatch"),
    }
}

#[test]
fn a_meta_that_nothing_solved_is_reported_oldest_first() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let first = run.meta(&["a"], MetaMode::Runtime);
    let second = run.meta(&["a"], MetaMode::Runtime);
    // The second one is solved, so the first is what is left.
    let left = run.applied(second, &[0]);
    run.assert_unify(&["x"], &left, &Value::var(Lvl(0)));
    match run.end() {
        Err(EndError::Unsolved(meta)) => assert_eq!(meta, first),
        _ => panic!("the meta nothing solved should be reported"),
    }
}

#[test]
fn a_definition_that_solved_everything_ends_with_no_error() {
    let region = Region::new();
    let mut run = Run::of(&region, Prelude::new(true));
    let meta = run.meta(&["a"], MetaMode::Runtime);
    let left = run.applied(meta, &[0]);
    run.assert_unify(&["x"], &left, &Value::var(Lvl(0)));
    assert!(run.end().is_ok());
    // A second definition starts with nothing waiting and counts its own metas.
    run.unifier.begin_definition(&run.cx);
    assert_eq!(run.unifier.postponed(), 0);
    assert!(run.end().is_ok());
}

// ---- depth ------------------------------------------------------------------

#[test]
fn a_deep_value_is_renamed_without_touching_the_stack_limit() {
    lus_testkit::with_big_stack(|| {
        let mut p = Prelude::new(true);
        // succ(succ(... x)), which stays a chain of constructors because `x`
        // is no closed number.
        let mut term = p.b.var(0);
        for _ in 0..2_000 {
            term = p.successor(term);
        }
        let region = Region::new();
        let mut run = Run::of(&region, p);
        let deep = run.value(term, 1);
        let meta = run.meta(&["a"], MetaMode::Runtime);
        let left = run.applied(meta, &[0]);
        run.assert_unify(&["x"], &left, &deep);
        assert!(run.solved(meta));
    });
}
