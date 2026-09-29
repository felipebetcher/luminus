//! Conversion, on values built by hand
//! with `lus_core::testing`.
//!
//! The snapshots are under `tests/snapshots/conv/`. Run the tests with
//! `LUS_BLESS=1` to write them.

use std::path::PathBuf;

use lus_core::conv::{Conv, ConvAt, ConvMode, FlexHandler, NoSolving, Step, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, apply, eval, force};
use lus_core::ids::{CtorId, FixId, GlobalId, Lvl, Mark, MetaId, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaMode;
use lus_core::nat::BigUint;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, FixKind, LendKind, Place, SortClass, Term, Unfold, Written};
use lus_core::testing::{Arm, Memory, Prelude};
use lus_core::value::{Args, Elim, Env, Head, Spine, UnfoldHead, Value};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A small number as the big integer a closed `Nat` is kept in.
fn big(value: u64) -> BigUint {
    BigUint::from(value)
}

/// An environment of `depth` variables: the context a term is read in.
fn context(depth: u32) -> Env {
    (0..depth).fold(Env::empty(), |env, level| env.push(Value::var(Lvl(level))))
}

/// A run of values, as one shared list.
fn args(values: Vec<Value>) -> Args {
    Args::from(values)
}

/// A length as a `u32`. A test never makes more of anything than that.
fn index(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

/// A comparison under `depth` binders, in `Full` mode, made by the checker.
fn at(depth: u32) -> ConvAt {
    ConvAt {
        depth: Lvl(depth),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    }
}

/// What kind of answer a comparison gave, which is what symmetry is about.
fn kind(answer: &Conv) -> &'static str {
    match answer {
        Conv::Equal => "equal",
        Conv::Different { .. } => "different",
        Conv::Stuck(_) => "stuck",
    }
}

/// The prelude, moved into a context, with a level graph that holds the levels
/// it handed out. Terms are built before this and compared after.
struct Run {
    p: Prelude,
    cx: Cx,
    levels: LevelGraph,
}

impl Run {
    fn of(mut p: Prelude) -> Run {
        let levels = p.b.level_graph();
        let cx = p.b.take_cx();
        Run { p, cx, levels }
    }

    /// The value of a term under `depth` fresh variables.
    fn value(&mut self, term: TermId, depth: u32) -> Value {
        ok(eval(&self.cx, &context(depth), term))
    }

    /// Whether two values are the same, with nothing solving metas.
    fn convert(&mut self, depth: u32, left: &Value, right: &Value) -> Conv {
        ok(self.try_convert(depth, left, right))
    }

    fn try_convert(&mut self, depth: u32, left: &Value, right: &Value) -> Result<Conv, CoreError> {
        convert(
            &mut self.cx,
            &mut self.levels,
            at(depth),
            left,
            right,
            &mut NoSolving,
        )
    }

    /// The two directions of one comparison. They must agree, which is what
    /// makes conversion a relation and not a procedure.
    fn both_ways(&mut self, depth: u32, left: &Value, right: &Value) -> &'static str {
        let there = self.convert(depth, left, right);
        let back = self.convert(depth, right, left);
        assert_eq!(kind(&there), kind(&back), "the two directions do not agree");
        kind(&there)
    }

    /// A value in the surface syntax, under `depth` binders.
    fn show(&mut self, value: &Value, depth: u32) -> String {
        let term = ok(quote(&mut self.cx, Lvl(depth), value, QuoteMode::Folded));
        self.p.b.print_in(&self.cx, term)
    }

    /// A difference written out: where it is, and the two values there.
    fn difference(&mut self, answer: &Conv, depth: u32) -> String {
        match answer {
            Conv::Different {
                left,
                right,
                path,
                under,
            } => {
                let steps: Vec<String> = path.iter().map(Step::to_string).collect();
                let (left, right) = (left.clone(), right.clone());
                // The two sub-values stand under the binders the comparison
                // went under, so they are quoted there and nowhere else.
                let deeper = depth + index(under.len());
                format!(
                    "at {}\n  left:  {}\n  right: {}",
                    if steps.is_empty() {
                        "the value itself".to_string()
                    } else {
                        steps.join(", then ")
                    },
                    self.show(&left, deeper),
                    self.show(&right, deeper),
                )
            }
            other => kind(other).to_string(),
        }
    }
}

// ---- a handler that solves --------------------------------------------------

/// A handler that solves `?m` applied to the variables of its own context, in
/// order, by the identity substitution: the solution is the other side under
/// one binder for each of them. It proves that the shape of `convert` carries
/// a handler that writes; the elaborator's unifier does the real thing, with
/// an occurs check, a scope check and a renaming.
struct SolveIdentity {
    /// The type every binder of a solution is given. Nothing in the core reads
    /// it, and the elaborator has the real one.
    ty: TermId,
    /// The metas this handler solved, in order.
    solved: Vec<MetaId>,
}

impl FlexHandler for SolveIdentity {
    fn flex(
        &mut self,
        cx: &mut Cx,
        at: ConvAt,
        flexible: (MetaId, &Spine),
        other: &Value,
    ) -> Result<Option<Conv>, CoreError> {
        // The speculative attempt may be thrown away, so nothing is solved in
        // it.
        if at.mode == ConvMode::Rigid {
            return Ok(None);
        }
        let (meta, depth) = (flexible.0, at.depth);
        let [Elim::App(spine)] = flexible.1.as_slice() else {
            return Ok(None);
        };
        if spine.len() as u32 != depth.0 {
            return Ok(None);
        }
        for (place, argument) in spine.iter().enumerate() {
            let level = Lvl(place as u32);
            match force(cx, argument.clone())? {
                Value::Rigid(Head::Var(found), rest) if rest.is_empty() && found == level => {}
                _ => return Ok(None),
            }
        }
        let body = quote(cx, depth, other, QuoteMode::Folded)?;
        let binders: Vec<Binder> = (0..depth.0)
            .map(|_| Binder::new(Name(0), self.ty, Written::from_mark(Mark::Many), false))
            .collect();
        let telescope = cx.store_mut().add_telescope(&binders);
        let lam = cx
            .store_mut()
            .add(Term::Lam(telescope, body), Origin::CHECKER);
        let solution = eval(cx, &Env::empty(), lam)?;
        cx.metas_mut().solve(meta, solution)?;
        self.solved.push(meta);
        Ok(Some(Conv::Equal))
    }
}

/// A handler that solves a meta applied to nothing, by the other side itself,
/// and remembers every call it was made and in which mode.
struct SolveBare {
    /// Every call: the meta, and whether the comparison was speculative.
    calls: Vec<(MetaId, ConvMode)>,
}

impl SolveBare {
    /// The metas it was asked about outside a speculative attempt.
    fn asked_in_full(&self) -> Vec<MetaId> {
        self.calls
            .iter()
            .filter(|(_, mode)| *mode == ConvMode::Full)
            .map(|(meta, _)| *meta)
            .collect()
    }
}

impl FlexHandler for SolveBare {
    fn flex(
        &mut self,
        cx: &mut Cx,
        at: ConvAt,
        flexible: (MetaId, &Spine),
        other: &Value,
    ) -> Result<Option<Conv>, CoreError> {
        self.calls.push((flexible.0, at.mode));
        if at.mode == ConvMode::Rigid || !flexible.1.is_empty() {
            return Ok(None);
        }
        cx.metas_mut().solve(flexible.0, other.clone())?;
        Ok(Some(Conv::Equal))
    }
}

// ---- functions --------------------------------------------------------------

#[test]
fn terms_that_differ_only_in_their_names_are_equal() {
    let mut p = Prelude::new(true);
    // function (x: Nat, y: Nat) { x; } against the same with other names.
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let body = p.b.var(1);
    let left = p.b.lam(&[x, y], body);
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::Many, "second", p.nat_ty);
    let body = p.b.var(1);
    let right = p.b.lam(&[first, second], body);
    let mut run = Run::of(p);
    let (left, right) = (run.value(left, 0), run.value(right, 0));
    assert_eq!(run.both_ways(0, &left, &right), "equal");
}

#[test]
fn a_function_is_equal_to_its_eta_expansion_both_ways() {
    let mut p = Prelude::new(true);
    // axiom f: function (x: Nat) -> Nat;
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let ty = p.b.pi(&[x], p.nat_ty);
    let f = p.b.declare("f", ty);
    let bare = p.b.global(f);
    // function (x: Nat) { f(x); }
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let argument = p.b.var(0);
    let call = p.b.app(bare, &[argument]);
    let expanded = p.b.lam(&[x], call);
    // function (x: Nat) { f(succ(x)); }, which is another function.
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let argument = p.b.var(0);
    let bigger = p.successor(argument);
    let call = p.b.app(bare, &[bigger]);
    let other = p.b.lam(&[x], call);

    let mut run = Run::of(p);
    let (bare, expanded, other) = (
        run.value(bare, 0),
        run.value(expanded, 0),
        run.value(other, 0),
    );
    assert_eq!(run.both_ways(0, &expanded, &bare), "equal");
    assert_eq!(run.both_ways(0, &other, &bare), "different");
}

#[test]
fn an_unapplied_local_function_is_a_function() {
    let mut p = Prelude::new(true);
    // function again(m: Nat) -> Nat { m; }, never applied. Its body stands
    // under [m, again], so `m` is index 1.
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let body = p.b.var(1);
    let again = p.b.fix("again", &[m], p.nat_ty, body, Unfold::Transparent);
    // function (m: Nat) { m; }
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[m], body);
    // function (m: Nat) { succ(m); }
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let body = p.b.var(0);
    let body = p.successor(body);
    let bigger = p.b.lam(&[m], body);

    let mut run = Run::of(p);
    let (again, identity, bigger) = (
        run.value(again, 0),
        run.value(identity, 0),
        run.value(bigger, 0),
    );
    assert!(
        matches!(again, Value::Unfold(..)),
        "an unapplied local function is a glued value: {again:?}"
    );
    assert_eq!(run.both_ways(0, &again, &identity), "equal");
    assert_eq!(run.both_ways(0, &again, &bigger), "different");
    // And against itself, where no body has to run.
    assert_eq!(run.both_ways(0, &again, &again), "equal");
}

#[test]
fn two_opaque_local_functions_compare_what_they_captured() {
    let mut p = Prelude::new(true);
    // function spin(n: Nat) -> Nat unbounded { spin(m); }, where `m` comes
    // from outside. Its body stands under [m, n, spin], so `m` is index 2. An
    // `unbounded` loop never unfolds, so the body never runs here.
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let itself = p.b.var(0);
    let captured = p.b.var(2);
    let body = p.b.app(itself, &[captured]);
    let spin = p.b.fix("spin", &[n], p.nat_ty, body, Unfold::Opaque);

    let mut run = Run::of(p);
    let here = ok(eval(&run.cx, &Env::empty().push(Value::var(Lvl(0))), spin));
    let there = ok(eval(&run.cx, &Env::empty().push(Value::Nat(big(7))), spin));
    assert!(
        matches!(here, Value::Rigid(Head::Fix(..), _)),
        "an unbounded loop stays rigid: {here:?}"
    );
    assert_eq!(run.both_ways(1, &here, &here), "equal");
    // Eta applies both, and what is left is the two heads and what they hold.
    let answer = run.convert(1, &here, &there);
    match &answer {
        Conv::Different { path, .. } => assert_eq!(
            path.as_slice(),
            [Step::Result, Step::Scrutinee, Step::Captured(0)]
        ),
        other => panic!("{}", kind(other)),
    }
    assert_eq!(run.both_ways(1, &here, &there), "different");
}

// ---- local functions --------------------------------------------------------

/// What a test's local function is made of. Its body stands under the binder
/// and then the function itself, so in the body `go` is index 0,
/// `n` is index 1, and a variable of the context around it is index 2.
struct Local<'a> {
    name: &'a str,
    kind: FixKind,
    mark: Mark,
    binder: TermId,
    body: TermId,
    unfold: Unfold,
}

impl Local<'_> {
    /// `function go(* n: Nat) -> Nat { body; }`, transparent.
    fn new(nat_ty: TermId, body: TermId) -> Local<'static> {
        Local {
            name: "go",
            kind: FixKind::Function,
            mark: Mark::Many,
            binder: nat_ty,
            body,
            unfold: Unfold::Transparent,
        }
    }
}

/// The term of such a function. Every call makes a new `FixId`, as `quote`
/// and its renaming do.
fn local(p: &mut Prelude, it: Local<'_>) -> TermId {
    let binder = p.b.binder(it.mark, "n", it.binder);
    let result = p.nat_ty;
    p.b.fix_of_kind(it.name, it.kind, &[binder], result, it.body, it.unfold)
}

/// The id of a local function value, glued or stuck.
fn fix_id(value: &Value) -> Option<FixId> {
    match value {
        Value::Unfold(UnfoldHead::Fix(id, _), _, _) => Some(*id),
        Value::Rigid(Head::Fix(id, _), _) => Some(*id),
        _ => None,
    }
}

#[test]
fn a_local_function_is_equal_to_its_own_quotation() {
    for unfold in [Unfold::Transparent, Unfold::Opaque] {
        let mut p = Prelude::new(true);
        // function go(n: Nat) -> Nat { go(k); }: it calls itself, and `k` is
        // a variable of the context it was written in.
        let itself = p.b.var(0);
        let captured = p.b.var(2);
        let body = p.b.app(itself, &[captured]);
        let nat_ty = p.nat_ty;
        let it = Local {
            unfold,
            ..Local::new(nat_ty, body)
        };
        let term = local(&mut p, it);

        let mut run = Run::of(p);
        // One variable stands in the context: `k`.
        let value = run.value(term, 1);
        let quoted = ok(quote(&mut run.cx, Lvl(1), &value, QuoteMode::Folded));
        let again = ok(eval(&run.cx, &context(1), quoted));
        // The copy is another term, so an id is no answer by itself.
        assert!(fix_id(&value).is_some(), "{value:?}");
        assert_ne!(fix_id(&value), fix_id(&again), "the copy kept the id");

        let before = run.cx.forces();
        assert_eq!(run.both_ways(1, &value, &again), "equal");
        // Comparing the two never runs the recursive body.
        assert_eq!(run.cx.forces(), before, "it unfolded a recursive function");
    }
}

#[test]
fn two_local_functions_that_differ_in_what_they_hold_are_different() {
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let other = p.b.declare("Other", sort);
    let other_ty = p.b.global(other);
    let body = p.b.var(1);
    let inner = p.b.var(1);
    let other_body = p.successor(inner);
    // Every one of these is `unbounded` but the last, so nothing unfolds and
    // what comes out is the structural answer. The body calls nothing, so the
    // one that does unfold ends.
    let opaque = |body| Local {
        unfold: Unfold::Opaque,
        ..Local::new(nat_ty, body)
    };
    let it = opaque(body);
    let plain = local(&mut p, it);
    let it = opaque(body);
    let same = local(&mut p, it);
    let it = opaque(other_body);
    let by_body = local(&mut p, it);
    let it = Local {
        binder: other_ty,
        ..opaque(body)
    };
    let by_binder = local(&mut p, it);
    let it = Local {
        mark: Mark::One,
        ..opaque(body)
    };
    let by_mark = local(&mut p, it);
    let it = Local {
        kind: FixKind::Loop,
        ..opaque(body)
    };
    let by_kind = local(&mut p, it);
    let it = Local {
        name: "other",
        ..opaque(body)
    };
    let by_name = local(&mut p, it);
    let it = Local::new(nat_ty, body);
    let by_unfold = local(&mut p, it);

    let mut run = Run::of(p);
    let plain = run.value(plain, 0);
    for (label, term) in [
        ("the same parts under another id", same),
        ("the name, which no rule reads", by_name),
    ] {
        let other = run.value(term, 0);
        assert_ne!(fix_id(&plain), fix_id(&other), "{label}");
        assert_eq!(run.both_ways(0, &plain, &other), "equal", "{label}");
    }
    for (label, term) in [
        ("the body", by_body),
        ("the type of a binder", by_binder),
        ("the mark of a binder", by_mark),
        ("the kind", by_kind),
        ("whether it unfolds", by_unfold),
    ] {
        let other = run.value(term, 0);
        assert_eq!(run.both_ways(0, &plain, &other), "different", "{label}");
    }
}

#[test]
fn two_local_functions_that_captured_other_values_are_different() {
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    // function go(n: Nat) -> Nat unbounded { succ(k); }: it reads `k` from
    // the context around it and calls nothing.
    let captured = p.b.var(2);
    let body = p.successor(captured);
    let it = Local {
        unfold: Unfold::Opaque,
        ..Local::new(nat_ty, body)
    };
    let one = local(&mut p, it);
    let it = Local {
        unfold: Unfold::Opaque,
        ..Local::new(nat_ty, body)
    };
    let two = local(&mut p, it);

    let mut run = Run::of(p);
    let here = ok(eval(&run.cx, &context(1), one));
    let same = ok(eval(&run.cx, &context(1), two));
    let there = ok(eval(&run.cx, &Env::empty().push(Value::Nat(big(7))), two));
    assert_ne!(fix_id(&here), fix_id(&same));
    assert_eq!(run.both_ways(1, &here, &same), "equal");
    assert_eq!(run.both_ways(1, &here, &there), "different");
}

#[test]
fn two_local_functions_that_are_equal_only_after_unfolding_still_are() {
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    // function go(n) { succ(n); } against function go(n) { add(1, n); }.
    let n = p.b.var(1);
    let succ_body = p.successor(n);
    let one = p.b.nat_lit(1);
    let n = p.b.var(1);
    let add_body = p.call(p.add, &[one, n]);
    let it = Local::new(nat_ty, succ_body);
    let left = local(&mut p, it);
    let it = Local::new(nat_ty, add_body);
    let right = local(&mut p, it);

    let mut run = Run::of(p);
    let (left, right) = (run.value(left, 0), run.value(right, 0));
    let before = run.cx.forces();
    assert_eq!(run.both_ways(0, &left, &right), "equal");
    assert!(
        run.cx.forces() > before,
        "the structural attempt should have failed and unfolded"
    );
}

// ---- two lambdas ------------------------------------------------------------

/// `function (<binder>) { <body> }` with one binder, whose body is built under
/// it.
fn lam_of(p: &mut Prelude, binder: Binder, body: impl FnOnce(&mut Prelude) -> TermId) -> TermId {
    let body = body(p);
    p.b.lam(&[binder], body)
}

/// The path of a difference.
fn path_of(answer: &Conv) -> Vec<Step> {
    match answer {
        Conv::Different { path, .. } => path.clone(),
        other => panic!("{}", kind(other)),
    }
}

#[test]
fn two_lambdas_whose_binders_differ_only_in_a_mark_are_different() {
    // `lang.md` 2.3: "A binder carries its mark (1.1), so `function (1 x:
    // Nat) { x }` and `function (* x: Nat) { x }` are two functions."
    let mut p = Prelude::new(true);
    let owned = p.b.binder(Mark::One, "x", p.nat_ty);
    let owned = lam_of(&mut p, owned, |p| p.b.var(0));
    let copied = p.b.binder(Mark::Many, "x", p.nat_ty);
    let copied = lam_of(&mut p, copied, |p| p.b.var(0));
    let erased = p.b.binder(Mark::Erased, "x", p.nat_ty);
    let erased = lam_of(&mut p, erased, |p| p.b.var(0));

    let mut run = Run::of(p);
    let (owned, copied, erased) = (
        run.value(owned, 0),
        run.value(copied, 0),
        run.value(erased, 0),
    );
    assert_eq!(run.both_ways(0, &owned, &copied), "different");
    assert_eq!(run.both_ways(0, &copied, &erased), "different");
    // The difference is at the binder, and not in the body.
    let answer = run.convert(0, &owned, &copied);
    assert_eq!(path_of(&answer), vec![Step::Binder(0)]);
}

#[test]
fn two_lambdas_whose_binders_differ_only_in_the_implicit_flag_are_different() {
    // `lang.md` 2.3: "Two lambdas are the same function when their binders
    // are the same, mark for mark, type for type, implicit for implicit".
    let mut p = Prelude::new(true);
    let explicit = p.b.binder(Mark::Many, "x", p.nat_ty);
    let explicit = lam_of(&mut p, explicit, |p| p.b.var(0));
    let implicit = p.b.implicit(Mark::Many, "x", p.nat_ty);
    let implicit = lam_of(&mut p, implicit, |p| p.b.var(0));

    let mut run = Run::of(p);
    let (explicit, implicit) = (run.value(explicit, 0), run.value(implicit, 0));
    assert_eq!(run.both_ways(0, &explicit, &implicit), "different");
    let answer = run.convert(0, &explicit, &implicit);
    assert_eq!(path_of(&answer), vec![Step::Binder(0)]);
}

#[test]
fn two_lambdas_whose_binders_differ_only_in_a_type_are_different() {
    // `lang.md` 2.3: "Two lambdas are the same function when their binders
    // are the same, mark for mark, type for type, implicit for implicit".
    // Every body throws its binders away, so only the types tell them apart.
    let mut p = Prelude::new(true);
    let of_nat = p.b.binder(Mark::Erased, "x", p.nat_ty);
    let of_nat = lam_of(&mut p, of_nat, |p| p.b.nat_lit(0));
    let sort = p.b.sort();
    let of_type = p.b.binder(Mark::Erased, "x", sort);
    let of_type = lam_of(&mut p, of_type, |p| p.b.nat_lit(0));
    // Two binders, where the second one's type reads the first on one side.
    let sort = p.b.sort();
    let a = p.b.binder(Mark::Erased, "a", sort);
    let of_a = p.b.var(0);
    let b = p.b.binder(Mark::Erased, "b", of_a);
    let body = p.b.nat_lit(0);
    let reads_a = p.b.lam(&[a, b], body);
    let a = p.b.binder(Mark::Erased, "a", sort);
    let b = p.b.binder(Mark::Erased, "b", p.nat_ty);
    let body = p.b.nat_lit(0);
    let of_nat_after = p.b.lam(&[a, b], body);
    let a = p.b.binder(Mark::Erased, "c", sort);
    let of_c = p.b.var(0);
    let b = p.b.binder(Mark::Erased, "d", of_c);
    let body = p.b.nat_lit(0);
    let renamed = p.b.lam(&[a, b], body);

    let mut run = Run::of(p);
    let (of_nat, of_type) = (run.value(of_nat, 0), run.value(of_type, 0));
    assert_eq!(run.both_ways(0, &of_nat, &of_type), "different");
    let answer = run.convert(0, &of_nat, &of_type);
    assert_eq!(path_of(&answer), vec![Step::Binder(0)]);

    let (reads_a, of_nat_after, renamed) = (
        run.value(reads_a, 0),
        run.value(of_nat_after, 0),
        run.value(renamed, 0),
    );
    assert_eq!(run.both_ways(0, &reads_a, &of_nat_after), "different");
    let answer = run.convert(0, &reads_a, &of_nat_after);
    assert_eq!(path_of(&answer), vec![Step::Binder(1)]);
    // The type of the second binder stands under the first.
    assert_eq!(under_of(&run, &answer), vec!["a".to_string()]);
    // Each type is read under the binders before it, the same fresh variables
    // on both sides, so the same telescope with other names is the same.
    assert_eq!(run.both_ways(0, &reads_a, &renamed), "equal");
}

#[test]
fn two_lambdas_with_the_same_binders_and_convertible_bodies_are_equal() {
    // `lang.md` 2.3: "and their bodies are the same under the same
    // variables". `add(zero, x)` is `x` once it runs; the names are not
    // compared.
    let mut p = Prelude::new(true);
    let add = p.add;
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let sum = lam_of(&mut p, x, |p| {
        let zero = p.b.ctor(p.zero);
        let x = p.b.var(0);
        p.call(add, &[zero, x])
    });
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let bare = lam_of(&mut p, y, |p| p.b.var(0));
    // The same binders, and bodies that are not the same.
    let z = p.b.binder(Mark::Many, "z", p.nat_ty);
    let bigger = lam_of(&mut p, z, |p| {
        let z = p.b.var(0);
        p.successor(z)
    });

    let mut run = Run::of(p);
    let (sum, bare, bigger) = (run.value(sum, 0), run.value(bare, 0), run.value(bigger, 0));
    assert_eq!(run.both_ways(0, &sum, &bare), "equal");
    assert_eq!(run.both_ways(0, &bare, &bigger), "different");
    let answer = run.convert(0, &bare, &bigger);
    assert_eq!(path_of(&answer), vec![Step::Result]);
}

#[test]
fn a_lambda_against_a_stuck_function_goes_by_eta() {
    // `lang.md` 2.3: "A lambda and a value that is not one are compared
    // applied to the same fresh variables." The stuck value has no binders to
    // compare, so the lambda's mark is not looked at.
    let mut p = Prelude::new(true);
    let apply_f = |p: &mut Prelude, mark: Mark| {
        let x = p.b.binder(mark, "x", p.nat_ty);
        lam_of(p, x, |p| {
            let f = p.b.var(1);
            let x = p.b.var(0);
            p.b.app(f, &[x])
        })
    };
    let copied = apply_f(&mut p, Mark::Many);
    let owned = apply_f(&mut p, Mark::One);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let other = lam_of(&mut p, x, |p| {
        let f = p.b.var(1);
        let x = p.b.var(0);
        let x = p.successor(x);
        p.b.app(f, &[x])
    });

    let mut run = Run::of(p);
    // `f`, the one variable of the context, stands for a function.
    let f = Value::var(Lvl(0));
    let (copied, owned, other) = (
        run.value(copied, 1),
        run.value(owned, 1),
        run.value(other, 1),
    );
    assert_eq!(run.both_ways(1, &copied, &f), "equal");
    assert_eq!(run.both_ways(1, &owned, &f), "equal");
    assert_eq!(run.both_ways(1, &other, &f), "different");
    // Two lambdas that are each the stuck function by eta are still two
    // functions when their binders differ.
    assert_eq!(run.both_ways(1, &copied, &owned), "different");
}

#[test]
fn a_binder_type_that_waits_on_a_meta_is_stuck_and_a_difference_wins() {
    // A binder type that is an unsolved meta makes two lambdas wait on it,
    // unless their bodies differ: a difference wins over a meta.
    let mut p = Prelude::new(true);
    let unknown = p.b.meta(0);
    let x = p.b.binder(Mark::Many, "x", unknown);
    let waiting = lam_of(&mut p, x, |p| p.b.var(0));
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let known = lam_of(&mut p, x, |p| p.b.var(0));
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let bigger = lam_of(&mut p, x, |p| {
        let x = p.b.var(0);
        p.successor(x)
    });

    let mut run = Run::of(p);
    let ty = Value::Sort(run.levels.fresh(), SortClass::Any);
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    assert_eq!(meta, MetaId::new(0));
    let (waiting, known, bigger) = (
        run.value(waiting, 0),
        run.value(known, 0),
        run.value(bigger, 0),
    );
    assert_eq!(run.both_ways(0, &waiting, &known), "stuck");
    assert_eq!(run.both_ways(0, &waiting, &bigger), "different");
    let answer = run.convert(0, &waiting, &bigger);
    assert_eq!(path_of(&answer), vec![Step::Result]);
}

// ---- telescopes -------------------------------------------------------------

#[test]
fn a_binder_that_differs_in_its_mark_or_its_flag_is_not_the_same_binder() {
    let mut p = Prelude::new(true);
    let many = p.b.binder(Mark::Many, "a", p.nat_ty);
    let once = p.b.binder(Mark::One, "a", p.nat_ty);
    let implicit = p.b.implicit(Mark::Many, "a", p.nat_ty);
    let named = p.b.binder(Mark::Many, "other", p.nat_ty);
    let many = p.b.pi(&[many], p.nat_ty);
    let once = p.b.pi(&[once], p.nat_ty);
    let implicit = p.b.pi(&[implicit], p.nat_ty);
    let named = p.b.pi(&[named], p.nat_ty);

    let mut run = Run::of(p);
    let (many, once, implicit, named) = (
        run.value(many, 0),
        run.value(once, 0),
        run.value(implicit, 0),
        run.value(named, 0),
    );
    assert_eq!(run.both_ways(0, &many, &once), "different");
    assert_eq!(run.both_ways(0, &many, &implicit), "different");
    // The name is carried for printing and no rule of the core reads it.
    assert_eq!(run.both_ways(0, &many, &named), "equal");
}

#[test]
fn a_tuple_type_ignores_its_names_and_not_its_marks() {
    let mut p = Prelude::new(true);
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::Many, "second", p.nat_ty);
    let plain = p.b.tuple_ty(&[first, second]);
    // Other field names: the same type.
    let a = p.b.binder(Mark::Many, "a", p.nat_ty);
    let b = p.b.binder(Mark::Many, "b", p.nat_ty);
    let renamed = p.b.tuple_ty(&[a, b]);
    // Another mark: another type.
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::One, "second", p.nat_ty);
    let marked = p.b.tuple_ty(&[first, second]);
    // One field fewer.
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let shorter = p.b.tuple_ty(&[first]);

    let mut run = Run::of(p);
    let (plain, renamed, marked, shorter) = (
        run.value(plain, 0),
        run.value(renamed, 0),
        run.value(marked, 0),
        run.value(shorter, 0),
    );
    assert_eq!(run.both_ways(0, &plain, &renamed), "equal");
    assert_eq!(run.both_ways(0, &plain, &marked), "different");
    assert_eq!(run.both_ways(0, &plain, &shorter), "different");
}

#[test]
fn a_tuple_compares_its_fields_and_not_its_type() {
    let mut p = Prelude::new(true);
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::Many, "second", p.nat_ty);
    let ty = p.b.tuple_ty(&[first, second]);
    // A type term that cannot be evaluated: a tuple holds it lazily and
    // conversion never asks for it.
    let broken = p.b.var(9);
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let left = p.b.tuple(ty, &[one, two]);
    let right = p.b.tuple(broken, &[one, two]);
    let other = p.b.tuple(ty, &[two, one]);

    let mut run = Run::of(p);
    let (left, right, other) = (run.value(left, 0), run.value(right, 0), run.value(other, 0));
    assert_eq!(run.both_ways(0, &left, &right), "equal");
    assert_eq!(run.both_ways(0, &left, &other), "different");
}

// ---- globals and the two attempts -------------------------------------------

#[test]
fn add_of_zero_on_the_left_is_the_number_and_on_the_right_is_not() {
    let mut p = Prelude::new(true);
    let zero = p.b.ctor(p.zero);
    let n = p.b.var(0);
    let left = p.call(p.add, &[zero, n]);
    let n = p.b.var(0);
    let right = p.call(p.add, &[n, zero]);

    let mut run = Run::of(p);
    // One variable in the context: `n`.
    let (left, right) = (run.value(left, 1), run.value(right, 1));
    let n = Value::var(Lvl(0));
    assert_eq!(run.both_ways(1, &left, &n), "equal");
    assert_eq!(run.both_ways(1, &right, &n), "different");
}

#[test]
fn two_calls_with_convertible_arguments_are_decided_without_unfolding() {
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let n = p.b.var(0);
    let left = p.call(p.add, &[three, n]);
    // The same number written out: the checker keeps it in binary either way
    // (`lang.md` 2.11), so the arguments are the same value.
    let three = p.unary(3);
    let n = p.b.var(0);
    let right = p.call(p.add, &[three, n]);

    let mut run = Run::of(p);
    let (left, right) = (run.value(left, 1), run.value(right, 1));
    let before = run.cx.forces();
    assert_eq!(run.both_ways(1, &left, &right), "equal");
    assert_eq!(run.cx.forces(), before, "the first attempt unfolded");
}

#[test]
fn two_calls_with_other_arguments_are_decided_by_the_second_attempt() {
    let mut p = Prelude::new(true);
    // add(add(zero, a), b) against add(a, b): the arguments are not the same
    // until the inner call is unfolded.
    let zero = p.b.ctor(p.zero);
    let a = p.b.var(1);
    let inner = p.call(p.add, &[zero, a]);
    let b = p.b.var(0);
    let left = p.call(p.add, &[inner, b]);
    let a = p.b.var(1);
    let b = p.b.var(0);
    let right = p.call(p.add, &[a, b]);

    let mut run = Run::of(p);
    let (left, right) = (run.value(left, 2), run.value(right, 2));
    let before = run.cx.forces();
    assert_eq!(run.both_ways(2, &left, &right), "equal");
    assert!(
        run.cx.forces() > before,
        "the second attempt should have unfolded"
    );
}

#[test]
fn an_opaque_global_is_only_itself() {
    let mut p = Prelude::new(true);
    let body = p.b.nat_lit(3);
    let opaque = p.b.declare_global(
        "opaque",
        p.nat_ty,
        Some(body),
        Unfold::Opaque,
        GlobalKind::Def,
    );
    let call = p.b.global(opaque);

    let mut run = Run::of(p);
    let (call, body) = (run.value(call, 0), run.value(body, 0));
    assert!(
        matches!(call, Value::Rigid(Head::Global(_), _)),
        "an opaque global stays rigid: {call:?}"
    );
    assert_eq!(run.both_ways(0, &call, &call), "equal");
    assert_eq!(run.both_ways(0, &call, &body), "different");
}

// ---- local definitions ------------------------------------------------------

#[test]
fn a_definition_of_a_branch_holds_inside_it_and_not_outside() {
    let p = Prelude::new(true);
    let mut run = Run::of(p);
    // In the branch for `succ(k)`, the variable `n` is `succ(k)`
    // (`lang.md` 2.6). `n` is level 0 and `k` is level 1.
    let n = Value::var(Lvl(0));
    let successor = Value::Ctor(run.p.succ, args(vec![Value::var(Lvl(1))]));
    assert_eq!(run.both_ways(2, &n, &successor), "different");

    run.cx.push_def(Lvl(0), successor.clone());
    assert_eq!(run.both_ways(2, &n, &successor), "equal");

    assert!(run.cx.pop_def());
    assert_eq!(run.both_ways(2, &n, &successor), "different");
}

// ---- closed numbers ---------------------------------------------------------

#[test]
fn a_closed_number_is_the_constructors_it_stands_for() {
    let p = Prelude::new(true);
    let mut run = Run::of(p);
    let (zero, succ) = (run.p.zero, run.p.succ);

    // A number past 2^64, which no chain of `succ` could be written out.
    let huge = big(u64::MAX) + 5u32;
    let before = Value::Nat(&huge - 1u32);
    let chain = Value::Ctor(succ, args(vec![before.clone()]));
    assert_eq!(run.both_ways(0, &Value::Nat(huge.clone()), &chain), "equal");

    let smaller = Value::Ctor(succ, args(vec![Value::Nat(&huge - 2u32)]));
    assert_eq!(run.both_ways(0, &Value::Nat(huge), &smaller), "different");

    // Zero on both sides, and zero against a `succ`.
    let nothing = Value::Ctor(zero, args(Vec::new()));
    assert_eq!(run.both_ways(0, &Value::Nat(big(0)), &nothing), "equal");
    assert_eq!(run.both_ways(0, &Value::Nat(big(1)), &nothing), "different");
    let one = Value::Ctor(succ, args(vec![nothing.clone()]));
    assert_eq!(run.both_ways(0, &Value::Nat(big(0)), &one), "different");

    // `succ` of a variable is a number only once the variable is one.
    let stuck = Value::Ctor(succ, args(vec![Value::var(Lvl(0))]));
    assert_eq!(run.both_ways(1, &Value::Nat(big(3)), &stuck), "different");
    run.cx.push_def(Lvl(0), Value::Nat(big(2)));
    assert_eq!(run.both_ways(1, &Value::Nat(big(3)), &stuck), "equal");
}

// ---- stuck matches ----------------------------------------------------------

/// `match n { zero => m; succ(k) => k; }`, where the scope is `[n, m]`, so
/// that `n` is index 1 and `m` is index 0.
fn stuck_match(p: &mut Prelude) -> TermId {
    let scrutinee = p.b.var(1);
    let zero_body = p.b.var(0);
    let succ_body = p.b.var(0);
    let nat = p.nat;
    let nat_ty = p.nat_ty;
    let (zero, succ) = (p.zero, p.succ);
    p.b.match_on(
        scrutinee,
        nat,
        nat_ty,
        &[(zero, zero_body), (succ, succ_body)],
    )
}

#[test]
fn two_stuck_matches_are_equal_by_their_id_or_by_their_branches() {
    let mut p = Prelude::new(true);
    let one = stuck_match(&mut p);
    // The same `match`, written a second time: another `MatchId`, the same
    // branches.
    let two = stuck_match(&mut p);
    // And one whose branches differ.
    let scrutinee = p.b.var(1);
    let zero_body = p.b.var(1);
    let succ_body = p.b.var(0);
    let (nat, nat_ty, zero, succ) = (p.nat, p.nat_ty, p.zero, p.succ);
    let other = p.b.match_full(
        scrutinee,
        Some(nat),
        "scrutinee",
        nat_ty,
        &[
            Arm {
                ctor: Some(zero),
                names: &[],
                body: zero_body,
            },
            Arm {
                ctor: Some(succ),
                names: &[],
                body: succ_body,
            },
        ],
        None,
    );

    let mut run = Run::of(p);
    // The environment is [n, m], so `n` is level 0 and `m` is level 1.
    let first = run.value(one, 2);
    let same_id = run.value(one, 2);
    let other_id = run.value(two, 2);
    let other_branches = run.value(other, 2);
    assert!(
        matches!(&first, Value::Rigid(Head::Var(_), spine) if spine.len() == 1),
        "the match waits on the variable: {first:?}"
    );
    assert_eq!(run.both_ways(2, &first, &same_id), "equal");
    assert_eq!(run.both_ways(2, &first, &other_id), "equal");
    assert_eq!(run.both_ways(2, &first, &other_branches), "different");

    // The same `MatchId` under environments that differ in one place. What
    // the environments say is the whole answer, so the difference is there
    // and the path points at it.
    let in_another_env = ok(eval(
        &run.cx,
        &Env::empty()
            .push(Value::var(Lvl(0)))
            .push(Value::Nat(big(7))),
        one,
    ));
    assert_eq!(run.both_ways(2, &first, &in_another_env), "different");
    let answer = run.convert(2, &first, &in_another_env);
    match &answer {
        Conv::Different { path, .. } => assert_eq!(path.as_slice(), [Step::Captured(0)]),
        other => panic!("{}", kind(other)),
    }
}

/// A call of `add` with every argument, where `add` is the one of the
/// prelude: it is stuck when its first argument is.
fn sum(run: &mut Run, head: &Value, left: Value, right: Value) -> Value {
    ok(apply(&run.cx, head.clone(), args(vec![left, right])))
}

#[test]
fn two_calls_stuck_on_one_variable_end_on_an_unknown() {
    // On a big stack, so that a comparison that does not end answers
    // `TooDeep` instead of filling the stack of a test thread.
    lus_testkit::with_big_stack(two_calls_on_one_variable);
}

fn two_calls_on_one_variable() {
    let mut p = Prelude::new(true);
    let head = p.b.global(p.add);
    let mut run = Run::of(p);
    let head = run.value(head, 0);
    let ty = Value::TypeCon(run.p.nat, args(Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    // add(n, ?m) against add(n, b). Both unfold to the `match n` of `add`,
    // whose `zero` branch is the second argument, so comparing the branches
    // is `Stuck` there and meets the same two calls under a fresh variable in
    // the `succ` branch, for ever.
    let n = Value::var(Lvl(0));
    let b = Value::var(Lvl(1));
    let unknown = Value::Flex(meta, Spine::new());
    let left = sum(&mut run, &head, n.clone(), unknown);
    let right = sum(&mut run, &head, n, b);

    let answer = run.try_convert(2, &left, &right);
    assert_ne!(
        answer.as_ref().err(),
        Some(&CoreError::TooDeep),
        "the comparison did not end"
    );
    assert_eq!(kind(&ok(answer)), "stuck");
    assert_eq!(run.both_ways(2, &left, &right), "stuck");
}

#[test]
fn two_calls_that_differ_in_what_every_branch_throws_away() {
    lus_testkit::with_big_stack(two_calls_that_throw_it_away);
}

fn two_calls_that_throw_it_away() {
    let mut p = Prelude::new(true);
    // f = function f(n: Nat, a: Nat) -> Nat {
    //     match n { zero => zero; succ(k) => f(k, a); };
    // };
    // The base case throws `a` away, so comparing the branches never meets a
    // difference and goes on for ever.
    let (nat, nat_ty, zero, succ) = (p.nat, p.nat_ty, p.zero, p.succ);
    let n = p.b.binder(Mark::Many, "n", nat_ty);
    let a = p.b.binder(Mark::Many, "a", nat_ty);
    let ty = p.b.pi(&[n, a], nat_ty);
    // In the body the scope is [n, a, f].
    let scrutinee = p.b.var(2);
    let zero_body = p.b.ctor(zero);
    // Under [n, a, f, k]: f(k, a).
    let itself = p.b.var(1);
    let smaller = p.b.var(0);
    let captured = p.b.var(2);
    let succ_body = p.b.app(itself, &[smaller, captured]);
    let body = p.b.match_on(
        scrutinee,
        nat,
        nat_ty,
        &[(zero, zero_body), (succ, succ_body)],
    );
    let value = p.b.fix("f", &[n, a], nat_ty, body, Unfold::Transparent);
    let ignores = p.b.define("f", ty, value);
    let head = p.b.global(ignores);

    let mut run = Run::of(p);
    let head = run.value(head, 0);
    let scrutinee = Value::var(Lvl(0));
    let (first, second) = (Value::var(Lvl(1)), Value::var(Lvl(2)));
    let left = sum(&mut run, &head, scrutinee.clone(), first);
    let right = sum(&mut run, &head, scrutinee, second);

    let answer = run.try_convert(3, &left, &right);
    assert_ne!(
        answer.as_ref().err(),
        Some(&CoreError::TooDeep),
        "the comparison did not end"
    );
    assert_eq!(kind(&ok(answer)), "different");
    assert_eq!(run.both_ways(3, &left, &right), "different");
}

// ---- metavariables ----------------------------------------------------------

#[test]
fn a_meta_the_handler_does_not_solve_is_stuck_and_one_it_solves_is_equal() {
    let p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let mut run = Run::of(p);
    let ty = Value::TypeCon(run.p.nat, args(Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    // `?m(x, y)` in a context of two variables, against `x`.
    let applied = Value::Flex(
        meta,
        vec![Elim::App(args(vec![
            Value::var(Lvl(0)),
            Value::var(Lvl(1)),
        ]))],
    );
    let target = Value::var(Lvl(0));

    // The core's own handler never solves.
    assert_eq!(run.both_ways(2, &applied, &target), "stuck");

    let mut handler = SolveIdentity {
        ty: nat_ty,
        solved: Vec::new(),
    };
    let answer = ok(convert(
        &mut run.cx,
        &mut run.levels,
        at(2),
        &applied,
        &target,
        &mut handler,
    ));
    assert_eq!(kind(&answer), "equal");
    assert_eq!(handler.solved, vec![meta]);
    // The solution stands: the meta now is that very function.
    assert!(run.cx.metas().is_solved(meta));
    let forced = ok(force(&run.cx, applied.clone()));
    assert!(
        matches!(forced, Value::Rigid(Head::Var(Lvl(0)), _)),
        "{forced:?}"
    );
    // And the comparison that was stuck is now equal with no handler at all.
    assert_eq!(run.both_ways(2, &applied, &target), "equal");
}

#[test]
fn the_same_meta_with_the_same_spine_needs_no_handler() {
    let p = Prelude::new(true);
    let mut run = Run::of(p);
    let ty = Value::TypeCon(run.p.nat, args(Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let one = Value::Flex(meta, vec![Elim::App(args(vec![Value::var(Lvl(0))]))]);
    let other = Value::Flex(meta, vec![Elim::App(args(vec![Value::var(Lvl(1))]))]);
    assert_eq!(run.both_ways(2, &one, &one), "equal");
    // The same meta on two spines that differ is not decided here.
    assert_eq!(run.both_ways(2, &one, &other), "stuck");
}

/// `name = function (x: Nat) -> Nat { x };`, a definition whose call unfolds
/// to its argument.
fn identity(p: &mut Prelude, name: &str) -> GlobalId {
    let nat_ty = p.nat_ty;
    let x = p.b.binder(Mark::Many, "x", nat_ty);
    let ty = p.b.pi(&[x], nat_ty);
    let x = p.b.binder(Mark::Many, "x", nat_ty);
    let body = p.b.var(0);
    let value = p.b.lam(&[x], body);
    p.b.define(name, ty, value)
}

#[test]
fn two_calls_that_unfold_to_the_same_meta_compare_the_meta_with_itself() {
    let mut p = Prelude::new(true);
    let one = identity(&mut p, "one");
    let other = identity(&mut p, "other");
    let (one, other) = (p.b.global(one), p.b.global(other));
    let mut run = Run::of(p);
    let (one, other) = (run.value(one, 0), run.value(other, 0));
    let ty = Value::TypeCon(run.p.nat, args(Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let unknown = Value::Flex(meta, Spine::new());
    // `one(?m)` against `other(?m)`: two glued calls of different heads, so
    // both are unfolded, and each is `?m`.
    let left = ok(apply(&run.cx, one, args(vec![unknown.clone()])));
    let right = ok(apply(&run.cx, other, args(vec![unknown])));
    assert!(matches!(left, Value::Unfold(..)), "{left:?}");
    assert!(matches!(right, Value::Unfold(..)), "{right:?}");
    assert_eq!(run.both_ways(0, &left, &right), "equal");
    // No handler is asked: the meta meets itself and not the other call,
    // which holds it and would be no solution.
    let mut handler = SolveBare { calls: Vec::new() };
    let answer = ok(convert(
        &mut run.cx,
        &mut run.levels,
        at(0),
        &left,
        &right,
        &mut handler,
    ));
    assert_eq!(kind(&answer), "equal");
    assert!(handler.calls.is_empty(), "{:?}", handler.calls);
    assert!(!run.cx.metas().is_solved(meta));
}

/// `f(left, right)`, where `f` is the variable at level 0: a stuck call, so
/// that the two arguments are compared one after the other.
fn call_of(left: Value, right: Value) -> Value {
    Value::Rigid(Head::Var(Lvl(0)), vec![Elim::App(args(vec![left, right]))])
}

#[test]
fn a_difference_in_a_later_argument_wins_over_a_meta_in_an_earlier_one() {
    let p = Prelude::new(true);
    let mut run = Run::of(p);
    let ty = Value::TypeCon(run.p.nat, args(Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let unknown = Value::Flex(meta, Spine::new());
    let a = Value::Nat(big(1));
    let b = Value::var(Lvl(1));
    let left = call_of(unknown, a.clone());

    // `f(?m, 1)` against `f(b, 2)` cannot hold, whatever `?m` is, so the
    // answer is the difference and not the meta: the elaborator reports it
    // now instead of postponing an equation that never moves.
    let right = call_of(b.clone(), Value::Nat(big(2)));
    let answer = run.convert(2, &left, &right);
    match &answer {
        Conv::Different { path, .. } => assert_eq!(path.as_slice(), [Step::Argument(1)]),
        other => panic!("{}", kind(other)),
    }
    assert_eq!(run.both_ways(2, &left, &right), "different");

    // With that argument equal, the meta is the only thing in the way.
    let right = call_of(b, a);
    let answer = run.convert(2, &left, &right);
    assert!(
        matches!(answer, Conv::Stuck(found) if found == meta),
        "{}",
        kind(&answer)
    );
    assert_eq!(run.both_ways(2, &left, &right), "stuck");
}

#[test]
fn a_later_argument_is_solved_although_an_earlier_one_was_stuck() {
    let p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let mut run = Run::of(p);
    let ty = Value::TypeCon(run.p.nat, args(Vec::new()));
    let first = run
        .cx
        .metas_mut()
        .fresh(ty.clone(), MetaMode::Erased, Origin::CHECKER);
    let second = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    // `f(?first, ?second(x, y))` against `f(x, 5)`. This handler declines the
    // first, whose spine is not a list of variables, and solves the second.
    let applied = Value::Flex(
        second,
        vec![Elim::App(args(vec![
            Value::var(Lvl(0)),
            Value::var(Lvl(1)),
        ]))],
    );
    let left = call_of(Value::Flex(first, Spine::new()), applied);
    let right = call_of(Value::var(Lvl(0)), Value::Nat(big(5)));

    let mut handler = SolveIdentity {
        ty: nat_ty,
        solved: Vec::new(),
    };
    let answer = ok(convert(
        &mut run.cx,
        &mut run.levels,
        at(2),
        &left,
        &right,
        &mut handler,
    ));
    assert!(
        matches!(answer, Conv::Stuck(found) if found == first),
        "{}",
        kind(&answer)
    );
    // The first argument was stuck and the second was still compared, and
    // solved. The elaborator retries the equation itself.
    assert_eq!(handler.solved, vec![second]);
    assert!(run.cx.metas().is_solved(second));
    assert!(!run.cx.metas().is_solved(first));
}

#[test]
fn the_probe_of_one_meta_against_itself_commits_nothing() {
    let p = Prelude::new(true);
    let mut run = Run::of(p);
    let ty = Value::TypeCon(run.p.nat, args(Vec::new()));
    let outer = run
        .cx
        .metas_mut()
        .fresh(ty.clone(), MetaMode::Erased, Origin::CHECKER);
    let inner = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    // `?m(?p, 1)` against `?m(7, 2)`. The same meta under convertible spines
    // is equal, but that is sufficient and not necessary, so the comparison
    // of the spines is a speculative attempt and nothing it does may stand.
    let left = Value::Flex(
        outer,
        vec![Elim::App(args(vec![
            Value::Flex(inner, Spine::new()),
            Value::Nat(big(1)),
        ]))],
    );
    let right = Value::Flex(
        outer,
        vec![Elim::App(args(vec![
            Value::Nat(big(7)),
            Value::Nat(big(2)),
        ]))],
    );

    let mut handler = SolveBare { calls: Vec::new() };
    let answer = ok(convert(
        &mut run.cx,
        &mut run.levels,
        at(0),
        &left,
        &right,
        &mut handler,
    ));
    assert!(
        matches!(answer, Conv::Stuck(found) if found == outer),
        "{}",
        kind(&answer)
    );
    // `?p := 7` would rest on an equation that was never established.
    assert!(!run.cx.metas().is_solved(inner));
    // And the handler heard about this equation once, for the meta it is on.
    assert_eq!(handler.asked_in_full(), vec![outer]);
}

// ---- the level graph --------------------------------------------------------

/// `g = function (x: Type, y: Nat) -> Nat { 0; }`: a transparent global that
/// drops both its arguments, so two calls of it are equal however they differ.
fn define_dropper(p: &mut Prelude) -> GlobalId {
    let sort = p.b.sort();
    let x = p.b.erased("x", sort);
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let ty = p.b.pi(&[x, y], p.nat_ty);
    let sort = p.b.sort();
    let x = p.b.erased("x", sort);
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let zero = p.b.ctor(p.zero);
    let body = p.b.lam(&[x, y], zero);
    p.b.define("g", ty, body)
}

#[test]
fn a_thrown_away_attempt_leaves_no_level_equality() {
    let mut p = Prelude::new(true);
    let g = define_dropper(&mut p);
    let level_a = p.b.level();
    let type_a = p.b.add(Term::Sort(level_a, SortClass::Any));
    let level_b = p.b.level();
    let type_b = p.b.add(Term::Sort(level_b, SortClass::Any));
    let one = p.b.nat_lit(1);
    let two = p.b.nat_lit(2);
    let left = p.call(g, &[type_a, one]);
    let right = p.call(g, &[type_b, two]);

    let mut run = Run::of(p);
    // One level is above the other, so `a = b` would close a cycle through a
    // `<` and the program would fail LUS2006 (`lang.md` 1.4).
    ok(run.levels.add_lt(level_a, level_b, Origin(1)));
    let edges = run.levels.edge_count();

    // The attempt gathers `a = b` and then fails on the second argument; both
    // sides unfold to `0`, so the answer is `Equal` and rests on nothing the
    // attempt found.
    let (left, right) = (run.value(left, 0), run.value(right, 0));
    assert_eq!(run.both_ways(0, &left, &right), "equal");
    assert_eq!(run.levels.edge_count(), edges);
    assert!(run.levels.check().is_ok(), "{:?}", run.levels.check());
}

#[test]
fn an_attempt_that_holds_keeps_the_equalities_it_rests_on() {
    let mut p = Prelude::new(true);
    let g = define_dropper(&mut p);
    let level_a = p.b.level();
    let type_a = p.b.add(Term::Sort(level_a, SortClass::Any));
    let level_b = p.b.level();
    let type_b = p.b.add(Term::Sort(level_b, SortClass::Any));
    let one = p.b.nat_lit(1);
    let left = p.call(g, &[type_a, one]);
    let right = p.call(g, &[type_b, one]);

    let mut run = Run::of(p);
    let (left, right) = (run.value(left, 0), run.value(right, 0));
    let answer = ok(convert(
        &mut run.cx,
        &mut run.levels,
        ConvAt {
            origin: Origin(11),
            ..at(0)
        },
        &left,
        &right,
        &mut NoSolving,
    ));
    assert_eq!(kind(&answer), "equal");
    // `a = b` is the two edges `a <= b` and `b <= a`, with the use that made
    // the comparison on both.
    assert_eq!(run.levels.edge_count(), 2);
    assert!(
        run.levels
            .edges()
            .iter()
            .all(|edge| edge.origin == Origin(11)),
        "{:?}",
        run.levels.edges()
    );
}

#[test]
fn an_answer_that_is_not_equal_records_no_level_equality() {
    let mut p = Prelude::new(true);
    let level_a = p.b.level();
    let level_b = p.b.level();
    let mut run = Run::of(p);
    let ty = Value::TypeCon(run.p.nat, args(Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let pair = run.p.pair_of;
    // `pair(Type_a, Type_a, Type_a, x)` against
    // `pair(Type_a, Type_a, Type_b, y)`: the third argument gathers `a = b`
    // and the fourth settles the answer.
    let of = |third: Value, fourth: Value| {
        Value::Ctor(
            pair,
            args(vec![
                Value::Sort(level_a, SortClass::Any),
                Value::Sort(level_a, SortClass::Any),
                third,
                fourth,
            ]),
        )
    };

    let left = of(Value::Sort(level_a, SortClass::Any), Value::Nat(big(1)));
    let right = of(Value::Sort(level_b, SortClass::Any), Value::Nat(big(2)));
    assert_eq!(run.both_ways(0, &left, &right), "different");
    assert_eq!(run.levels.edge_count(), 0);

    let left = of(
        Value::Sort(level_a, SortClass::Any),
        Value::Flex(meta, Spine::new()),
    );
    let right = of(Value::Sort(level_b, SortClass::Any), Value::Nat(big(1)));
    assert_eq!(run.both_ways(0, &left, &right), "stuck");
    assert_eq!(run.levels.edge_count(), 0);
}

// ---- ids the signature does not hold ----------------------------------------

#[test]
fn a_branch_of_a_constructor_the_signature_does_not_hold_is_a_bad_id() {
    let mut p = Prelude::new(true);
    // Two `match`es on the same variable, with a branch for a constructor
    // that was never declared. They are two ids, so the branches are what
    // decides them.
    let unknown = CtorId::new(99);
    let (nat, nat_ty) = (p.nat, p.nat_ty);
    let scrutinee = p.b.var(0);
    let body = p.b.var(0);
    let one = p.b.match_full(
        scrutinee,
        Some(nat),
        "s",
        nat_ty,
        &[Arm {
            ctor: Some(unknown),
            names: &[],
            body,
        }],
        None,
    );
    let scrutinee = p.b.var(0);
    let body = p.b.nat_lit(5);
    let two = p.b.match_full(
        scrutinee,
        Some(nat),
        "s",
        nat_ty,
        &[Arm {
            ctor: Some(unknown),
            names: &[],
            body,
        }],
        None,
    );

    let mut run = Run::of(p);
    assert!(run.cx.signature().ctor(unknown).is_none());
    let (one, two) = (run.value(one, 1), run.value(two, 1));
    // A branch of no fields would read both bodies under an environment that
    // is short, and two bodies that differ could come out equal.
    assert_eq!(run.try_convert(1, &one, &two).err(), Some(CoreError::BadId));
}

// ---- the path of a difference -----------------------------------------------

#[test]
fn a_difference_says_where_it_is() {
    let mut p = Prelude::new(true);
    // pair(Nat, Nat, pair(Nat, Nat, succ(a), b), b) against the same with
    // `succ(b)` inside: the difference is three levels down.
    let nat_ty = p.nat_ty;
    let inner = |p: &mut Prelude, held: TermId| {
        let head = p.b.ctor(p.pair_of);
        let b = p.b.var(0);
        p.b.app(head, &[nat_ty, nat_ty, held, b])
    };
    let a = p.b.var(1);
    let left_held = p.successor(a);
    // `succ(zero)` is the closed number `1` (`lang.md` 2.11), so the step into
    // it is the step into what a `succ` holds.
    let zero = p.b.ctor(p.zero);
    let right_held = p.successor(zero);
    let left_inner = inner(&mut p, left_held);
    let right_inner = inner(&mut p, right_held);
    let left = inner(&mut p, left_inner);
    let right = inner(&mut p, right_inner);

    let mut run = Run::of(p);
    let (left, right) = (run.value(left, 2), run.value(right, 2));
    let answer = run.convert(2, &left, &right);
    match &answer {
        Conv::Different { path, .. } => assert_eq!(
            path.as_slice(),
            [Step::Argument(2), Step::Argument(2), Step::Argument(0)]
        ),
        other => panic!("{}", kind(other)),
    }
    let mut cases = Cases::new();
    let text = run.difference(&answer, 2);
    cases.add("three levels down", &text);

    // A difference at the top of the two values, with no step at all.
    let answer = run.convert(2, &Value::U64(1), &Value::U64(2));
    let text = run.difference(&answer, 2);
    cases.add("no step", &text);

    // A difference under a binder: the result of a function type.
    let nothing = Value::Nat(big(0));
    let one = Value::Nat(big(1));
    let answer = run.convert(2, &nothing, &one);
    let text = run.difference(&answer, 2);
    cases.add("two numbers", &text);

    cases.check("difference");
}

/// The binders a difference stands under, by their text.
fn under_of(run: &Run, answer: &Conv) -> Vec<String> {
    match answer {
        Conv::Different { under, .. } => under.iter().map(|name| run.p.b.text(*name)).collect(),
        other => panic!("{}", kind(other)),
    }
}

/// The two sub-values of a difference.
fn parts_of(answer: &Conv) -> (Value, Value) {
    match answer {
        Conv::Different { left, right, .. } => (left.clone(), right.clone()),
        other => panic!("{}", kind(other)),
    }
}

#[test]
fn a_difference_under_a_binder_says_which_binders_it_stands_under() {
    let mut p = Prelude::new(true);
    // function (* n: Nat) { n; } against function (* n: Nat) { succ(n); }.
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let body = p.b.var(0);
    let left = p.b.lam(&[n], body);
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let body = p.b.var(0);
    let body = p.successor(body);
    let right = p.b.lam(&[n], body);

    let mut run = Run::of(p);
    let (left, right) = (run.value(left, 0), run.value(right, 0));
    let answer = run.convert(0, &left, &right);
    match &answer {
        Conv::Different { path, .. } => assert_eq!(path.as_slice(), [Step::Result]),
        other => panic!("{}", kind(other)),
    }
    assert_eq!(under_of(&run, &answer), vec!["n".to_string()]);

    // The two sub-values stand one binder deeper than the top of the
    // comparison. At the depth of the top they have no index at all, which is
    // what printed as `?` before.
    let (first, second) = parts_of(&answer);
    assert_eq!(run.show(&first, 1), "#0");
    assert_eq!(run.show(&second, 1), "succ(#0)");
    assert_eq!(
        quote(&mut run.cx, Lvl(0), &first, QuoteMode::Folded).err(),
        Some(CoreError::BadId)
    );
}

#[test]
fn a_difference_in_a_branch_stands_under_the_fields_it_binds() {
    let mut p = Prelude::new(true);
    // match pair { pair(first, second) => first; } against the same `match`
    // written again with `second` as its body. The scrutinee is a variable,
    // so both are stuck, and two ids are compared by their branches.
    let (pair, pair_of, nat_ty) = (p.pair, p.pair_of, p.nat_ty);
    let written = |p: &mut Prelude, body: u32| {
        let scrutinee = p.b.var(0);
        let body = p.b.var(body);
        p.b.match_full(
            scrutinee,
            Some(pair),
            "whole",
            nat_ty,
            &[Arm {
                ctor: Some(pair_of),
                names: &["first", "second"],
                body,
            }],
            None,
        )
    };
    // Under the two fields the scope is [pair, first, second], so `first` is
    // index 1 and `second` is index 0.
    let one = written(&mut p, 1);
    let two = written(&mut p, 0);

    let mut run = Run::of(p);
    let (one, two) = (run.value(one, 1), run.value(two, 1));
    let answer = run.convert(1, &one, &two);
    match &answer {
        Conv::Different { path, .. } => assert_eq!(path.as_slice(), [Step::Branch(0)]),
        other => panic!("{}", kind(other)),
    }
    // The body of a branch stands under the fields it binds, and not under
    // the binder of the motive: that one is the scrutinee it took apart.
    assert_eq!(
        under_of(&run, &answer),
        vec!["first".to_string(), "second".to_string()]
    );
    // At the depth of the top plus the two fields, the one body is the first
    // field and the other is the second. At the depth of the top neither has
    // an index at all.
    let (first, second) = parts_of(&answer);
    assert_eq!(run.show(&first, 3), "#1");
    assert_eq!(run.show(&second, 3), "#0");
    assert_eq!(
        quote(&mut run.cx, Lvl(1), &second, QuoteMode::Folded).err(),
        Some(CoreError::BadId)
    );

    // The motive of the same two `match`es stands under one binder, its own.
    let motive = run.convert(1, &one, &one);
    assert_eq!(kind(&motive), "equal");
}

// ---- depth ------------------------------------------------------------------

#[test]
fn a_comparison_that_goes_too_deep_stops() {
    // The two values are nested deeper than `MAX_DEPTH`, so the comparison
    // runs out of depth before it runs out of values.
    let answer = lus_testkit::with_big_stack(|| {
        let p = Prelude::new(false);
        let mut run = Run::of(p);
        let (zero, succ) = (run.p.zero, run.p.succ);
        let deep = |count: u32| {
            let mut value = Value::Ctor(zero, args(Vec::new()));
            for _ in 0..count {
                value = Value::Ctor(succ, args(vec![value]));
            }
            value
        };
        let (left, right) = (deep(12_000), deep(12_000));
        run.try_convert(0, &left, &right).err()
    });
    assert_eq!(answer, Some(CoreError::TooDeep));
}

// ---- symmetry ---------------------------------------------------------------

#[test]
fn every_pair_answers_the_same_in_both_directions() {
    let mut p = Prelude::new(true);
    // A suite of pairs of terms, each with the answer it should give.
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[x], body);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let body = p.b.var(0);
    let body = p.successor(body);
    let bigger = p.b.lam(&[x], body);
    let zero = p.b.ctor(p.zero);
    let n = p.b.var(0);
    let left_sum = p.call(p.add, &[zero, n]);
    let n = p.b.var(0);
    let right_sum = p.call(p.add, &[n, zero]);
    let n = p.b.var(0);
    let three = p.b.nat_lit(3);
    let unary = p.unary(3);
    let sort = p.b.sort();
    let other_sort = p.b.sort();
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let tuple_ty = p.b.tuple_ty(&[first]);
    let text = p.b.str_lit("hello");
    let other_text = p.b.str_lit("goodbye");
    let machine = p.b.u64_lit(7);
    let stuck = stuck_match(&mut p);
    let x = p.b.binder(Mark::One, "x", p.nat_ty);
    let owned_identity = lam_of(&mut p, x, |p| p.b.var(0));
    let x = p.b.implicit(Mark::Many, "x", p.nat_ty);
    let implicit_identity = lam_of(&mut p, x, |p| p.b.var(0));
    let x = p.b.binder(Mark::Many, "x", sort);
    let identity_of_types = lam_of(&mut p, x, |p| p.b.var(0));
    // function (x: Nat) { n(x); }, which is `n` by eta.
    let x = p.b.binder(Mark::One, "x", p.nat_ty);
    let expanded = lam_of(&mut p, x, |p| {
        let n = p.b.var(1);
        let x = p.b.var(0);
        p.b.app(n, &[x])
    });

    let pairs: Vec<(&str, TermId, TermId)> = vec![
        (
            "two lambdas that differ in a mark",
            identity,
            owned_identity,
        ),
        (
            "two lambdas that differ in the implicit flag",
            identity,
            implicit_identity,
        ),
        (
            "two lambdas that differ in a binder type",
            identity,
            identity_of_types,
        ),
        ("a lambda against a stuck function", expanded, n),
        ("a function against itself", identity, identity),
        ("two functions", identity, bigger),
        ("a sum that reduces", left_sum, n),
        ("a sum that is stuck", right_sum, n),
        ("a number two ways", three, unary),
        ("two sorts", sort, other_sort),
        ("a type against a function", tuple_ty, identity),
        ("two strings", text, other_text),
        ("a string against a machine word", text, machine),
        ("a stuck match against a variable", stuck, n),
        ("a number against a function", three, identity),
    ];

    let mut run = Run::of(p);
    let mut cases = Cases::new();
    for (label, left, right) in pairs {
        // Two variables stand in the context: `n` and one for the `match`.
        let (left, right) = (run.value(left, 2), run.value(right, 2));
        cases.add(label, run.both_ways(2, &left, &right));
    }
    cases.check("symmetry");
}

// ---- snapshots --------------------------------------------------------------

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
            .join("compiler/crates/lus_core/tests/snapshots/conv")
            .join(format!("{name}.txt"));
        lus_testkit::snapshot(&path, &self.out);
    }
}

// ---- the memory terms ------------------------------------------------------

/// Pairs of terms of the memory fixture under `depth` variables, each
/// compared both ways: what each comparison gave.
fn compare_memory(m: Memory, depth: u32, pairs: &[(TermId, TermId)]) -> Vec<&'static str> {
    compare_memory_in(m, &context(depth), depth, pairs)
}

/// The same, with the values the `depth` variables stand for given.
fn compare_memory_in(
    mut m: Memory,
    env: &Env,
    depth: u32,
    pairs: &[(TermId, TermId)],
) -> Vec<&'static str> {
    let mut levels = m.b.level_graph();
    let mut cx = m.b.take_cx();
    let mut found = Vec::new();
    for &(left, right) in pairs {
        let left = ok(eval(&cx, env, left));
        let right = ok(eval(&cx, env, right));
        let mut once = |one: &Value, other: &Value| {
            ok(convert(
                &mut cx,
                &mut levels,
                at(depth),
                one,
                other,
                &mut NoSolving,
            ))
        };
        let there = once(&left, &right);
        let back = once(&right, &left);
        assert_eq!(kind(&there), kind(&back), "the two directions do not agree");
        found.push(kind(&there));
    }
    found
}

#[test]
fn places_convert_by_their_structure() {
    // In the scope [p, q]: p is index 1 and q is index 0.
    let mut m = Memory::new();
    let place_of_p = |m: &mut Memory| {
        let p = m.b.cell(1);
        m.b.val_place(p)
    };
    let p_val = place_of_p(&mut m);
    let p_val_again = place_of_p(&mut m);
    let q = m.b.cell(0);
    let q_val = m.b.val_place(q);
    let reads_p = m.b.ref_ty(m.u64_ty, p_val);
    let reads_p_again = m.b.ref_ty(m.u64_ty, p_val_again);
    let reads_q = m.b.ref_ty(m.u64_ty, q_val);
    let owns_p = m.b.mut_ty(m.u64_ty, p_val);
    let len = m.b.proj_place(p_val, 0, "len");
    let len_again = m.b.proj_place(p_val_again, 0, "len");
    let cap = m.b.proj_place(p_val, 1, "cap");
    let reads_len = m.b.ref_ty(m.u64_ty, len);
    let reads_len_again = m.b.ref_ty(m.u64_ty, len_again);
    let reads_cap = m.b.ref_ty(m.u64_ty, cap);
    let one = m.b.nat_lit(1);
    let also_one = m.b.nat_lit(1);
    let two = m.b.nat_lit(2);
    let first = m.b.index_place(p_val, one);
    let first_again = m.b.index_place(p_val_again, also_one);
    let second = m.b.index_place(p_val, two);
    let reads_first = m.b.ref_ty(m.u64_ty, first);
    let reads_first_again = m.b.ref_ty(m.u64_ty, first_again);
    let reads_second = m.b.ref_ty(m.u64_ty, second);
    let answers = compare_memory(
        m,
        2,
        &[
            (reads_p, reads_p_again),
            (reads_p, reads_q),
            (reads_p, owns_p),
            (reads_len, reads_len_again),
            (reads_len, reads_cap),
            (reads_first, reads_first_again),
            (reads_first, reads_second),
            (reads_p, reads_len),
        ],
    );
    assert_eq!(
        answers,
        vec![
            "equal",
            "different",
            "different",
            "equal",
            "different",
            "equal",
            "different",
            "different",
        ]
    );
}

#[test]
fn two_cells_that_hold_one_value_are_two_cells() {
    // In the scope [x, y] where `y = x;`: both hold the value of `x`.
    let mut m = Memory::new();
    let x = m.b.cell(1);
    let y = m.b.cell(0);
    let reads_x = m.b.ref_ty(m.u64_ty, x);
    let reads_y = m.b.ref_ty(m.u64_ty, y);
    let reads_x_again = m.b.ref_ty(m.u64_ty, x);
    let lend_x = m.b.lend(LendKind::Mut, x);
    let lend_y = m.b.lend(LendKind::Mut, y);
    let env = Env::empty()
        .push(Value::var(Lvl(0)))
        .push(Value::var(Lvl(0)));
    let answers = compare_memory_in(
        m,
        &env,
        2,
        &[
            (reads_x, reads_y),
            (reads_x, reads_x_again),
            (lend_x, lend_y),
        ],
    );
    assert_eq!(answers, vec!["different", "equal", "different"]);
}

#[test]
fn concrete_places_convert_by_their_structure() {
    // In the scope [p, q].
    let mut m = Memory::new();
    let p = m.b.cell(1);
    let p_again = m.b.cell(1);
    let q = m.b.cell(0);
    let p_val = m.b.val_place(p);
    let p_place = m.b.place_term(p);
    let p_place_again = m.b.place_term(p_again);
    let q_place = m.b.place_term(q);
    let p_val_place = m.b.place_term(p_val);
    let answers = compare_memory(
        m,
        2,
        &[
            (p_place, p_place_again),
            (p_place, q_place),
            (p_place, p_val_place),
        ],
    );
    assert_eq!(answers, vec!["equal", "different", "different"]);
}

#[test]
fn a_ptr_converts_with_its_allocation_as_any_index() {
    // In the scope [a, b], both of type `Place`.
    let mut m = Memory::new();
    let a = m.b.var(1);
    let into_a = m.ptr_of(m.u64_ty, m.heap, a);
    let a_again = m.b.var(1);
    let into_a_again = m.ptr_of(m.u64_ty, m.heap, a_again);
    let b = m.b.var(0);
    let into_b = m.ptr_of(m.u64_ty, m.heap, b);
    let answers = compare_memory(m, 2, &[(into_a, into_a_again), (into_a, into_b)]);
    assert_eq!(answers, vec!["equal", "different"]);
}

#[test]
fn stuck_memory_operations_convert_by_their_place() {
    // In the scope [p, q].
    let mut m = Memory::new();
    let p = m.b.cell(1);
    let q = m.b.cell(0);
    let p_content = m.b.val(p);
    let p_content_again = m.b.val(p);
    let q_content = m.b.val(q);
    let p_val = m.b.val_place(p);
    let q_val = m.b.val_place(q);
    let read_p = m.b.read(p_val);
    let read_q = m.b.read(q_val);
    let one = m.b.u64_lit(1);
    let two = m.b.u64_lit(2);
    let write_one = m.b.write(p_val, one);
    let write_two = m.b.write(p_val, two);
    let reader = m.b.lend(LendKind::Ref, p_val);
    let owner = m.b.lend(LendKind::Mut, p_val);
    let answers = compare_memory(
        m,
        2,
        &[
            (p_content, p_content_again),
            (p_content, q_content),
            (read_p, read_q),
            (write_one, write_two),
            (reader, owner),
            (p_content, read_p),
        ],
    );
    assert_eq!(
        answers,
        vec![
            "equal",
            "different",
            "different",
            "different",
            "different",
            "different",
        ]
    );
}

#[test]
fn arrays_lists_repeats_and_consts_convert_by_what_they_stand_for() {
    let mut m = Memory::new();
    let three = m.b.nat_lit(3);
    let four = m.b.nat_lit(4);
    let of_three = m.b.array(m.u64_ty, three);
    let of_three_again = m.b.array(m.u64_ty, three);
    let of_four = m.b.array(m.u64_ty, four);
    let one = m.b.u64_lit(1);
    let two = m.b.u64_lit(2);
    let literal = m.b.list(m.u64_ty, &[one, two]);
    let written = m.list_ctors(m.u64_ty, &[one, two]);
    let shorter = m.list_ctors(m.u64_ty, &[one]);
    let copies = m.b.repeat(m.u64_ty, one, three);
    let call = m.replicate_of(m.u64_ty, three, one);
    let computed = m.b.const_of(written, literal);
    let answers = compare_memory(
        m,
        0,
        &[
            (of_three, of_three_again),
            (of_three, of_four),
            (literal, written),
            (literal, shorter),
            (copies, call),
            (computed, written),
        ],
    );
    assert_eq!(
        answers,
        vec!["equal", "different", "equal", "different", "equal", "equal"]
    );
}

/// `Box = type { Box(p: u64, 0 p_in: Cell(u64)) }` with `p_in` the twin of
/// `p.val`.
fn declare_box(m: &mut Memory) -> (TypeConId, CtorId) {
    let boxed = m.b.declare_type("Box", &[], &[]);
    let p = m.b.binder(Mark::Many, "p", m.u64_ty);
    let cell_ty = m.cell_of(m.u64_ty);
    let pointer = m.b.cell(0);
    let p_in = m.b.twin("p_in", cell_ty, Place::Val(pointer));
    let ctor = m.b.declare_ctor(boxed, "Box", &[p, p_in], &[]);
    (boxed, ctor)
}

/// `match s { .Box(p, p_in) { body } }` under the one variable `s`.
fn box_match(m: &mut Memory, (boxed, ctor): (TypeConId, CtorId), body: TermId) -> TermId {
    let scrutinee = m.b.var(0);
    let motive = m.cell_of(m.u64_ty);
    m.b.match_on(scrutinee, boxed, motive, &[(ctor, body)])
}

#[test]
fn stuck_matches_convert_when_their_branches_read_a_twin_field_alike() {
    // Under [s, p, p_in] the branch reads `p.val`, which is the twin `p_in`.
    // Another match reads the twin by its name; a third holds another value.
    let mut m = Memory::new();
    let ty = declare_box(&mut m);
    let pointer = m.b.cell(1);
    let through_the_pointer = m.b.val(pointer);
    let one = box_match(&mut m, ty, through_the_pointer);
    let pointer = m.b.cell(1);
    let through_the_pointer = m.b.val(pointer);
    let again = box_match(&mut m, ty, through_the_pointer);
    let twin = m.b.var(0);
    let by_its_name = box_match(&mut m, ty, twin);
    let zero = m.b.u64_lit(0);
    let other = m.init_of(m.u64_ty, zero);
    let another = box_match(&mut m, ty, other);
    let answers = compare_memory(m, 1, &[(one, again), (one, by_its_name), (one, another)]);
    assert_eq!(answers, vec!["equal", "equal", "different"]);
}

#[test]
fn stuck_matches_do_not_convert_when_their_branches_read_a_twin_field_differently() {
    // The two branches read the content of two cells: the twin field of the
    // pointer `p`, and a cell the branch does not bind.
    let mut m = Memory::new();
    let ty = declare_box(&mut m);
    let pointer = m.b.cell(1);
    let through_the_pointer = m.b.val(pointer);
    let one = box_match(&mut m, ty, through_the_pointer);
    let scrutinee = m.b.cell(2);
    let elsewhere = m.b.val(scrutinee);
    let other = box_match(&mut m, ty, elsewhere);
    let answers = compare_memory(m, 1, &[(one, other)]);
    assert_eq!(answers, vec!["different"]);
}

// ---- the equations of the machine externs in conversion --------------------

#[test]
fn an_equation_on_literals_converts_with_the_value_it_names() {
    let mut fx = machine::Fx::new();
    let call = fx.call3(fx.add_u64, 4000, 96);
    let sum = fx.first(call);
    let (right, wrong) = (fx.lit(4096), fx.lit(4097));
    let number = fx.nat_of(sum);
    let closed = fx.p.b.nat_lit(4096);
    let half = fx.call1(fx.half_u64, 9, false);
    let half = fx.first(half);
    let four = fx.lit(4);
    let mut run = Run::of(fx.p);
    let (half, four) = (run.value(half, 0), run.value(four, 0));
    assert_eq!(run.both_ways(0, &half, &four), "equal");
    let sum = run.value(sum, 0);
    let (right, wrong) = (run.value(right, 0), run.value(wrong, 0));
    let (number, closed) = (run.value(number, 0), run.value(closed, 0));
    assert_eq!(run.both_ways(0, &sum, &right), "equal");
    assert_eq!(run.both_ways(0, &sum, &wrong), "different");
    assert_eq!(run.both_ways(0, &number, &closed), "equal");
}

#[test]
fn a_decision_on_literals_converts_with_the_branch_it_takes() {
    // match lt_u64(3, 4) { .Yes(_) { 1 } .No(_) { 2 } } is 1.
    let mut fx = machine::Fx::new();
    let test = fx.call2(fx.lt_u64, 3, 4);
    let (one, two) = (fx.lit(1), fx.lit(2));
    let motive = fx.word();
    let (dec, yes, no) = (fx.dec, fx.yes, fx.no);
    let taken = fx.p.b.match_on(test, dec, motive, &[(yes, one), (no, two)]);
    let other = fx.call2(fx.lt_u64, 4, 3);
    let test_again = fx.call2(fx.lt_u64, 3, 4);
    let mut run = Run::of(fx.p);
    let taken = run.value(taken, 0);
    let one = run.value(one, 0);
    let (other, test_again) = (run.value(other, 0), run.value(test_again, 0));
    assert_eq!(run.both_ways(0, &taken, &one), "equal");
    assert_eq!(run.both_ways(0, &other, &test_again), "different");
}

#[test]
fn eq_u64_on_equal_literals_is_yes_of_refl() {
    // eq_u64(5, 5) is `.Yes(Eq(u64, 5, 5), .Refl(u64, 5))`.
    let mut fx = machine::Fx::new();
    let call = fx.call2(fx.eq_u64, 5, 5);
    let word = fx.word();
    let (five, five_again) = (fx.lit(5), fx.lit(5));
    let head = fx.p.b.type_con(fx.eq);
    let fact = fx.p.b.app(head, &[word, five, five_again]);
    let refl = fx.p.b.ctor(fx.refl);
    let proof = fx.p.b.app(refl, &[word, five]);
    let yes = fx.p.b.ctor(fx.yes);
    let written = fx.p.b.app(yes, &[fact, proof]);
    let mut run = Run::of(fx.p);
    let call = run.value(call, 0);
    let written = run.value(written, 0);
    assert_eq!(run.both_ways(0, &call, &written), "equal");
}

#[test]
fn an_equation_past_its_edge_is_no_value() {
    // add_u64(MAX, 1, _).sum and sub_u64(3, 4, _).diff compute nothing, so
    // neither is `0`.
    let mut fx = machine::Fx::new();
    let over = fx.call3(fx.add_u64, u64::MAX, 1);
    let over = fx.first(over);
    let under = fx.call3(fx.sub_u64, 3, 4);
    let under = fx.first(under);
    let zero = fx.lit(0);
    let mut run = Run::of(fx.p);
    let (over, under, zero) = (run.value(over, 0), run.value(under, 0), run.value(zero, 0));
    assert_ne!(run.both_ways(0, &over, &zero), "equal");
    assert_ne!(run.both_ways(0, &under, &zero), "equal");
}

// ---- the equations of the machine externs ---------------------------------

/// `machine.lus` as the checker knows it, apart from the prelude of the rest
/// of this file: `u64`, `nat`, the seven externs of `lang.md` 2.15 and the
/// decided holes of the proofs their equations give.
mod machine {
    use lus_core::ids::{Class, CtorId, DecidedId, GlobalId, Mark, TermId, TypeConId};
    use lus_core::signature::GlobalKind;
    use lus_core::term::{Binder, SortClass, Term, Unfold};
    use lus_core::testing::Prelude;

    /// `Nat` in binary with `add`, `sub` and `half`, and the pieces of
    /// `machine.lus` the equations read: `u64`, `nat`, `Lt`, `Eq`, `Dec`,
    /// `Result`, the seven externs that compute, and the decided holes of the
    /// proofs their equations give on literals.
    pub struct Fx {
        pub p: Prelude,
        pub nat: TermId,
        pub u64: GlobalId,
        pub nat_of: GlobalId,
        pub lt: GlobalId,
        pub not: GlobalId,
        pub eq: TypeConId,
        pub refl: CtorId,
        pub dec: TypeConId,
        pub yes: CtorId,
        pub no: CtorId,
        pub add_u64: GlobalId,
        pub sub_u64: GlobalId,
        pub half_u64: GlobalId,
        pub succ_u64: GlobalId,
        pub lt_u64: GlobalId,
        pub eq_u64: GlobalId,
        pub checked: GlobalId,
    }

    impl Fx {
        pub fn new() -> Fx {
            let mut p = Prelude::new(true);
            let nat = p.nat_ty;
            let b = &mut p.b;

            // sub and half, known by name, computed on literals.
            let a = b.binder(Mark::Many, "a", nat);
            let n = b.binder(Mark::Many, "b", nat);
            let two = b.pi(&[a, n], nat);
            let sub = b.declare("sub", two);
            let n = b.binder(Mark::Many, "n", nat);
            let one = b.pi(&[n], nat);
            let half = b.declare("half", one);

            // extern u64: * Type; extern nat: function (x: u64) -> Nat;
            let sort = b.sort_of(SortClass::Many);
            let u64 = b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
            let word = b.global(u64);
            let x = b.binder(Mark::Many, "x", word);
            let ty = b.pi(&[x], nat);
            let nat_of = b.declare("nat", ty);

            // extern Lt: function (m: Nat, n: Nat) -> 0 Type;
            // extern Not: function (P: Type) -> 0 Type; both are proofs, of
            // class `0`, as the prelude's are.
            let m = b.binder(Mark::Many, "m", nat);
            let n = b.binder(Mark::Many, "n", nat);
            let sort = b.sort_of(SortClass::Zero);
            let ty = b.pi(&[m, n], sort);
            let lt = b.declare("Lt", ty);
            let sort = b.sort();
            let p_binder = b.binder(Mark::Many, "P", sort);
            let sort = b.sort_of(SortClass::Zero);
            let ty = b.pi(&[p_binder], sort);
            let not = b.declare("Not", ty);

            // Eq = type (T: Type, left: T) [right: T] { refl: Eq(T, left, left) };
            let sort = b.sort();
            let t = b.erased("T", sort);
            let t_in_left = b.var(0);
            let left = b.erased("left", t_in_left);
            let t_in_right = b.var(1);
            let right = b.erased("right", t_in_right);
            let eq = b.declare_type("Eq", &[t, left], &[right]);
            let left_in_refl = b.var(0);
            let refl = b.declare_ctor(eq, "refl", &[], &[left_in_refl]);

            // Dec = * type (P: 0 Type) { yes(0 proof: P), no(0 refutation: Not(P)) };
            let sort = b.sort_of(SortClass::Zero);
            let prop = b.erased("P", sort);
            let dec = b.declare_type_of("Dec", &[prop], &[], Some(Class::Many));
            let p_var = b.var(0);
            let proof = b.erased("proof", p_var);
            let yes = b.declare_ctor(dec, "yes", &[proof], &[]);
            let not_head = b.global(not);
            let p_var = b.var(0);
            let not_p = b.app(not_head, &[p_var]);
            let refutation = b.erased("refutation", not_p);
            let no = b.declare_ctor(dec, "no", &[refutation], &[]);

            // Result = type (T: Type, E: Type) { ok(value: T), error(reason: E) };
            let sort = b.sort();
            let t = b.erased("T", sort);
            let sort = b.sort();
            let e = b.erased("E", sort);
            let result = b.declare_type("Result", &[t, e], &[]);
            let t_var = b.var(1);
            let value = b.binder(Mark::Many, "value", t_var);
            b.declare_ctor(result, "ok", &[value], &[]);
            let e_var = b.var(0);
            let reason = b.binder(Mark::Many, "reason", e_var);
            b.declare_ctor(result, "error", &[reason], &[]);

            let mut fx = Fx {
                p,
                nat,
                u64,
                nat_of,
                lt,
                not,
                eq,
                refl,
                dec,
                yes,
                no,
                add_u64: GlobalId::new(0),
                sub_u64: GlobalId::new(0),
                half_u64: GlobalId::new(0),
                succ_u64: GlobalId::new(0),
                lt_u64: GlobalId::new(0),
                eq_u64: GlobalId::new(0),
                checked: GlobalId::new(0),
            };
            let builtins = fx.p.b.signature.builtins_mut();
            builtins.sub = Some(sub);
            builtins.half = Some(half);
            fx.declare_externs(result);
            let builtins = fx.p.b.signature.builtins_mut();
            builtins.u64_type = Some(u64);
            builtins.nat_of_u64 = Some(nat_of);
            builtins.eq = Some(eq);
            builtins.add_u64 = Some(fx.add_u64);
            builtins.sub_u64 = Some(fx.sub_u64);
            builtins.half_u64 = Some(fx.half_u64);
            builtins.lt_u64 = Some(fx.lt_u64);
            builtins.eq_u64 = Some(fx.eq_u64);
            builtins.succ_u64 = Some(fx.succ_u64);
            builtins.add_u64_checked = Some(fx.checked);
            fx.declare_holes();
            fx
        }

        /// The decided holes of the equations, each of the goal
        /// `function (a: u64, b: u64) -> G`, as the elaborator makes them.
        fn declare_holes(&mut self) {
            let lt = self.lt;
            let lt_yes = self.hole(|fx| fx.on_two(lt, 1, 0));
            let lt_no = self.hole(|fx| {
                let fact = fx.on_two(lt, 1, 0);
                fx.not_of(fact)
            });
            let eq_no = self.hole(|fx| {
                let word = fx.word();
                let (a, b) = (fx.p.b.var(1), fx.p.b.var(0));
                let head = fx.p.b.type_con(fx.eq);
                let fact = fx.p.b.app(head, &[word, a, b]);
                fx.not_of(fact)
            });
            let no_room = self.hole(|fx| fx.on_two(lt, 0, 1));
            let equations = &mut self.p.b.signature.builtins_mut().equations;
            equations.lt_yes = Some(lt_yes);
            equations.lt_no = Some(lt_no);
            equations.eq_no = Some(eq_no);
            equations.no_room = Some(no_room);
        }

        /// A decided hole of the goal `function (a: u64, b: u64) -> goal`.
        fn hole(&mut self, goal: impl FnOnce(&mut Fx) -> TermId) -> DecidedId {
            let binders = self.integers();
            let goal = goal(self);
            let ty = self.p.b.pi(&binders, goal);
            let hole = self.p.b.decided(ty);
            match self.p.b.store.term(hole) {
                Some(Term::Decided(id)) => id,
                _ => panic!("a decided hole is no hole"),
            }
        }

        fn not_of(&mut self, term: TermId) -> TermId {
            let head = self.p.b.global(self.not);
            self.p.b.app(head, &[term])
        }

        pub fn word(&mut self) -> TermId {
            let u64 = self.u64;
            self.p.b.global(u64)
        }

        pub fn nat_of(&mut self, term: TermId) -> TermId {
            let head = self.p.b.global(self.nat_of);
            self.p.b.app(head, &[term])
        }

        fn eq_nat(&mut self, left: TermId, right: TermId) -> TermId {
            let head = self.p.b.type_con(self.eq);
            let nat = self.nat;
            self.p.b.app(head, &[nat, left, right])
        }

        /// `global(nat(a), nat(b))` of two variables.
        fn on_two(&mut self, global: GlobalId, a: u32, b: u32) -> TermId {
            let a = self.p.b.var(a);
            let a = self.nat_of(a);
            let b = self.p.b.var(b);
            let b = self.nat_of(b);
            let head = self.p.b.global(global);
            self.p.b.app(head, &[a, b])
        }

        /// `(value: u64, 0 eq: Eq(Nat, nat(value), sides))`.
        fn pair_type(&mut self, name: &str, sides: impl FnOnce(&mut Fx) -> TermId) -> TermId {
            let word = self.word();
            let value = self.p.b.binder(Mark::Many, name, word);
            let this = self.p.b.var(0);
            let left = self.nat_of(this);
            let right = sides(self);
            let equality = self.eq_nat(left, right);
            let eq = self.p.b.erased("eq", equality);
            self.p.b.tuple_ty(&[value, eq])
        }

        fn declare_externs(&mut self, result: TypeConId) {
            let builtins = *self.p.b.signature.builtins();
            let (Some(add), Some(sub), Some(half), Some(succ)) =
                (builtins.add, builtins.sub, builtins.half, builtins.succ)
            else {
                return;
            };
            let lt = self.lt;

            let binders = self.integers_and_proof(lt);
            let ty = self.pair_type("sum", |fx| fx.on_two(add, 3, 2));
            let ty = self.p.b.pi(&binders, ty);
            self.add_u64 = self.p.b.declare("add_u64", ty);

            let binders = self.integers_and_proof(lt);
            let ty = self.pair_type("diff", |fx| fx.on_two(sub, 3, 2));
            let ty = self.p.b.pi(&binders, ty);
            self.sub_u64 = self.p.b.declare("sub_u64", ty);

            let word = self.word();
            let x = self.p.b.binder(Mark::Many, "x", word);
            let ty = self.pair_type("h", |fx| {
                let x = fx.p.b.var(1);
                let x = fx.nat_of(x);
                let head = fx.p.b.global(half);
                fx.p.b.app(head, &[x])
            });
            let ty = self.p.b.pi(&[x], ty);
            self.half_u64 = self.p.b.declare("half_u64", ty);

            let word = self.word();
            let x = self.p.b.binder(Mark::Many, "x", word);
            let fact = self.on_two(lt, 0, 0);
            let no_overflow = self.p.b.erased("no_overflow", fact);
            let ty = self.pair_type("y", |fx| {
                let x = fx.p.b.var(2);
                let x = fx.nat_of(x);
                let head = fx.p.b.ctor(succ);
                fx.p.b.app(head, &[x])
            });
            let ty = self.p.b.pi(&[x, no_overflow], ty);
            self.succ_u64 = self.p.b.declare("succ_u64", ty);

            let binders = self.integers();
            let fact = self.on_two(lt, 1, 0);
            let head = self.p.b.type_con(self.dec);
            let ty = self.p.b.app(head, &[fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.lt_u64 = self.p.b.declare("lt_u64", ty);

            let binders = self.integers();
            let word = self.word();
            let a = self.p.b.var(1);
            let b = self.p.b.var(0);
            let head = self.p.b.type_con(self.eq);
            let fact = self.p.b.app(head, &[word, a, b]);
            let head = self.p.b.type_con(self.dec);
            let ty = self.p.b.app(head, &[fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.eq_u64 = self.p.b.declare("eq_u64", ty);

            let binders = self.integers();
            let pair = self.pair_type("sum", |fx| fx.on_two(add, 2, 1));
            let fact = self.on_two(lt, 1, 0);
            let head = self.p.b.type_con(result);
            let ty = self.p.b.app(head, &[pair, fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.checked = self.p.b.declare("add_u64_checked", ty);
        }

        /// `(a: u64, b: u64)`.
        fn integers(&mut self) -> Vec<Binder> {
            let word = self.word();
            let a = self.p.b.binder(Mark::Many, "a", word);
            let word = self.word();
            let b = self.p.b.binder(Mark::Many, "b", word);
            vec![a, b]
        }

        /// `(a: u64, b: u64, 0 fact: Lt(nat(a), nat(b)))`.
        fn integers_and_proof(&mut self, lt: GlobalId) -> Vec<Binder> {
            let mut binders = self.integers();
            let fact = self.on_two(lt, 1, 0);
            binders.push(self.p.b.erased("fact", fact));
            binders
        }

        /// A proof the equations never read: a decided hole of a closed goal.
        pub fn proof(&mut self) -> TermId {
            let zero = self.p.b.nat_lit(0);
            let head = self.p.b.global(self.lt);
            let goal = self.p.b.app(head, &[zero, zero]);
            self.p.b.decided(goal)
        }

        pub fn lit(&mut self, value: u64) -> TermId {
            self.p.b.u64_lit(value)
        }

        /// `global(args)`.
        pub fn call(&mut self, global: GlobalId, args: &[TermId]) -> TermId {
            let head = self.p.b.global(global);
            self.p.b.app(head, args)
        }

        /// `global(a, b, proof)` on two literals.
        pub fn call3(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
            let (a, b) = (self.lit(a), self.lit(b));
            let proof = self.proof();
            self.call(global, &[a, b, proof])
        }

        /// `global(a, b)` on two literals.
        pub fn call2(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
            let (a, b) = (self.lit(a), self.lit(b));
            self.call(global, &[a, b])
        }

        /// `global(x)`, or `global(x, proof)` when `proof` says so, on a literal.
        pub fn call1(&mut self, global: GlobalId, x: u64, proof: bool) -> TermId {
            let x = self.lit(x);
            if proof {
                let proof = self.proof();
                self.call(global, &[x, proof])
            } else {
                self.call(global, &[x])
            }
        }

        /// The first field of a term: the value of a pair an equation gives.
        pub fn first(&mut self, term: TermId) -> TermId {
            self.p.b.proj(term, 0, "value")
        }
    }
}

// ---- places, in the spelling of places -------------------------------------------

/// A term of `Place`: the `match` on the list `l` of the scope `[x, y, l]`
/// that gives the cell of `x` for `.Nil` and the cell of `y` for `.Cons`, or
/// the other way round.
fn a_match_of_cells(m: &mut Memory, swapped: bool) -> TermId {
    let l = m.b.var(0);
    // Under the two fields of `.Cons`, every cell is two binders further out.
    let (nil_cell, cons_cell) = if swapped { (1, 4) } else { (2, 3) };
    let nil_cell = m.b.cell(nil_cell);
    let cons_cell = m.b.cell(cons_cell);
    let for_nil = m.b.place_term(nil_cell);
    let for_cons = m.b.place_term(cons_cell);
    m.b.match_on(
        l,
        m.list,
        m.place_ty,
        &[(m.nil, for_nil), (m.cons, for_cons)],
    )
}

#[test]
fn places_given_by_terms_convert_by_their_terms() {
    // In the scope [x, y, l] with `l` a variable: two `match`es of the same
    // cells are one place, and one that gives the cells the other way round
    // is another.
    let mut m = Memory::new();
    let first = a_match_of_cells(&mut m, false);
    let second = a_match_of_cells(&mut m, false);
    let other = a_match_of_cells(&mut m, true);
    let first = m.b.place(Place::Term(first));
    let second = m.b.place(Place::Term(second));
    let other = m.b.place(Place::Term(other));
    let reads_first = m.b.ref_ty(m.u64_ty, first);
    let reads_second = m.b.ref_ty(m.u64_ty, second);
    let reads_other = m.b.ref_ty(m.u64_ty, other);
    let answers = compare_memory(
        m,
        3,
        &[(reads_first, reads_second), (reads_first, reads_other)],
    );
    assert_eq!(answers, vec!["equal", "different"]);
}

#[test]
fn a_place_given_by_a_term_is_not_a_cell_and_not_static_data() {
    let mut m = Memory::new();
    let branches = a_match_of_cells(&mut m, false);
    let given = m.b.place(Place::Term(branches));
    let x = m.b.cell(2);
    let fixed = m.b.place(Place::Static);
    let reads_given = m.b.ref_ty(m.u64_ty, given);
    let reads_x = m.b.ref_ty(m.u64_ty, x);
    let reads_static = m.b.ref_ty(m.u64_ty, fixed);
    let answers = compare_memory(m, 3, &[(reads_given, reads_x), (reads_given, reads_static)]);
    assert_eq!(answers, vec!["different", "different"]);
}

#[test]
fn the_place_of_static_data_converts_with_itself_only() {
    let mut m = Memory::new();
    let first = m.b.place(Place::Static);
    let second = m.b.place(Place::Static);
    let x = m.b.cell(0);
    let frozen = m.b.ref_ty(m.u64_ty, first);
    let frozen_again = m.b.ref_ty(m.u64_ty, second);
    let of_x = m.b.ref_ty(m.u64_ty, x);
    let of_heap = m.b.ref_ty(m.heap_ty, second);
    let answers = compare_memory(
        m,
        1,
        &[(frozen, frozen_again), (frozen, of_x), (frozen, of_heap)],
    );
    assert_eq!(answers, vec!["equal", "different", "different"]);
}

#[test]
fn a_place_a_variable_stands_for_converts_as_that_place() {
    // Under [x, a] with `a` given static data: `Ref u64` over `a` is the
    // frozen reader, and not the reader of `x`.
    let mut m = Memory::new();
    let a = m.b.abstract_place(0);
    let x = m.b.cell(1);
    let fixed = m.b.place(Place::Static);
    let over_a = m.b.ref_ty(m.u64_ty, a);
    let frozen = m.b.ref_ty(m.u64_ty, fixed);
    let of_x = m.b.ref_ty(m.u64_ty, x);
    let given = m.b.place_term(fixed);
    let mut levels = m.b.level_graph();
    let mut cx = m.b.take_cx();
    let given = ok(eval(&cx, &Env::empty(), given));
    let env = Env::empty().push(Value::var(Lvl(0))).push(given);
    let over_a = ok(eval(&cx, &env, over_a));
    let frozen = ok(eval(&cx, &env, frozen));
    let of_x = ok(eval(&cx, &env, of_x));
    let mut same = |left: &Value, right: &Value| {
        let answer = convert(&mut cx, &mut levels, at(2), left, right, &mut NoSolving);
        kind(&ok(answer))
    };
    assert_eq!(same(&over_a, &frozen), "equal");
    assert_eq!(same(&over_a, &of_x), "different");
}
