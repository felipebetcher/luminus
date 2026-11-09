//! Conversion, on values built by hand
//! with `lus_core::testing`.
//!
//! The snapshots are under `tests/snapshots/conv/`. Run the tests with
//! `LUS_BLESS=1` to write them.

use std::path::PathBuf;

use lus_core::conv::{Conv, ConvAt, ConvMode, FlexHandler, NoSolving, Step, convert};
use lus_core::eval::{Cx, apply, eval, force};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaMode;
use lus_core::nat::BigUint;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::{Arm, Memory, Prelude};
use lus_core::value::{Args, Elim, Env, Head, Spine, UnfoldHead, Value};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, FixId, GlobalId, Lvl, Mark, MetaId, Name, Origin, TermId};
use lus_term::integer::IntegerType;
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, FixKind, SortClass, Term, Unfold, Written};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A small number as the big integer a closed `Natural` is kept in.
fn big(value: u64) -> BigUint {
    BigUint::from(value)
}

/// An environment of `depth` variables: the context a term is read in.
fn context(region: &Region, depth: u32) -> Env<'_> {
    (0..depth).fold(Env::empty(), |env, level| {
        env.push(region, Value::var(Lvl(level)))
    })
}

/// A run of values, as one shared list.
fn args<'r>(region: &'r Region, values: Vec<Value<'r>>) -> Args<'r> {
    region.run(values)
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
fn kind(answer: &Conv<'_>) -> &'static str {
    match answer {
        Conv::Equal => "equal",
        Conv::Different { .. } => "different",
        Conv::Stuck(_) => "stuck",
    }
}

/// The prelude, moved into a context, with a level graph that holds the levels
/// it handed out. Terms are built before this and compared after.
struct Run<'r> {
    p: Prelude,
    cx: Cx<'r>,
    levels: LevelGraph,
}

impl<'r> Run<'r> {
    fn of(mut p: Prelude, region: &'r Region) -> Run<'r> {
        let levels = p.b.level_graph();
        let cx = p.b.take_cx(region);
        Run { p, cx, levels }
    }

    /// The region the values of the run live in.
    fn region(&self) -> &'r Region {
        self.cx.region()
    }

    /// The value of a term under `depth` fresh variables.
    fn value(&mut self, term: TermId, depth: u32) -> Value<'r> {
        ok(eval(&self.cx, &context(self.region(), depth), term))
    }

    /// Whether two values are the same, with nothing solving metas.
    fn convert(&mut self, depth: u32, left: &Value<'r>, right: &Value<'r>) -> Conv<'r> {
        ok(self.try_convert(depth, left, right))
    }

    fn try_convert(
        &mut self,
        depth: u32,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Conv<'r>, CoreError> {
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
    fn both_ways(&mut self, depth: u32, left: &Value<'r>, right: &Value<'r>) -> &'static str {
        let there = self.convert(depth, left, right);
        let back = self.convert(depth, right, left);
        assert_eq!(kind(&there), kind(&back), "the two directions do not agree");
        kind(&there)
    }

    /// A value in the surface syntax, under `depth` binders.
    fn show(&mut self, value: &Value<'r>, depth: u32) -> String {
        let term = ok(quote(&mut self.cx, Lvl(depth), value, QuoteMode::Folded));
        self.p.b.print_in(&self.cx, term)
    }

    /// A difference written out: where it is, and the two values there.
    fn difference(&mut self, answer: &Conv<'r>, depth: u32) -> String {
        match answer {
            Conv::Different {
                left,
                right,
                path,
                under,
            } => {
                let steps: Vec<String> = path.iter().map(Step::to_string).collect();
                let (left, right) = (*left, *right);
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

impl<'r> FlexHandler<'r> for SolveIdentity {
    fn flex(
        &mut self,
        cx: &mut Cx<'r>,
        at: ConvAt,
        flexible: (MetaId, &Spine<'r>),
        other: &Value<'r>,
    ) -> Result<Option<Conv<'r>>, CoreError> {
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
            match force(cx, *argument)? {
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
        lus_core::meta::solve_with_value(cx, meta, solution)?;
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

impl<'r> FlexHandler<'r> for SolveBare {
    fn flex(
        &mut self,
        cx: &mut Cx<'r>,
        at: ConvAt,
        flexible: (MetaId, &Spine<'r>),
        other: &Value<'r>,
    ) -> Result<Option<Conv<'r>>, CoreError> {
        self.calls.push((flexible.0, at.mode));
        if at.mode == ConvMode::Rigid || !flexible.1.is_empty() {
            return Ok(None);
        }
        lus_core::meta::solve_with_value(cx, flexible.0, *other)?;
        Ok(Some(Conv::Equal))
    }
}

// ---- functions --------------------------------------------------------------

#[test]
fn terms_that_differ_only_in_their_names_are_equal() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    // function (x: Natural, y: Natural) { x; } against the same with other names.
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let y = p.b.binder(Mark::Many, "y", p.nat_ty);
    let body = p.b.var(1);
    let left = p.b.lam(&[x, y], body);
    let first = p.b.binder(Mark::Many, "first", p.nat_ty);
    let second = p.b.binder(Mark::Many, "second", p.nat_ty);
    let body = p.b.var(1);
    let right = p.b.lam(&[first, second], body);
    let mut run = Run::of(p, &region);
    let (left, right) = (run.value(left, 0), run.value(right, 0));
    assert_eq!(run.both_ways(0, &left, &right), "equal");
}

#[test]
fn a_function_is_equal_to_its_eta_expansion_both_ways() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    // axiom f: function (x: Natural) -> Natural;
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let ty = p.b.pi(&[x], p.nat_ty);
    let f = p.b.declare("f", ty);
    let bare = p.b.global(f);
    // function (x: Natural) { f(x); }
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let argument = p.b.var(0);
    let call = p.b.app(bare, &[argument]);
    let expanded = p.b.lam(&[x], call);
    // function (x: Natural) { f(succ(x)); }, which is another function.
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let argument = p.b.var(0);
    let bigger = p.successor(argument);
    let call = p.b.app(bare, &[bigger]);
    let other = p.b.lam(&[x], call);

    let mut run = Run::of(p, &region);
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    // function again(m: Natural) -> Natural { m; }, never applied. Its body stands
    // under [m, again], so `m` is index 1.
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let body = p.b.var(1);
    let again = p.b.fix("again", &[m], p.nat_ty, body, Unfold::Transparent);
    // function (m: Natural) { m; }
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[m], body);
    // function (m: Natural) { succ(m); }
    let m = p.b.binder(Mark::Many, "m", p.nat_ty);
    let body = p.b.var(0);
    let body = p.successor(body);
    let bigger = p.b.lam(&[m], body);

    let mut run = Run::of(p, &region);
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    // function spin(n: Natural) -> Natural unbounded { spin(m); }, where `m` comes
    // from outside. Its body stands under [m, n, spin], so `m` is index 2. An
    // `unbounded` loop never unfolds, so the body never runs here.
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let itself = p.b.var(0);
    let captured = p.b.var(2);
    let body = p.b.app(itself, &[captured]);
    let spin = p.b.fix("spin", &[n], p.nat_ty, body, Unfold::Opaque);

    let mut run = Run::of(p, &region);
    let here = ok(eval(
        &run.cx,
        &Env::empty().push(&region, Value::var(Lvl(0))),
        spin,
    ));
    let there = ok(eval(
        &run.cx,
        &Env::empty().push(&region, Value::Nat(region.nat(big(7)))),
        spin,
    ));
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
    /// `function go(free n: Natural) -> Natural { body; }`, transparent.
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
fn fix_id(value: &Value<'_>) -> Option<FixId> {
    match value {
        Value::Unfold(UnfoldHead::Fix(id, _), _, _) => Some(*id),
        Value::Rigid(Head::Fix(id, _), _) => Some(*id),
        _ => None,
    }
}

#[test]
fn a_local_function_is_equal_to_its_own_quotation() {
    let region = Region::new();
    for unfold in [Unfold::Transparent, Unfold::Opaque] {
        let mut p = Prelude::new(true);
        // function go(n: Natural) -> Natural { go(k); }: it calls itself, and `k` is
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

        let mut run = Run::of(p, &region);
        // One variable stands in the context: `k`.
        let value = run.value(term, 1);
        let quoted = ok(quote(&mut run.cx, Lvl(1), &value, QuoteMode::Folded));
        let again = ok(eval(&run.cx, &context(&region, 1), quoted));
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
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    // function go(n: Natural) -> Natural unbounded { succ(k); }: it reads `k` from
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

    let mut run = Run::of(p, &region);
    let here = ok(eval(&run.cx, &context(&region, 1), one));
    let same = ok(eval(&run.cx, &context(&region, 1), two));
    let there = ok(eval(
        &run.cx,
        &Env::empty().push(&region, Value::Nat(region.nat(big(7)))),
        two,
    ));
    assert_ne!(fix_id(&here), fix_id(&same));
    assert_eq!(run.both_ways(1, &here, &same), "equal");
    assert_eq!(run.both_ways(1, &here, &there), "different");
}

#[test]
fn two_local_functions_that_are_equal_only_after_unfolding_still_are() {
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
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
fn path_of(answer: &Conv<'_>) -> Vec<Step> {
    match answer {
        Conv::Different { path, .. } => path.clone(),
        other => panic!("{}", kind(other)),
    }
}

#[test]
fn two_lambdas_whose_binders_differ_only_in_a_mark_are_different() {
    let region = Region::new();
    // `lang.md` 2.3: "A binder carries its mark (1.1), so `function (1 x:
    // Natural) { x }` and `function (free x: Natural) { x }` are two functions."
    let mut p = Prelude::new(true);
    let owned = p.b.binder(Mark::One, "x", p.nat_ty);
    let owned = lam_of(&mut p, owned, |p| p.b.var(0));
    let copied = p.b.binder(Mark::Many, "x", p.nat_ty);
    let copied = lam_of(&mut p, copied, |p| p.b.var(0));
    let erased = p.b.binder(Mark::Erased, "x", p.nat_ty);
    let erased = lam_of(&mut p, erased, |p| p.b.var(0));

    let mut run = Run::of(p, &region);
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
fn two_lambdas_whose_binders_differ_only_in_a_type_are_different() {
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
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
    let region = Region::new();
    // `lang.md` 2.3: "and their bodies are the same under the same
    // variables". `natural_sum(zero, x)` is `x` once it runs; the names are not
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

    let mut run = Run::of(p, &region);
    let (sum, bare, bigger) = (run.value(sum, 0), run.value(bare, 0), run.value(bigger, 0));
    assert_eq!(run.both_ways(0, &sum, &bare), "equal");
    assert_eq!(run.both_ways(0, &bare, &bigger), "different");
    let answer = run.convert(0, &bare, &bigger);
    assert_eq!(path_of(&answer), vec![Step::Result]);
}

#[test]
fn a_lambda_against_a_stuck_function_goes_by_eta() {
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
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
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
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
fn a_binder_that_differs_in_its_mark_is_not_the_same_binder_and_one_that_differs_in_its_flag_is() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let many = p.b.binder(Mark::Many, "a", p.nat_ty);
    let once = p.b.binder(Mark::One, "a", p.nat_ty);
    let implicit = p.b.implicit(Mark::Many, "a", p.nat_ty);
    let named = p.b.binder(Mark::Many, "other", p.nat_ty);
    let many = p.b.pi(&[many], p.nat_ty);
    let once = p.b.pi(&[once], p.nat_ty);
    let implicit = p.b.pi(&[implicit], p.nat_ty);
    let named = p.b.pi(&[named], p.nat_ty);

    let mut run = Run::of(p, &region);
    let (many, once, implicit, named) = (
        run.value(many, 0),
        run.value(once, 0),
        run.value(implicit, 0),
        run.value(named, 0),
    );
    assert_eq!(run.both_ways(0, &many, &once), "different");
    // Which binders a call leaves out is read off the type the call goes
    // through, so the flag decides nothing here (`lang.md` 2.3).
    assert_eq!(run.both_ways(0, &many, &implicit), "equal");
    // The name is carried for printing and no rule of the core reads it.
    assert_eq!(run.both_ways(0, &many, &named), "equal");
}

#[test]
fn a_tuple_type_ignores_its_names_and_not_its_marks() {
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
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
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
    let (left, right, other) = (run.value(left, 0), run.value(right, 0), run.value(other, 0));
    assert_eq!(run.both_ways(0, &left, &right), "equal");
    assert_eq!(run.both_ways(0, &left, &other), "different");
}

// ---- globals and the two attempts -------------------------------------------

#[test]
fn add_of_zero_on_either_side_is_the_number() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let zero = p.b.ctor(p.zero);
    let n = p.b.var(0);
    let left = p.call(p.add, &[zero, n]);
    let n = p.b.var(0);
    let right = p.call(p.add, &[n, zero]);

    let mut run = Run::of(p, &region);
    // One variable in the context: `n`. `zero + n` computes to `n`;
    // `n + zero` waits on `n` and is one linear form with `n` (`lang.md` 1.5,
    // "Arithmetic").
    let (left, right) = (run.value(left, 1), run.value(right, 1));
    let n = Value::var(Lvl(0));
    assert_eq!(run.both_ways(1, &left, &n), "equal");
    assert_eq!(run.both_ways(1, &right, &n), "equal");
}

#[test]
fn two_calls_with_convertible_arguments_are_decided_without_unfolding() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let three = p.b.nat_lit(3);
    let n = p.b.var(0);
    let left = p.call(p.add, &[three, n]);
    // The same number written out: the checker keeps it in binary either way
    // (`lang.md` 2.11), so the arguments are the same value.
    let three = p.unary(3);
    let n = p.b.var(0);
    let right = p.call(p.add, &[three, n]);

    let mut run = Run::of(p, &region);
    let (left, right) = (run.value(left, 1), run.value(right, 1));
    let before = run.cx.forces();
    assert_eq!(run.both_ways(1, &left, &right), "equal");
    assert_eq!(run.cx.forces(), before, "the first attempt unfolded");
}

#[test]
fn two_calls_of_one_constant_compare_their_arguments_as_far_as_each_takes() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    // add(add(zero, a), b) against add(a, b): the arguments are not the same
    // until the inner call is unfolded, which the comparison of the
    // arguments does, with the two outer calls left as they are.
    let zero = p.b.ctor(p.zero);
    let a = p.b.var(1);
    let inner = p.call(p.add, &[zero, a]);
    let b = p.b.var(0);
    let left = p.call(p.add, &[inner, b]);
    let a = p.b.var(1);
    let b = p.b.var(0);
    let right = p.call(p.add, &[a, b]);

    let mut run = Run::of(p, &region);
    let (left, right) = (run.value(left, 2), run.value(right, 2));
    assert_eq!(run.both_ways(2, &left, &right), "equal");
}

#[test]
fn an_opaque_global_is_only_itself() {
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
    let (call, body) = (run.value(call, 0), run.value(body, 0));
    assert!(
        matches!(call, Value::Rigid(Head::Global(..), _)),
        "an opaque global stays rigid: {call:?}"
    );
    assert_eq!(run.both_ways(0, &call, &call), "equal");
    assert_eq!(run.both_ways(0, &call, &body), "different");
}

// ---- local definitions ------------------------------------------------------

#[test]
fn a_definition_of_a_branch_holds_inside_it_and_not_outside() {
    let region = Region::new();
    let p = Prelude::new(true);
    let mut run = Run::of(p, &region);
    // In the branch for `successor(k)`, the variable `n` is `successor(k)`
    // (`lang.md` 2.6). `n` is level 0 and `k` is level 1.
    let n = Value::var(Lvl(0));
    let successor = Value::own_ctor(run.p.succ, args(&region, vec![Value::var(Lvl(1))]));
    assert_eq!(run.both_ways(2, &n, &successor), "different");

    run.cx.push_def(Lvl(0), successor);
    assert_eq!(run.both_ways(2, &n, &successor), "equal");

    assert!(run.cx.pop_def());
    assert_eq!(run.both_ways(2, &n, &successor), "different");
}

// ---- closed numbers ---------------------------------------------------------

#[test]
fn a_closed_number_is_the_constructors_it_stands_for() {
    let region = Region::new();
    let p = Prelude::new(true);
    let mut run = Run::of(p, &region);
    let (zero, succ) = (run.p.zero, run.p.succ);

    // A number past 2^64, which no chain of `successor` could be written out.
    let huge = big(u64::MAX) + 5u32;
    let before = Value::Nat(region.nat(&huge - 1u32));
    let chain = Value::own_ctor(succ, args(&region, vec![before]));
    assert_eq!(
        run.both_ways(0, &Value::Nat(region.nat(huge.clone())), &chain),
        "equal"
    );

    let smaller = Value::own_ctor(
        succ,
        args(&region, vec![Value::Nat(region.nat(&huge - 2u32))]),
    );
    assert_eq!(
        run.both_ways(0, &Value::Nat(region.nat(huge)), &smaller),
        "different"
    );

    // Zero on both sides, and zero against a `successor`.
    let nothing = Value::own_ctor(zero, args(&region, Vec::new()));
    assert_eq!(
        run.both_ways(0, &Value::Nat(region.nat(big(0))), &nothing),
        "equal"
    );
    assert_eq!(
        run.both_ways(0, &Value::Nat(region.nat(big(1))), &nothing),
        "different"
    );
    let one = Value::own_ctor(succ, args(&region, vec![nothing]));
    assert_eq!(
        run.both_ways(0, &Value::Nat(region.nat(big(0))), &one),
        "different"
    );

    // `successor` of a variable is a number only once the variable is one.
    let stuck = Value::own_ctor(succ, args(&region, vec![Value::var(Lvl(0))]));
    assert_eq!(
        run.both_ways(1, &Value::Nat(region.nat(big(3))), &stuck),
        "different"
    );
    run.cx.push_def(Lvl(0), Value::Nat(region.nat(big(2))));
    assert_eq!(
        run.both_ways(1, &Value::Nat(region.nat(big(3))), &stuck),
        "equal"
    );
}

// ---- stuck matches ----------------------------------------------------------

/// `match n { zero => m; successor(k) => k; }`, where the scope is `[n, m]`, so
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
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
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
            .push(&region, Value::var(Lvl(0)))
            .push(&region, Value::Nat(region.nat(big(7)))),
        one,
    ));
    assert_eq!(run.both_ways(2, &first, &in_another_env), "different");
    let answer = run.convert(2, &first, &in_another_env);
    match &answer {
        Conv::Different { path, .. } => assert_eq!(path.as_slice(), [Step::Captured(0)]),
        other => panic!("{}", kind(other)),
    }
}

/// A call of `natural_sum` with every argument, where `natural_sum` is the one of the
/// prelude: it is stuck when its first argument is.
fn sum<'r>(run: &mut Run<'r>, head: &Value<'r>, left: Value<'r>, right: Value<'r>) -> Value<'r> {
    ok(apply(&run.cx, *head, args(run.region(), vec![left, right])))
}

#[test]
fn two_calls_stuck_on_one_variable_end_on_an_unknown() {
    // On a big stack, so that a comparison that does not end answers
    // `TooDeep` instead of filling the stack of a test thread.
    lus_testkit::with_big_stack(two_calls_on_one_variable);
}

fn two_calls_on_one_variable() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let head = p.b.global(p.add);
    let mut run = Run::of(p, &region);
    let head = run.value(head, 0);
    let ty = Value::own_type_con(run.p.nat, args(&region, Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    // add(n, ?m) against add(n, b). Both unfold to the `match n` of `natural_sum`,
    // whose `zero` branch is the second argument, so comparing the branches
    // is `Stuck` there and meets the same two calls under a fresh variable in
    // the `successor` branch, for ever.
    let n = Value::var(Lvl(0));
    let b = Value::var(Lvl(1));
    let unknown = Value::Flex(meta, Spine::new());
    let left = sum(&mut run, &head, n, unknown);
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    // f = function f(n: Natural, a: Natural) -> Natural {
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

    let mut run = Run::of(p, &region);
    let head = run.value(head, 0);
    let scrutinee = Value::var(Lvl(0));
    let (first, second) = (Value::var(Lvl(1)), Value::var(Lvl(2)));
    let left = sum(&mut run, &head, scrutinee, first);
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
    let region = Region::new();
    let p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let mut run = Run::of(p, &region);
    let ty = Value::own_type_con(run.p.nat, args(&region, Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    // `?m(x, y)` in a context of two variables, against `x`.
    let applied = Value::Flex(
        meta,
        Spine::of(
            &region,
            &[Elim::App(args(
                &region,
                vec![Value::var(Lvl(0)), Value::var(Lvl(1))],
            ))],
        ),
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
    let forced = ok(force(&run.cx, applied));
    assert!(
        matches!(forced, Value::Rigid(Head::Var(Lvl(0)), _)),
        "{forced:?}"
    );
    // And the comparison that was stuck is now equal with no handler at all.
    assert_eq!(run.both_ways(2, &applied, &target), "equal");
}

#[test]
fn the_same_meta_with_the_same_spine_needs_no_handler() {
    let region = Region::new();
    let p = Prelude::new(true);
    let mut run = Run::of(p, &region);
    let ty = Value::own_type_con(run.p.nat, args(&region, Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let one = Value::Flex(
        meta,
        Spine::of(
            &region,
            &[Elim::App(args(&region, vec![Value::var(Lvl(0))]))],
        ),
    );
    let other = Value::Flex(
        meta,
        Spine::of(
            &region,
            &[Elim::App(args(&region, vec![Value::var(Lvl(1))]))],
        ),
    );
    assert_eq!(run.both_ways(2, &one, &one), "equal");
    // The same meta on two spines that differ is not decided here.
    assert_eq!(run.both_ways(2, &one, &other), "stuck");
}

/// `name = function (x: Natural) -> Natural { x };`, a definition whose call unfolds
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    let one = identity(&mut p, "one");
    let other = identity(&mut p, "other");
    let (one, other) = (p.b.global(one), p.b.global(other));
    let mut run = Run::of(p, &region);
    let (one, other) = (run.value(one, 0), run.value(other, 0));
    let ty = Value::own_type_con(run.p.nat, args(&region, Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let unknown = Value::Flex(meta, Spine::new());
    // `one(?m)` against `other(?m)`: two glued calls of different heads, so
    // both are unfolded, and each is `?m`.
    let left = ok(apply(&run.cx, one, args(&region, vec![unknown])));
    let right = ok(apply(&run.cx, other, args(&region, vec![unknown])));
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
fn call_of<'r>(region: &'r Region, left: Value<'r>, right: Value<'r>) -> Value<'r> {
    Value::Rigid(
        Head::Var(Lvl(0)),
        Spine::of(region, &[Elim::App(args(region, vec![left, right]))]),
    )
}

#[test]
fn a_difference_in_a_later_argument_wins_over_a_meta_in_an_earlier_one() {
    let region = Region::new();
    let p = Prelude::new(true);
    let mut run = Run::of(p, &region);
    let ty = Value::own_type_con(run.p.nat, args(&region, Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let unknown = Value::Flex(meta, Spine::new());
    let a = Value::Nat(region.nat(big(1)));
    let b = Value::var(Lvl(1));
    let left = call_of(&region, unknown, a);

    // `f(?m, 1)` against `f(b, 2)` cannot hold, whatever `?m` is, so the
    // answer is the difference and not the meta: the elaborator reports it
    // now instead of postponing an equation that never moves.
    let right = call_of(&region, b, Value::Nat(region.nat(big(2))));
    let answer = run.convert(2, &left, &right);
    match &answer {
        Conv::Different { path, .. } => assert_eq!(path.as_slice(), [Step::Argument(1)]),
        other => panic!("{}", kind(other)),
    }
    assert_eq!(run.both_ways(2, &left, &right), "different");

    // With that argument equal, the meta is the only thing in the way.
    let right = call_of(&region, b, a);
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
    let region = Region::new();
    let p = Prelude::new(true);
    let nat_ty = p.nat_ty;
    let mut run = Run::of(p, &region);
    let ty = Value::own_type_con(run.p.nat, args(&region, Vec::new()));
    let first = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let second = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    // `f(?first, ?second(x, y))` against `f(x, 5)`. This handler declines the
    // first, whose spine is not a list of variables, and solves the second.
    let applied = Value::Flex(
        second,
        Spine::of(
            &region,
            &[Elim::App(args(
                &region,
                vec![Value::var(Lvl(0)), Value::var(Lvl(1))],
            ))],
        ),
    );
    let left = call_of(&region, Value::Flex(first, Spine::new()), applied);
    let right = call_of(&region, Value::var(Lvl(0)), Value::Nat(region.nat(big(5))));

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
    let region = Region::new();
    let p = Prelude::new(true);
    let mut run = Run::of(p, &region);
    let ty = Value::own_type_con(run.p.nat, args(&region, Vec::new()));
    let outer = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let inner = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    // `?m(?p, 1)` against `?m(7, 2)`. The same meta under convertible spines
    // is equal, but that is sufficient and not necessary, so the comparison
    // of the spines is a speculative attempt and nothing it does may stand.
    let left = Value::Flex(
        outer,
        Spine::of(
            &region,
            &[Elim::App(args(
                &region,
                vec![
                    Value::Flex(inner, Spine::new()),
                    Value::Nat(region.nat(big(1))),
                ],
            ))],
        ),
    );
    let right = Value::Flex(
        outer,
        Spine::of(
            &region,
            &[Elim::App(args(
                &region,
                vec![
                    Value::Nat(region.nat(big(7))),
                    Value::Nat(region.nat(big(2))),
                ],
            ))],
        ),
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

/// `g = function (x: Type, y: Natural) -> Natural { 0; }`: a transparent global that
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
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
    // One level is above the other, so `a = b` would close a cycle through a
    // `<` and the program would fail LUS2006 (`lang.md` 1.4).
    ok(run.levels.add_lt(level_a, level_b, Origin(1)));
    let edges = run.levels.edge_count();

    // The attempt gathers `a = b` and then fails on the second argument; both
    // sides unfold to `ghost`, so the answer is `Equal` and rests on nothing the
    // attempt found.
    let (left, right) = (run.value(left, 0), run.value(right, 0));
    assert_eq!(run.both_ways(0, &left, &right), "equal");
    assert_eq!(run.levels.edge_count(), edges);
    assert!(run.levels.check().is_ok(), "{:?}", run.levels.check());
}

#[test]
fn an_attempt_that_holds_keeps_the_equalities_it_rests_on() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    let g = define_dropper(&mut p);
    let level_a = p.b.level();
    let type_a = p.b.add(Term::Sort(level_a, SortClass::Any));
    let level_b = p.b.level();
    let type_b = p.b.add(Term::Sort(level_b, SortClass::Any));
    let one = p.b.nat_lit(1);
    let left = p.call(g, &[type_a, one]);
    let right = p.call(g, &[type_b, one]);

    let mut run = Run::of(p, &region);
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
    let region = Region::new();
    let mut p = Prelude::new(true);
    let level_a = p.b.level();
    let level_b = p.b.level();
    let mut run = Run::of(p, &region);
    let ty = Value::own_type_con(run.p.nat, args(&region, Vec::new()));
    let meta = run
        .cx
        .metas_mut()
        .fresh(ty, MetaMode::Erased, Origin::CHECKER);
    let pair = run.p.pair_of;
    // `pair(Type_a, Type_a, Type_a, x)` against
    // `pair(Type_a, Type_a, Type_b, y)`: the third argument gathers `a = b`
    // and the fourth settles the answer.
    let of = |third, fourth| {
        Value::own_ctor(
            pair,
            args(
                &region,
                vec![
                    Value::Sort(level_a, SortClass::Any),
                    Value::Sort(level_a, SortClass::Any),
                    third,
                    fourth,
                ],
            ),
        )
    };

    let left = of(
        Value::Sort(level_a, SortClass::Any),
        Value::Nat(region.nat(big(1))),
    );
    let right = of(
        Value::Sort(level_b, SortClass::Any),
        Value::Nat(region.nat(big(2))),
    );
    assert_eq!(run.both_ways(0, &left, &right), "different");
    assert_eq!(run.levels.edge_count(), 0);

    let left = of(
        Value::Sort(level_a, SortClass::Any),
        Value::Flex(meta, Spine::new()),
    );
    let right = of(
        Value::Sort(level_b, SortClass::Any),
        Value::Nat(region.nat(big(1))),
    );
    assert_eq!(run.both_ways(0, &left, &right), "stuck");
    assert_eq!(run.levels.edge_count(), 0);
}

// ---- ids the signature does not hold ----------------------------------------

#[test]
fn a_branch_of_a_constructor_the_signature_does_not_hold_is_a_bad_id() {
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
    assert!(run.cx.signature().ctor(unknown).is_none());
    let (one, two) = (run.value(one, 1), run.value(two, 1));
    // A branch of no fields would read both bodies under an environment that
    // is short, and two bodies that differ could come out equal.
    assert_eq!(run.try_convert(1, &one, &two).err(), Some(CoreError::BadId));
}

// ---- the path of a difference -----------------------------------------------

#[test]
fn a_difference_says_where_it_is() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    // pair(Natural, Natural, pair(Natural, Natural, succ(a), b), b) against the same with
    // `successor(b)` inside: the difference is three levels down.
    let nat_ty = p.nat_ty;
    let inner = |p: &mut Prelude, held: TermId| {
        let head = p.b.ctor(p.pair_of);
        let b = p.b.var(0);
        p.b.app(head, &[nat_ty, nat_ty, held, b])
    };
    let a = p.b.var(1);
    let left_held = p.successor(a);
    // `successor(zero)` is the closed number `1` (`lang.md` 2.11), so the step into
    // it is the step into what a `successor` holds.
    let zero = p.b.ctor(p.zero);
    let right_held = p.successor(zero);
    let left_inner = inner(&mut p, left_held);
    let right_inner = inner(&mut p, right_held);
    let left = inner(&mut p, left_inner);
    let right = inner(&mut p, right_inner);

    let mut run = Run::of(p, &region);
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
    let answer = run.convert(
        2,
        &Value::integer(IntegerType::U64, 1),
        &Value::integer(IntegerType::U64, 2),
    );
    let text = run.difference(&answer, 2);
    cases.add("no step", &text);

    // A difference under a binder: the result of a function type.
    let nothing = Value::Nat(region.nat(big(0)));
    let one = Value::Nat(region.nat(big(1)));
    let answer = run.convert(2, &nothing, &one);
    let text = run.difference(&answer, 2);
    cases.add("two numbers", &text);

    cases.check("difference");
}

/// The binders a difference stands under, by their text.
fn under_of(run: &Run<'_>, answer: &Conv<'_>) -> Vec<String> {
    match answer {
        Conv::Different { under, .. } => under.iter().map(|name| run.p.b.text(*name)).collect(),
        other => panic!("{}", kind(other)),
    }
}

/// The two sub-values of a difference.
fn parts_of<'r>(answer: &Conv<'r>) -> (Value<'r>, Value<'r>) {
    match answer {
        Conv::Different { left, right, .. } => (*left, *right),
        other => panic!("{}", kind(other)),
    }
}

#[test]
fn a_difference_under_a_binder_says_which_binders_it_stands_under() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    // function (free n: Natural) { n; } against function (free n: Natural) { succ(n); }.
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let body = p.b.var(0);
    let left = p.b.lam(&[n], body);
    let n = p.b.binder(Mark::Many, "n", p.nat_ty);
    let body = p.b.var(0);
    let body = p.successor(body);
    let right = p.b.lam(&[n], body);

    let mut run = Run::of(p, &region);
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
    assert_eq!(run.show(&second, 1), "successor(#0)");
    assert_eq!(
        quote(&mut run.cx, Lvl(0), &first, QuoteMode::Folded).err(),
        Some(CoreError::BadId)
    );
}

#[test]
fn a_difference_in_a_branch_stands_under_the_fields_it_binds() {
    let region = Region::new();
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

    let mut run = Run::of(p, &region);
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
        let region = Region::new();
        let p = Prelude::new(false);
        let mut run = Run::of(p, &region);
        let (zero, succ) = (run.p.zero, run.p.succ);
        let deep = |count: u32| {
            let mut value = Value::own_ctor(zero, args(&region, Vec::new()));
            for _ in 0..count {
                value = Value::own_ctor(succ, args(&region, vec![value]));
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
    let region = Region::new();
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
    // function (x: Natural) { n(x); }, which is `n` by eta.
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

    let mut run = Run::of(p, &region);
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
    let region = Region::new();
    compare_memory_in(&region, m, &context(&region, depth), depth, pairs)
}

/// The same, with the values the `depth` variables stand for given.
fn compare_memory_in<'r>(
    region: &'r Region,
    mut m: Memory,
    env: &Env<'r>,
    depth: u32,
    pairs: &[(TermId, TermId)],
) -> Vec<&'static str> {
    let mut levels = m.b.level_graph();
    let mut cx = m.b.take_cx(region);
    let mut found = Vec::new();
    for &(left, right) in pairs {
        let left = ok(eval(&cx, env, left));
        let right = ok(eval(&cx, env, right));
        let mut once = |one: &Value<'r>, other: &Value<'r>| {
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

// ---- the equations of the machine externs in conversion --------------------

#[test]
fn an_equation_on_literals_converts_with_the_value_it_names() {
    let region = Region::new();
    let mut fx = machine::Fx::new();
    let call = fx.call3(fx.add_exact, 4000, 96);
    let sum = fx.first(call);
    let (right, wrong) = (fx.lit(4096), fx.lit(4097));
    let number = fx.nat_of(sum);
    let closed = fx.p.b.nat_lit(4096);
    let mut run = Run::of(fx.p, &region);
    let sum = run.value(sum, 0);
    let (right, wrong) = (run.value(right, 0), run.value(wrong, 0));
    let (number, closed) = (run.value(number, 0), run.value(closed, 0));
    assert_eq!(run.both_ways(0, &sum, &right), "equal");
    assert_eq!(run.both_ways(0, &sum, &wrong), "different");
    assert_eq!(run.both_ways(0, &number, &closed), "equal");
}

#[test]
fn a_decision_on_literals_converts_with_the_branch_it_takes() {
    let region = Region::new();
    // match 3 < 4 { .Yes(_) { 1 } .No(_) { 2 } } is 1.
    let mut fx = machine::Fx::new();
    let test = fx.call2(fx.lt_op, 3, 4);
    let (one, two) = (fx.lit(1), fx.lit(2));
    let motive = fx.word();
    let (dec, yes, no) = (fx.dec, fx.yes, fx.no);
    let taken = fx.p.b.match_on(test, dec, motive, &[(yes, one), (no, two)]);
    let other = fx.call2(fx.lt_op, 4, 3);
    let test_again = fx.call2(fx.lt_op, 3, 4);
    let mut run = Run::of(fx.p, &region);
    let taken = run.value(taken, 0);
    let one = run.value(one, 0);
    let (other, test_again) = (run.value(other, 0), run.value(test_again, 0));
    assert_eq!(run.both_ways(0, &taken, &one), "equal");
    assert_eq!(run.both_ways(0, &other, &test_again), "different");
}

#[test]
fn eq_on_equal_literals_is_yes_of_refl() {
    let region = Region::new();
    // `5 == 5` is `.Yes(Equal(u64, 5, 5), .Reflexivity(u64, 5))`.
    let mut fx = machine::Fx::new();
    let call = fx.call2(fx.eq_op, 5, 5);
    let word = fx.word();
    let (five, five_again) = (fx.lit(5), fx.lit(5));
    let head = fx.p.b.type_con(fx.eq);
    let fact = fx.p.b.app(head, &[word, five, five_again]);
    let refl = fx.p.b.ctor(fx.refl);
    let proof = fx.p.b.app(refl, &[word, five]);
    let yes = fx.p.b.ctor(fx.yes);
    let written = fx.p.b.app(yes, &[fact, proof]);
    let mut run = Run::of(fx.p, &region);
    let call = run.value(call, 0);
    let written = run.value(written, 0);
    assert_eq!(run.both_ways(0, &call, &written), "equal");
}

#[test]
fn an_equation_past_its_edge_is_no_value() {
    let region = Region::new();
    // `(MAX + 1).sum` and `(3 - 4).difference` compute nothing, so neither is `0`.
    let mut fx = machine::Fx::new();
    let over = fx.call3(fx.add_exact, u64::MAX, 1);
    let over = fx.first(over);
    let under = fx.call3(fx.sub_exact, 3, 4);
    let under = fx.first(under);
    let zero = fx.lit(0);
    let mut run = Run::of(fx.p, &region);
    let (over, under, zero) = (run.value(over, 0), run.value(under, 0), run.value(zero, 0));
    assert_ne!(run.both_ways(0, &over, &zero), "equal");
    assert_ne!(run.both_ways(0, &under, &zero), "equal");
}

// ---- the equations of the machine externs ---------------------------------

/// `fixed_integers.lus` as the checker knows it, apart from the prelude of the rest
/// of this file: `u64`, `natural`, the keys `Sign` and `Width`, the operations
/// `fixed_integer_sum`, `fixed_integer_difference`, `less` and `equal`, the checked form `checked_sum`,
/// and the decided holes of the proofs their equations give (`lang.md` 2.11,
/// 2.12 and 2.15).
mod machine {
    use lus_core::testing::Prelude;
    use lus_term::ids::{Class, CtorId, DecidedId, GlobalId, Mark, TermId, TypeConId};
    use lus_term::integer::Operation;
    use lus_term::library::{Found, Known};
    use lus_term::term::{Binder, SortClass, Term};

    /// `Natural` in binary with `natural_sum` and `truncated_difference`, and the pieces of `fixed_integers.lus`
    /// the equations read: `u64`, `natural`, `NaturalLess`, `Equal`, `Decision`, `Result`, `Sign`,
    /// `Width`, the five externs that compute, and the decided holes of the
    /// proofs their equations give on literals. The operands are of `u64`:
    /// the rules read the literals and never the type of an operand.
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
        pub sign: TypeConId,
        pub unsigned: CtorId,
        pub width: TypeConId,
        pub w64: CtorId,
        pub add_exact: GlobalId,
        pub sub_exact: GlobalId,
        pub lt_op: GlobalId,
        pub eq_op: GlobalId,
        pub add_checked: GlobalId,
    }

    impl Fx {
        pub fn new() -> Fx {
            let mut p = Prelude::new(true);
            let nat = p.nat_ty;
            let b = &mut p.b;

            // sub, known by name, computed on literals.
            let a = b.binder(Mark::Many, "a", nat);
            let n = b.binder(Mark::Many, "b", nat);
            let two = b.pi(&[a, n], nat);
            let sub = b.declare("sub", two);

            // `Sign`, `Width`, `FixedInteger`, `u64` and `natural` of `fixed_integers.lus`.
            let u64 = b.integers();
            let nat_of = b.nat_of_integers(nat);
            let builtins = *b.signature.builtins();
            let (Some(sign), Some(unsigned), Some(width), Some(w64)) = (
                builtins.type_con(Known::FixedIntegersSign),
                builtins.ctor(Known::FixedIntegersSignUnsigned),
                builtins.type_con(Known::FixedIntegersWidth),
                builtins.ctor(Known::FixedIntegersWidthBits64),
            ) else {
                unreachable!("the integers set their builtins");
            };

            // extern NaturalLess: function (m: Natural, n: Natural) -> ghost Type;
            // extern Not: function (P: Type) -> ghost Type; both are proofs, of
            // class `ghost`, as the prelude's are.
            let m = b.binder(Mark::Many, "m", nat);
            let n = b.binder(Mark::Many, "n", nat);
            let sort = b.sort_of(SortClass::Zero);
            let ty = b.pi(&[m, n], sort);
            let lt = b.declare("NaturalLess", ty);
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
            let eq = b.declare_type("Equal", &[t, left], &[right]);
            let left_in_refl = b.var(0);
            let refl = b.declare_ctor(eq, "refl", &[], &[left_in_refl]);

            // Dec = free type (P: ghost Type) { yes(ghost proof: P), no(ghost refutation: Not(P)) };
            let sort = b.sort_of(SortClass::Zero);
            let prop = b.erased("P", sort);
            let dec = b.declare_type_of("Decision", &[prop], &[], Some(Class::Many));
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
                sign,
                unsigned,
                width,
                w64,
                add_exact: GlobalId::new(0),
                sub_exact: GlobalId::new(0),
                lt_op: GlobalId::new(0),
                eq_op: GlobalId::new(0),
                add_checked: GlobalId::new(0),
            };
            let builtins = fx.p.b.signature.builtins_mut();
            builtins.set(Known::PreludeTruncatedDifference, Found::Global(sub));
            fx.declare_externs(result);
            let builtins = fx.p.b.signature.builtins_mut();
            builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
            builtins.set(Known::PreludeEqual, Found::Type(eq));
            builtins.set(Operation::Add.known(), Found::Global(fx.add_exact));
            builtins.set(Operation::Sub.known(), Found::Global(fx.sub_exact));
            builtins.set(Operation::Lt.known(), Found::Global(fx.lt_op));
            builtins.set(Operation::Eq.known(), Found::Global(fx.eq_op));
            builtins.set(
                Known::FixedIntegersCheckedSum,
                Found::Global(fx.add_checked),
            );
            fx.declare_holes();
            fx
        }

        /// The decided holes of the equations, each of the goal
        /// `function (sign: Sign, width: Width, a: u64, b: u64) -> G`, as the
        /// elaborator makes them.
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
            let add_misses = self.hole(|fx| fx.on_two(lt, 0, 1));
            let equations = &mut self.p.b.signature.builtins_mut().equations_mut();
            equations.lt_yes = Some(lt_yes);
            equations.lt_no = Some(lt_no);
            equations.eq_no = Some(eq_no);
            equations.misses[0] = Some(add_misses);
        }

        /// A decided hole of the goal `function (sign: Sign, width: Width, a:
        /// u64, b: u64) -> goal`.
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
            let nat_of = self.nat_of;
            self.p.b.nat_of(nat_of, term)
        }

        fn eq_nat(&mut self, left: TermId, right: TermId) -> TermId {
            let head = self.p.b.type_con(self.eq);
            let nat = self.nat;
            self.p.b.app(head, &[nat, left, right])
        }

        /// `global(natural(a), natural(b))` of two variables.
        fn on_two(&mut self, global: GlobalId, a: u32, b: u32) -> TermId {
            let a = self.p.b.var(a);
            let a = self.nat_of(a);
            let b = self.p.b.var(b);
            let b = self.nat_of(b);
            let head = self.p.b.global(global);
            self.p.b.app(head, &[a, b])
        }

        /// `(value: u64, ghost equal: Equal(Natural, natural(value), sides))`.
        fn pair_type(&mut self, name: &str, sides: impl FnOnce(&mut Fx) -> TermId) -> TermId {
            let word = self.word();
            let value = self.p.b.binder(Mark::Many, name, word);
            let this = self.p.b.var(0);
            let left = self.nat_of(this);
            let right = sides(self);
            let equality = self.eq_nat(left, right);
            let eq = self.p.b.erased("equal", equality);
            self.p.b.tuple_ty(&[value, eq])
        }

        fn declare_externs(&mut self, result: TypeConId) {
            let builtins = *self.p.b.signature.builtins();
            let (Some(add), Some(sub)) = (
                builtins.global(Known::PreludeNaturalSum),
                builtins.global(Known::PreludeTruncatedDifference),
            ) else {
                return;
            };
            let lt = self.lt;

            let binders = self.integers_and_proof(lt);
            let ty = self.pair_type("sum", |fx| fx.on_two(add, 3, 2));
            let ty = self.p.b.pi(&binders, ty);
            self.add_exact = self.p.b.declare("fixed_integer_sum", ty);

            let binders = self.integers_and_proof(lt);
            let ty = self.pair_type("diff", |fx| fx.on_two(sub, 3, 2));
            let ty = self.p.b.pi(&binders, ty);
            self.sub_exact = self.p.b.declare("fixed_integer_difference", ty);

            let binders = self.integers();
            let fact = self.on_two(lt, 1, 0);
            let head = self.p.b.type_con(self.dec);
            let ty = self.p.b.app(head, &[fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.lt_op = self.p.b.declare("less", ty);

            let binders = self.integers();
            let word = self.word();
            let a = self.p.b.var(1);
            let b = self.p.b.var(0);
            let head = self.p.b.type_con(self.eq);
            let fact = self.p.b.app(head, &[word, a, b]);
            let head = self.p.b.type_con(self.dec);
            let ty = self.p.b.app(head, &[fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.eq_op = self.p.b.declare("equal", ty);

            let binders = self.integers();
            let pair = self.pair_type("sum", |fx| fx.on_two(add, 2, 1));
            let fact = self.on_two(lt, 1, 0);
            let head = self.p.b.type_con(result);
            let ty = self.p.b.app(head, &[pair, fact]);
            let ty = self.p.b.pi(&binders, ty);
            self.add_checked = self.p.b.declare("add_checked", ty);
        }

        /// `(ghost sign: Sign, ghost width: Width, a: u64, b: u64)`: the keys are
        /// erased, and read all the same (`lang.md` 2.11).
        fn integers(&mut self) -> Vec<Binder> {
            let sign_ty = self.p.b.type_con(self.sign);
            let sign = self.p.b.erased("sign", sign_ty);
            let width_ty = self.p.b.type_con(self.width);
            let width = self.p.b.erased("width", width_ty);
            let word = self.word();
            let a = self.p.b.binder(Mark::Many, "a", word);
            let word = self.word();
            let b = self.p.b.binder(Mark::Many, "b", word);
            vec![sign, width, a, b]
        }

        /// `(ghost sign: Sign, ghost width: Width, a: u64, b: u64, ghost fact:
        /// NaturalLess(natural(a), natural(b)))`.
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

        /// `global(.Unsigned, .Bits64, a, b)`, and the proofs after them.
        pub fn call(
            &mut self,
            global: GlobalId,
            a: TermId,
            b: TermId,
            proofs: &[TermId],
        ) -> TermId {
            let sign = self.p.b.ctor(self.unsigned);
            let width = self.p.b.ctor(self.w64);
            let mut args = vec![sign, width, a, b];
            args.extend_from_slice(proofs);
            let head = self.p.b.global(global);
            self.p.b.app(head, &args)
        }

        /// `global(.Unsigned, .Bits64, a, b, proof)` on two literals.
        pub fn call3(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
            let (a, b) = (self.lit(a), self.lit(b));
            let proof = self.proof();
            self.call(global, a, b, &[proof])
        }

        /// `global(.Unsigned, .Bits64, a, b)` on two literals.
        pub fn call2(&mut self, global: GlobalId, a: u64, b: u64) -> TermId {
            let (a, b) = (self.lit(a), self.lit(b));
            self.call(global, a, b, &[])
        }

        /// The first field of a term: the value of a pair an equation gives.
        pub fn first(&mut self, term: TermId) -> TermId {
            self.p.b.proj(term, 0, "value")
        }
    }
}

// ---- lazy unfolding ---------------------------------------------------------

/// `twice(n) = natural_sum(n, n)` and `same(n) = n`, and the two values `twice`
/// nested `depth` times around `a` and around `same(a)`.
fn nested_twice(region: &Region, depth: u32) -> (Run<'_>, Value<'_>, Value<'_>, GlobalId) {
    let mut p = Prelude::new(true);
    let nat = p.nat_ty;
    let n = p.b.binder(Mark::Many, "n", nat);
    let (a, b) = (p.b.var(0), p.b.var(0));
    let body = p.call(p.add, &[a, b]);
    let lam = p.b.lam(&[n], body);
    let n = p.b.binder(Mark::Many, "n", nat);
    let ty = p.b.pi(&[n], nat);
    let twice =
        p.b.declare_global("twice", ty, Some(lam), Unfold::Transparent, GlobalKind::Def);
    let n = p.b.binder(Mark::Many, "n", nat);
    let body = p.b.var(0);
    let lam = p.b.lam(&[n], body);
    let n = p.b.binder(Mark::Many, "n", nat);
    let ty = p.b.pi(&[n], nat);
    let same =
        p.b.declare_global("same", ty, Some(lam), Unfold::Transparent, GlobalKind::Def);
    let mut left = p.b.var(0);
    let a = p.b.var(0);
    let mut right = p.call(same, &[a]);
    for _ in 0..depth {
        left = p.call(twice, &[left]);
        right = p.call(twice, &[right]);
    }
    let mut run = Run::of(p, region);
    let (left, right) = (run.value(left, 1), run.value(right, 1));
    (run, left, right, twice)
}

/// Two calls of one constant are compared by their arguments before either
/// unfolds, each argument as far as it takes, so a body that names its
/// argument twice does not double the work at each call: sixteen calls deep,
/// a budget of ten thousand calls decides them. Compared by their unfolded
/// bodies, the work doubled at each call.
#[test]
fn nested_calls_that_differ_by_unfolding_are_decided_by_their_arguments() {
    let region = Region::new();
    let (mut run, left, right, _) = nested_twice(&region, 16);
    run.cx.set_work(10_000);
    assert_eq!(kind(&run.convert(1, &left, &right)), "equal");
    assert_eq!(kind(&run.convert(1, &right, &left)), "equal");
}

/// Of two calls of two constants the higher unfolds first: `twice(a)`
/// against `natural_sum(a, a)` unfolds `twice`, and meets `natural_sum` as it is.
#[test]
fn the_higher_of_two_constants_unfolds_first() {
    let region = Region::new();
    let (run, _, _, twice) = nested_twice(&region, 0);
    let store = run.cx.store();
    let signature = run.cx.signature();
    assert!(signature.height(store, twice) > signature.height(store, run.p.add));
}

/// `Same(left)` indexed by `right`, with one constructor and no field,
/// `Refl: Same(left, left)`, as `Eq` is; and `match p { Refl { v } }` in the
/// scope `[a, b, p, v]`, keeping `Same(args)` as `p`'s type.
fn match_on_same(p: &mut Prelude, args: &[TermId]) -> TermId {
    let left = p.b.binder(Mark::Many, "left", p.nat_ty);
    let right = p.b.binder(Mark::Many, "right", p.nat_ty);
    let same = p.b.declare_type("Same", &[left], &[right]);
    let left_again = p.b.var(0);
    let refl = p.b.declare_ctor(same, "Refl", &[], &[left_again]);
    let scrutinee = p.b.var(1);
    let value = p.b.var(0);
    let motive = p.nat_ty;
    let term = p.b.match_on(scrutinee, same, motive, &[(refl, value)]);
    let head = p.b.type_con(same);
    let of = p.b.app(head, args);
    p.b.with_of(term, of)
}

#[test]
fn a_match_on_a_type_of_one_constructor_and_no_field_is_its_branch_once_the_indices_agree() {
    let region = Region::new();
    let mut p = Prelude::new(true);
    // `p: Same(a, a)`: the indices are the constructor's.
    let a = p.b.var(3);
    let a_again = p.b.var(3);
    let agree = match_on_same(&mut p, &[a, a_again]);
    // `p: Same(a, b)`: they are not, while `a` and `b` are two variables.
    let a = p.b.var(3);
    let b = p.b.var(2);
    let apart = match_on_same(&mut p, &[a, b]);
    // The `match` with nothing kept of `p`'s type takes nothing from the rule.
    let a = p.b.var(3);
    let kept_nothing = {
        let term = match_on_same(&mut p, &[a]);
        let Some(Term::Match(id)) = p.b.store.term(term) else {
            panic!("a match: {term:?}");
        };
        let Some(data) = p.b.store.match_data(id) else {
            panic!("its data");
        };
        let id =
            p.b.store
                .add_match(lus_term::term::MatchData { of: None, ..data });
        p.b.store.add(Term::Match(id), Origin::CHECKER)
    };
    let v = p.b.var(0);

    let mut run = Run::of(p, &region);
    let v = run.value(v, 4);
    let agree = run.value(agree, 4);
    let apart = run.value(apart, 4);
    let kept_nothing = run.value(kept_nothing, 4);
    // The indices are plainly the constructor's, so evaluation takes the
    // branch already, as it does for a proof.
    assert!(
        matches!(&agree, Value::Rigid(Head::Var(_), spine) if spine.is_empty()),
        "the match is its branch when it is evaluated: {agree:?}"
    );
    assert!(
        matches!(&apart, Value::Rigid(Head::Var(_), spine) if spine.len() == 1),
        "the match waits on `p` where the indices differ: {apart:?}"
    );
    assert_eq!(run.both_ways(4, &agree, &v), "equal");
    assert_eq!(run.both_ways(4, &apart, &v), "different");
    assert_eq!(run.both_ways(4, &kept_nothing, &v), "different");
}
