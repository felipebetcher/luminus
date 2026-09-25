//! Which definitions only work erased (lang.md 1.2 and 1.3), on terms and
//! signatures made by hand with `lus_core::testing`.
//!
//! Each test declares the globals of one group as the elaborator would leave
//! them, runs [`check_group`] and reads what came back: the table of erased
//! definitions, and the errors to report for each global.
//!
//! "No size" is the driver's answer (lang.md 3.3), so the fixture gives one:
//! `Heap` is a token with no size and `u64` has one.

use lus_core::check::ends::fill_may_not_end;
use lus_core::check::erased::check_group;
use lus_core::check::nosize::{SizeReason, covers};
use lus_core::check::typing::{Locals, callee_binders_at};
use lus_core::check::{CheckCode, CheckError, CheckInfo, Datum};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, eval_at};
use lus_core::ids::{Class, CtorId, GlobalId, Ix, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::term::{
    Binder, BranchData, FixData, FixKind, LetData, MatchData, PiClass, SortClass, Term, Unfold,
    Written,
};
use lus_core::testing::Builder;
use lus_core::value::{Env, Head, Value};

// ---- making terms with origins ----------------------------------------------

fn global_at(b: &mut Builder, id: GlobalId, origin: u32) -> TermId {
    b.add_at(Term::Global(id), Origin(origin))
}

fn var(b: &mut Builder, ix: u32) -> TermId {
    b.add_at(Term::Var(Ix(ix)), Origin::CHECKER)
}

fn var_at(b: &mut Builder, ix: u32, origin: u32) -> TermId {
    b.add_at(Term::Var(Ix(ix)), Origin(origin))
}

fn pi_at(b: &mut Builder, origin: u32, binders: &[Binder], result: TermId) -> TermId {
    let telescope = b.telescope(binders);
    b.add_at(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin(origin),
    )
}

fn let_at(
    b: &mut Builder,
    origin: u32,
    name: &str,
    ty: TermId,
    value: TermId,
    body: TermId,
) -> TermId {
    let name = b.name(name);
    let id = b.store.add_let(LetData {
        name,
        ty,
        written: Written::None,
        twin_of: None,
        value,
        body,
    });
    b.add_at(Term::Let(id), Origin(origin))
}

fn let_in(b: &mut Builder, name: &str, ty: TermId, value: TermId, body: TermId) -> TermId {
    let name = b.name(name);
    let id = b.store.add_let(LetData {
        name,
        ty,
        written: Written::None,
        twin_of: None,
        value,
        body,
    });
    b.add(Term::Let(id))
}

/// One branch a test writes: its constructor, the names of its fields and its
/// body.
struct Case<'a> {
    ctor: CtorId,
    names: &'a [&'a str],
    body: TermId,
}

fn match_on(
    b: &mut Builder,
    scrutinee: TermId,
    type_con: TypeConId,
    motive: TermId,
    cases: &[Case<'_>],
) -> TermId {
    let motive_name = b.name("it");
    let branches: Vec<BranchData> = cases
        .iter()
        .map(|case| {
            let names: Vec<Name> = case.names.iter().map(|text| b.name(text)).collect();
            let hypotheses = b.store.add_telescope(&[]);
            BranchData {
                ctor: Some(case.ctor),
                names: b.store.add_names(&names),
                hypotheses,
                body: case.body,
            }
        })
        .collect();
    let range = b.store.add_branches(&branches);
    let id = b.store.add_match(MatchData {
        scrutinee,
        type_con: Some(type_con),
        motive_name,
        motive,
        branches: range,
        default: None,
    });
    b.add(Term::Match(id))
}

/// `spin: u64 = loop spin() unbounded { spin(); };`, a definition that may not
/// end (`lang.md` 2.8).
fn spinner(s: &mut Setup) -> GlobalId {
    let itself = s.b.var(0);
    let body = s.b.app(itself, &[]);
    let name = s.b.name("spin");
    let telescope = s.b.telescope(&[]);
    let id = s.b.store.add_fix(FixData {
        name,
        kind: FixKind::Loop,
        telescope,
        result: s.num,
        body,
        unfold: Unfold::Opaque,
    });
    let fix = s.b.add(Term::Fix(id));
    let body = s.b.app(fix, &[]);
    let num = s.num;
    s.b.define("spin", num, body)
}

// ---- the fixture -------------------------------------------------------------

/// The names every test is written against: a token with no size, a machine
/// integer that has one, an axiom that is erased because its result has a
/// size, and functions that take each at a mark.
struct Setup {
    b: Builder,
    /// `axiom Heap: Type;`, which has no size (`lang.md` 3.3).
    heap_id: GlobalId,
    heap: TermId,
    /// `extern u64: Type;`, which has a size.
    num: TermId,
    /// `axiom fact: u64;`. Its result has a size, so it is erased, and the
    /// `u64` it gives stands at origin 10.
    fact: GlobalId,
    /// `extern hold: function (* n: u64, 1 h: Heap) -> Heap;`
    hold: GlobalId,
    /// `extern hold_num: function (* n: u64, 1 h: Heap) -> u64;`
    hold_num: GlobalId,
    /// `extern apply_it: function (* f: function (1 h: Heap) -> u64, * n: u64) -> u64;`
    apply_it: GlobalId,
    /// `axiom other: u64;`, a second erased axiom. Its result stands at
    /// origin 11.
    other: GlobalId,
    /// `extern both: function (* a: u64, * b: u64) -> u64;`
    both: GlobalId,
    /// `extern ghost: function (n: u64, * m: u64) -> u64;`, whose first
    /// parameter is an erased position.
    ghost: GlobalId,
    /// `extern fresh: function (* n: u64) -> Heap;`
    fresh_heap: GlobalId,
    /// `extern apply_type: function (* f: function (T: Type) -> Type, * n: u64) -> u64;`
    apply_type: GlobalId,
    /// `extern join: function (1 a: Heap, 1 b: Heap) -> Heap;`
    join: GlobalId,
    /// `Two = type { one; two(* n: u64); };`, which is no subsingleton.
    two: TypeConId,
    one_of: CtorId,
    two_of: CtorId,
    two_ty: TermId,
}

impl Setup {
    fn new() -> Setup {
        let mut b = Builder::new();
        let sort = b.sort_of(SortClass::One);
        let heap_id = b.axiom("Heap", sort);
        let heap = b.global(heap_id);
        let sort = b.sort_of(SortClass::Many);
        let num_id = b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
        let num = b.global(num_id);
        b.signature.builtins_mut().u64_type = Some(num_id);

        // The place the chain of an erased axiom ends at.
        let result = global_at(&mut b, num_id, 10);
        let fact = b.axiom("fact", result);

        let two = b.declare_type("Two", &[], &[]);
        let two_ty = b.type_con(two);
        let one_of = b.declare_ctor(two, "one", &[], &[]);
        let count = b.binder(Mark::Many, "n", num);
        let two_of = b.declare_ctor(two, "two", &[count], &[]);

        let n = b.binder(Mark::Many, "n", num);
        let h = b.binder(Mark::One, "h", heap);
        let ty = b.pi(&[n, h], heap);
        let hold = b.declare_global("hold", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let n = b.binder(Mark::Many, "n", num);
        let h = b.binder(Mark::One, "h", heap);
        let ty = b.pi(&[n, h], num);
        let hold_num = b.declare_global(
            "hold_num",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        let h = b.binder(Mark::One, "h", heap);
        let taker = b.pi(&[h], num);
        let f = b.binder(Mark::Many, "f", taker);
        let n = b.binder(Mark::Many, "n", num);
        let ty = b.pi(&[f, n], num);
        let apply_it = b.declare_global(
            "apply_it",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        let result = global_at(&mut b, num_id, 11);
        let other = b.axiom("other", result);

        let a = b.binder(Mark::Many, "a", num);
        let c = b.binder(Mark::Many, "b", num);
        let ty = b.pi(&[a, c], num);
        let both = b.declare_global("both", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let shadow = b.binder(Mark::Erased, "n", num);
        let m = b.binder(Mark::Many, "m", num);
        let ty = b.pi(&[shadow, m], num);
        let ghost = b.declare_global("ghost", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let n = b.binder(Mark::Many, "n", num);
        let ty = b.pi(&[n], heap);
        let fresh_heap =
            b.declare_global("fresh", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let sort = b.sort();
        let t = b.binder(Mark::Erased, "T", sort);
        let sort = b.sort();
        let former = b.pi(&[t], sort);
        let f = b.binder(Mark::Many, "f", former);
        let n = b.binder(Mark::Many, "n", num);
        let ty = b.pi(&[f, n], num);
        let apply_type = b.declare_global(
            "apply_type",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        let a = b.binder(Mark::One, "a", heap);
        let c = b.binder(Mark::One, "b", heap);
        let ty = b.pi(&[a, c], heap);
        let join = b.declare_global("join", ty, None, Unfold::Transparent, GlobalKind::Extern);

        Setup {
            b,
            heap_id,
            heap,
            num,
            fact,
            hold,
            hold_num,
            apply_it,
            other,
            both,
            ghost,
            fresh_heap,
            apply_type,
            join,
            two,
            one_of,
            two_of,
            two_ty,
        }
    }

    /// `function (1 h: Heap) -> T`, the signature of something written to run.
    fn takes_a_heap(&mut self, result: TermId) -> TermId {
        let h = self.b.binder(Mark::One, "h", self.heap);
        self.b.pi(&[h], result)
    }
}

/// The fixture moved into a context, with the tables the pass reads and
/// writes.
struct Run {
    cx: Cx,
    levels: LevelGraph,
    info: CheckInfo,
    /// The globals whose type has no size.
    no_size: Vec<GlobalId>,
}

impl Run {
    fn of(mut s: Setup) -> Run {
        let levels = s.b.level_graph();
        let no_size = vec![s.heap_id];
        let cx = s.b.take_cx();
        Run {
            cx,
            levels,
            info: CheckInfo::default(),
            no_size,
        }
    }

    /// What the pass answers for one group, or a test that fails saying why.
    fn check(&mut self, group: &[GlobalId]) -> Vec<(GlobalId, Vec<CheckError>)> {
        match self.run(group) {
            Ok(answer) => answer,
            Err(error) => panic!("the core said: {error}"),
        }
    }

    fn run(&mut self, group: &[GlobalId]) -> Result<Vec<(GlobalId, Vec<CheckError>)>, CoreError> {
        let ids = self.no_size.clone();
        // A type of no size is one of the tokens, or one that a hypothesis in
        // scope covers (`lang.md` 3.3, the last rule), which the judgment
        // itself reads. Anything else has a size here.
        let no_size = move |cx: &mut Cx,
                            levels: &mut LevelGraph,
                            depth: Lvl,
                            value: &Value,
                            known: &[Value]| {
            for hypothesis in known {
                if covers(cx, levels, depth, hypothesis, value, 0)? {
                    return Ok(None);
                }
            }
            Ok(match value {
                Value::Rigid(Head::Global(id), spine) if spine.is_empty() && ids.contains(id) => {
                    None
                }
                _ => Some(SizeReason::Unknown),
            })
        };
        check_group(
            &mut self.cx,
            &mut self.levels,
            &mut self.info,
            group,
            &no_size,
        )
    }

    /// Whether the table says the global only works erased.
    fn erased(&self, id: GlobalId) -> bool {
        self.info
            .erased
            .get(id.index() as usize)
            .copied()
            .unwrap_or(false)
    }

    /// Fills what may not end for one group, as the driver does before this
    /// pass runs (`lang.md` 2.8).
    fn ends(&mut self, group: &[GlobalId]) {
        ok(fill_may_not_end(
            self.cx.store(),
            self.cx.signature(),
            group,
            &mut self.info,
        ));
    }

    /// Says that the global may not end, which the pass reads (`lang.md` 2.8).
    fn may_not_end(&mut self, id: GlobalId) {
        let at = id.index() as usize;
        if self.info.may_not_end.len() <= at {
            self.info.may_not_end.resize(at + 1, false);
        }
        self.info.may_not_end[at] = true;
    }
}

/// The errors the answer holds for one global, or a failure saying what came
/// instead.
fn errors_of(answer: &[(GlobalId, Vec<CheckError>)], id: GlobalId) -> &[CheckError] {
    match answer.iter().find(|(had, _)| *had == id) {
        Some((_, errors)) => errors,
        None => panic!("the answer holds no such global: {answer:#?}"),
    }
}

/// The one error a test expects for one global.
fn only(answer: &[(GlobalId, Vec<CheckError>)], id: GlobalId) -> &CheckError {
    match errors_of(answer, id) {
        [one] => one,
        other => panic!("expected one error, got {}: {other:#?}", other.len()),
    }
}

/// The ids of the answer, in the order it gives them.
fn ids(answer: &[(GlobalId, Vec<CheckError>)]) -> Vec<GlobalId> {
    answer.iter().map(|(id, _)| *id).collect()
}

// ---- an `axiom` and an `extern` ----------------------------------------------

#[test]
fn an_axiom_written_to_run_whose_parameter_has_a_size_says_so_and_is_not_erased() {
    let mut s = Setup::new();
    // `axiom take: function (1 x: u64) -> Heap;`
    let x = s.b.binder(Mark::One, "x", s.num);
    let ty = s.b.pi(&[x], s.heap);
    let take = s.b.axiom("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    // `1` says it was written to run, so handling a `u64` is an error of its
    // own at the declaration (`lang.md` 2.2): LUS6001, with the parameter,
    // its type and why that type has a size. The axiom is then read as if it
    // produced no code, so it is not erased.
    assert!(!run.erased(take));
    let error = only(&answer, take);
    assert_eq!(error.code, CheckCode::AxiomHandlesAValueWithASize);
    assert!(error.origin.is_checker());
    let keys: Vec<&str> = error.data.iter().map(|(key, _)| *key).collect();
    assert_eq!(keys, ["parameter", "type", "reason"]);
    assert!(matches!(error.data.first(), Some((_, Datum::Name(_)))));
    assert!(matches!(
        error.data.get(2),
        Some((_, Datum::Size(reason))) if **reason == SizeReason::Unknown
    ));
    assert_eq!(error.related.len(), 1);
}

#[test]
fn an_axiom_written_to_run_whose_result_has_a_size_says_so() {
    let mut s = Setup::new();
    // `axiom give: function (1 h: Heap) -> u64;`
    let ty = s.takes_a_heap(s.num);
    let give = s.b.axiom("give", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[give]);
    assert!(!run.erased(give));
    let error = only(&answer, give);
    assert_eq!(error.code, CheckCode::AxiomHandlesAValueWithASize);
    // The result has no name, so the error shows its type and why.
    let keys: Vec<&str> = error.data.iter().map(|(key, _)| *key).collect();
    assert_eq!(keys, ["type", "reason"]);
}

#[test]
fn a_caller_of_an_axiom_that_fails_its_size_check_reports_nothing_of_it() {
    let mut s = Setup::new();
    // `axiom give: function (1 h: Heap) -> u64;` and
    // `runner: function (1 h: Heap) -> u64 = function (1 h) { give(h) };`
    let ty = s.takes_a_heap(s.num);
    let give = s.b.axiom("give", ty);
    let ty = s.takes_a_heap(s.num);
    let head = global_at(&mut s.b, give, 30);
    let h = var(&mut s.b, 0);
    let call = s.b.app(head, &[h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let runner = s.b.define("runner", ty, body);
    let mut run = Run::of(s);
    let answer = run.check(&[give]);
    assert_eq!(
        only(&answer, give).code,
        CheckCode::AxiomHandlesAValueWithASize
    );
    // The axiom keeps its declared type and is read as if it produced no
    // code (`lang.md` 2.2), so the call is checked against that type and the
    // caller owes nothing for it.
    let answer = run.check(&[runner]);
    assert!(!run.erased(runner));
    assert!(errors_of(&answer, runner).is_empty());
}

#[test]
fn an_axiom_of_tokens_with_no_size_runs() {
    let mut s = Setup::new();
    // `axiom split: function (1 h: Heap) -> Heap;`, which produces no code.
    let ty = s.takes_a_heap(s.heap);
    let split = s.b.axiom("split", ty);
    let mut run = Run::of(s);
    run.check(&[split]);
    assert!(!run.erased(split));
}

#[test]
fn an_erased_parameter_of_an_axiom_is_no_runtime_parameter() {
    let mut s = Setup::new();
    // `axiom named: function (x: u64) -> Heap;`: nothing of `x` is handed
    // over, so the axiom still produces no code.
    let x = s.b.binder(Mark::Erased, "x", s.num);
    let ty = s.b.pi(&[x], s.heap);
    let named = s.b.axiom("named", ty);
    let mut run = Run::of(s);
    run.check(&[named]);
    assert!(!run.erased(named));
}

#[test]
fn an_axiom_whose_result_has_a_size_is_erased() {
    let s = Setup::new();
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact]);
    assert!(run.erased(fact));
    // No mark says it was written to run, so being erased is no error.
    assert!(errors_of(&answer, fact).is_empty());
}

#[test]
fn an_extern_is_never_erased() {
    let mut s = Setup::new();
    // `extern take: function (1 x: u64) -> Heap;`, which is an instruction.
    let x = s.b.binder(Mark::One, "x", s.num);
    let ty = s.b.pi(&[x], s.heap);
    let take =
        s.b.declare_global("take", ty, None, Unfold::Transparent, GlobalKind::Extern);
    let mut run = Run::of(s);
    run.check(&[take]);
    assert!(!run.erased(take));
}

// ---- a definition that gives a type ------------------------------------------

#[test]
fn a_definition_of_type_type_is_erased_with_no_count() {
    let mut s = Setup::new();
    // `Wrapper: Type = { held = Two; Two };`
    let sort = s.b.sort();
    let body = let_in(&mut s.b, "held", sort, s.two_ty, s.two_ty);
    let sort = s.b.sort();
    let wrapper = s.b.define("Wrapper", sort, body);
    let mut run = Run::of(s);
    let answer = run.check(&[wrapper]);
    assert!(run.erased(wrapper));
    assert!(errors_of(&answer, wrapper).is_empty());
    // Rule 3 of `lang.md` 1.3 decides it from the type alone, so no use in
    // the body was counted and the binding got no mark.
    assert!(run.info.let_marks.is_empty());
}

#[test]
fn a_definition_that_gives_a_type_under_a_parameter_is_erased() {
    let mut s = Setup::new();
    // `Holder: function (T: Type) -> Type = function (T) { Two };`
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let ty = s.b.pi(&[t], sort);
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let body = s.b.lam(&[t], s.two_ty);
    let holder = s.b.define("Holder", ty, body);
    let mut run = Run::of(s);
    run.check(&[holder]);
    assert!(run.erased(holder));
}

// ---- a lemma -----------------------------------------------------------------

#[test]
fn a_definition_that_mentions_an_erased_axiom_is_erased() {
    let mut s = Setup::new();
    // `lemma: u64 = fact;`
    let body = global_at(&mut s.b, s.fact, 30);
    let lemma = s.b.define("lemma", s.num, body);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, lemma]);
    assert!(run.erased(lemma));
    assert!(errors_of(&answer, lemma).is_empty());
}

#[test]
fn a_marked_parameter_keeps_the_error_of_a_mention() {
    let mut s = Setup::new();
    // `runner: function (1 h: Heap) -> Heap = function (1 h) { hold(fact, h) };`
    let ty = s.takes_a_heap(s.heap);
    let mention = global_at(&mut s.b, s.fact, 30);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let runner = s.b.define("runner", ty, body);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, runner]);
    // A mark counts uses at runtime, so the definition was written to run
    // (`lang.md` 1.2) and the mention is reported.
    assert!(!run.erased(runner));
    let error = only(&answer, runner);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(30));
    assert_eq!(error.data, vec![("definition", Datum::Global(fact))]);
}

#[test]
fn a_definition_that_matches_on_an_erased_value_is_erased() {
    let mut s = Setup::new();
    // `peek: function (d: Two) -> u64 = function (d) { match d { one => 0; two(n) => n } };`
    let d = s.b.binder(Mark::Erased, "d", s.two_ty);
    let ty = s.b.pi(&[d], s.num);
    let zero = s.b.u64_lit(0);
    let field = var(&mut s.b, 0);
    let scrutinee = var(&mut s.b, 0);
    let cases = [
        Case {
            ctor: s.one_of,
            names: &[],
            body: zero,
        },
        Case {
            ctor: s.two_of,
            names: &["n"],
            body: field,
        },
    ];
    let two = s.two;
    let num = s.num;
    let body = match_on(&mut s.b, scrutinee, two, num, &cases);
    let d = s.b.binder(Mark::Erased, "d", s.two_ty);
    let body = s.b.lam(&[d], body);
    let peek = s.b.define("peek", ty, body);
    let mut run = Run::of(s);
    let answer = run.check(&[peek]);
    assert!(run.erased(peek));
    assert!(errors_of(&answer, peek).is_empty());
}

#[test]
fn a_marked_parameter_keeps_the_error_of_a_match_on_an_erased_value() {
    let mut s = Setup::new();
    // The same match, in a function that also takes a `Heap` at `1`.
    let heap_binder = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Erased, "d", s.two_ty);
    let ty = s.b.pi(&[heap_binder, d], s.heap);
    let left = var(&mut s.b, 1);
    // The branch of `two` binds its field, so `h` stands one binder further.
    let right = var(&mut s.b, 2);
    let scrutinee = var(&mut s.b, 0);
    let cases = [
        Case {
            ctor: s.one_of,
            names: &[],
            body: left,
        },
        Case {
            ctor: s.two_of,
            names: &["n"],
            body: right,
        },
    ];
    let two = s.two;
    let heap = s.heap;
    let body = match_on(&mut s.b, scrutinee, two, heap, &cases);
    let heap_binder = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Erased, "d", s.two_ty);
    let body = s.b.lam(&[heap_binder, d], body);
    let peek = s.b.define("peek", ty, body);
    let mut run = Run::of(s);
    let answer = run.check(&[peek]);
    assert!(!run.erased(peek));
    assert_eq!(only(&answer, peek).code, CheckCode::RuntimeMatchOnErased);
}

// ---- the chain of an erased definition ---------------------------------------

/// `lemma: u64 = fact;` and `runner: function (1 h: Heap) -> Heap`, which
/// calls the lemma at runtime.
fn chain(s: &mut Setup) -> (GlobalId, GlobalId) {
    let body = global_at(&mut s.b, s.fact, 30);
    let lemma = s.b.define("lemma", s.num, body);

    let ty = s.takes_a_heap(s.heap);
    let mention = global_at(&mut s.b, lemma, 40);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let runner = s.b.define("runner", ty, body);
    (lemma, runner)
}

/// What the chain of a call of `lemma` at runtime has to say: where the lemma
/// mentions the axiom, and where the axiom hands over a value with a size.
fn chain_related() -> Vec<(Origin, &'static str)> {
    vec![
        (Origin(30), "what makes it erased"),
        (Origin(10), "the result that has a size"),
    ]
}

#[test]
fn a_call_of_a_lemma_names_why_the_lemma_is_erased() {
    let mut s = Setup::new();
    let (lemma, runner) = chain(&mut s);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, lemma, runner]);
    assert!(run.erased(lemma));
    assert!(errors_of(&answer, lemma).is_empty());
    let error = only(&answer, runner);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(40));
    assert_eq!(error.data, vec![("definition", Datum::Global(lemma))]);
    assert_eq!(error.related, chain_related());
}

#[test]
fn the_chain_reaches_a_lemma_of_another_group() {
    let mut s = Setup::new();
    let (lemma, runner) = chain(&mut s);
    let fact = s.fact;
    let mut run = Run::of(s);
    // The groups as the driver gives them: callees first, each on its own.
    run.check(&[fact]);
    run.check(&[lemma]);
    let answer = run.check(&[runner]);
    assert_eq!(only(&answer, runner).related, chain_related());
}

#[test]
fn a_definition_that_only_mentions_a_lemma_is_erased_too() {
    let mut s = Setup::new();
    let (lemma, _) = chain(&mut s);
    // `also: u64 = lemma;`
    let body = global_at(&mut s.b, lemma, 50);
    let also = s.b.define("also", s.num, body);
    let fact = s.fact;
    let mut run = Run::of(s);
    run.check(&[fact]);
    run.check(&[lemma]);
    let answer = run.check(&[also]);
    assert!(run.erased(also));
    assert!(errors_of(&answer, also).is_empty());
}

#[test]
fn a_chain_of_three_links_ends_at_the_axiom() {
    let mut s = Setup::new();
    // `deep: u64 = fact;`, `near: u64 = deep;`, and a runner that calls
    // `near` where the program runs.
    let body = global_at(&mut s.b, s.fact, 30);
    let deep = s.b.define("deep", s.num, body);
    let body = global_at(&mut s.b, deep, 31);
    let near = s.b.define("near", s.num, body);

    let ty = s.takes_a_heap(s.num);
    let mention = global_at(&mut s.b, near, 32);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold_num);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let runner = s.b.define("runner", ty, body);

    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, deep, near, runner]);
    assert_eq!(
        only(&answer, runner).related,
        vec![
            (Origin(31), "what makes it erased"),
            (Origin(30), "what makes it erased"),
            (Origin(10), "the result that has a size"),
        ]
    );
}

#[test]
fn a_chain_over_a_cycle_names_each_definition_once() {
    let mut s = Setup::new();
    // `ping: u64 = pong;` and `pong: u64 = hold_num(fact, ping)` mention each
    // other, and a runner calls `ping` where the program runs.
    let ping =
        s.b.declare_global("ping", s.num, None, Unfold::Transparent, GlobalKind::Def);
    let pong =
        s.b.declare_global("pong", s.num, None, Unfold::Transparent, GlobalKind::Def);
    let mention = global_at(&mut s.b, pong, 60);
    ok(s.b.signature.set_global_body(ping, mention));
    let head = s.b.global(s.both);
    let mention = global_at(&mut s.b, ping, 61);
    let fact_at = global_at(&mut s.b, s.fact, 62);
    let body = s.b.app(head, &[mention, fact_at]);
    ok(s.b.signature.set_global_body(pong, body));

    let ty = s.takes_a_heap(s.num);
    let mention = global_at(&mut s.b, ping, 63);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold_num);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let runner = s.b.define("runner", ty, body);

    let fact = s.fact;
    let mut run = Run::of(s);
    run.check(&[fact]);
    run.check(&[ping, pong]);
    let answer = run.check(&[runner]);
    // `pong` names `ping` again, and the chain stops there.
    assert_eq!(
        only(&answer, runner).related,
        vec![
            (Origin(60), "what makes it erased"),
            (Origin(61), "what makes it erased"),
        ]
    );
}

#[test]
fn the_chain_names_the_first_mention_of_the_source() {
    let mut s = Setup::new();
    // `mix: u64 = { x = other; both(x, fact) };`. The body of a binding is
    // counted before its value, so the walk meets the mention of `fact`
    // first and the source has the mention of `other` first.
    let value = global_at(&mut s.b, s.other, 80);
    let x = var(&mut s.b, 0);
    let mention = global_at(&mut s.b, s.fact, 81);
    let head = s.b.global(s.both);
    let body = s.b.app(head, &[x, mention]);
    let body = let_at(&mut s.b, 82, "x", s.num, value, body);
    let mix = s.b.define("mix", s.num, body);

    let ty = s.takes_a_heap(s.num);
    let names = global_at(&mut s.b, mix, 83);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold_num);
    let call = s.b.app(head, &[names, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let runner = s.b.define("runner", ty, body);

    let fact = s.fact;
    let other = s.other;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, other, mix, runner]);
    assert!(run.erased(mix));
    assert_eq!(
        only(&answer, runner).related,
        vec![
            (Origin(80), "what makes it erased"),
            (Origin(11), "the result that has a size"),
        ]
    );
}

#[test]
#[ignore = "LATER: K2b"]
fn a_chain_that_ends_at_a_definition_of_a_type_counts_nothing_in_it() {
    let mut s = Setup::new();
    // `Holder: function (T: Type) -> Type = function (T) { held = Two; Two };`
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let sort = s.b.sort();
    let ty = pi_at(&mut s.b, 90, &[t], sort);
    let sort = s.b.sort();
    let body = let_in(&mut s.b, "held", sort, s.two_ty, s.two_ty);
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let body = s.b.lam(&[t], body);
    let holder = s.b.define("Holder", ty, body);

    // `lemma: u64 = apply_type(Holder, 0);`
    let mention = global_at(&mut s.b, holder, 91);
    let zero = s.b.u64_lit(0);
    let head = s.b.global(s.apply_type);
    let body = s.b.app(head, &[mention, zero]);
    let lemma = s.b.define("lemma", s.num, body);

    let ty = s.takes_a_heap(s.num);
    let names = global_at(&mut s.b, lemma, 92);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold_num);
    let call = s.b.app(head, &[names, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let runner = s.b.define("runner", ty, body);

    let mut run = Run::of(s);
    run.check(&[holder]);
    run.check(&[lemma]);
    let answer = run.check(&[runner]);
    assert_eq!(
        only(&answer, runner).related,
        vec![
            (Origin(91), "what makes it erased"),
            (Origin(90), "a definition of a type"),
        ]
    );
    // Rule 3 of `lang.md` 1.3 counts no use in a definition that gives a
    // type, so the binding inside `Holder` never got a mark.
    assert!(run.info.let_marks.is_empty());
}

// ---- what may not end --------------------------------------------------------

#[test]
fn a_definition_that_may_not_end_is_never_erased() {
    let mut s = Setup::new();
    let body = global_at(&mut s.b, s.fact, 30);
    let lemma = s.b.define("lemma", s.num, body);
    let fact = s.fact;
    let mut run = Run::of(s);
    run.check(&[fact]);
    // `lang.md` 2.8: what may not end is never erased, so the mention is
    // reported instead.
    run.may_not_end(lemma);
    let answer = run.check(&[lemma]);
    assert!(!run.erased(lemma));
    let error = only(&answer, lemma);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(30));
}

// ---- a cycle -----------------------------------------------------------------

#[test]
fn a_cycle_is_counted_again_when_one_member_turns_erased() {
    let mut s = Setup::new();
    // `ping: u64 = pong;` and `pong: u64 = apply_it(ping_taker, fact);` are a
    // cycle of forward declarations. `pong` turns erased first, and `ping` is
    // counted again and follows.
    let ping =
        s.b.declare_global("ping", s.num, None, Unfold::Transparent, GlobalKind::Def);
    let pong =
        s.b.declare_global("pong", s.num, None, Unfold::Transparent, GlobalKind::Def);
    let mention = global_at(&mut s.b, pong, 60);
    ok(s.b.signature.set_global_body(ping, mention));
    // `pong` mentions `ping` and the axiom, and gives a `u64`.
    let head = s.b.global(s.hold_num);
    let mention = global_at(&mut s.b, ping, 63);
    let fact_at = global_at(&mut s.b, s.fact, 64);
    let body = s.b.app(head, &[fact_at, mention]);
    ok(s.b.signature.set_global_body(pong, body));
    let fact = s.fact;
    let mut run = Run::of(s);
    run.check(&[fact]);
    let answer = run.check(&[ping, pong]);
    assert!(run.erased(ping));
    assert!(run.erased(pong));
    assert!(errors_of(&answer, ping).is_empty());
    assert!(errors_of(&answer, pong).is_empty());
}

#[test]
fn a_member_of_a_cycle_written_to_run_keeps_its_errors() {
    let mut s = Setup::new();
    // `runner: function (1 h: Heap) -> u64 = function (1 h) { hold_num(ghost, h) };`
    // `ghost: u64 = apply_it(runner, fact);`
    let ty = s.takes_a_heap(s.num);
    let runner =
        s.b.declare_global("runner", ty, None, Unfold::Transparent, GlobalKind::Def);
    let ghost =
        s.b.declare_global("ghost", s.num, None, Unfold::Transparent, GlobalKind::Def);

    let head = s.b.global(s.hold_num);
    let mention = global_at(&mut s.b, ghost, 70);
    let h = var(&mut s.b, 0);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    ok(s.b.signature.set_global_body(runner, body));

    let head = s.b.global(s.apply_it);
    let mention = global_at(&mut s.b, runner, 71);
    let fact_at = global_at(&mut s.b, s.fact, 72);
    let body = s.b.app(head, &[mention, fact_at]);
    ok(s.b.signature.set_global_body(ghost, body));

    let fact = s.fact;
    let mut run = Run::of(s);
    run.check(&[fact]);
    let answer = run.check(&[runner, ghost]);
    assert!(run.erased(ghost));
    assert!(!run.erased(runner));
    let error = only(&answer, runner);
    assert_eq!(error.origin, Origin(70));
    assert_eq!(error.data, vec![("definition", Datum::Global(ghost))]);
    assert_eq!(
        error.related,
        vec![
            (Origin(72), "what makes it erased"),
            (Origin(10), "the result that has a size"),
        ]
    );
}

// ---- a curried signature -----------------------------------------------------

#[test]
fn a_mark_in_a_later_function_type_says_the_definition_runs() {
    let mut s = Setup::new();
    // `runner: function (T: Type) -> function (1 h: Heap) -> Heap`, which calls
    // an erased axiom.
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let inner = s.takes_a_heap(s.heap);
    let ty = s.b.pi(&[t], inner);

    let mention = global_at(&mut s.b, s.fact, 30);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let body = s.b.lam(&[t], body);
    let runner = s.b.define("runner", ty, body);

    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, runner]);
    // The mark stands in the second function type, and a mark counts uses at
    // runtime wherever it is written (`lang.md` 1.2).
    assert!(!run.erased(runner));
    assert_eq!(only(&answer, runner).origin, Origin(30));
}

#[test]
fn a_copyable_parameter_says_the_definition_runs_as_much_as_an_owned_one() {
    let mut s = Setup::new();
    // `runner: function (T: Type) -> function (* n: u64) -> u64`.
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let n = s.b.binder(Mark::Many, "n", s.num);
    let inner = s.b.pi(&[n], s.num);
    let ty = s.b.pi(&[t], inner);

    let mention = global_at(&mut s.b, s.fact, 30);
    let n_use = var(&mut s.b, 0);
    let head = s.b.global(s.both);
    let call = s.b.app(head, &[mention, n_use]);
    let n = s.b.binder(Mark::Many, "n", s.num);
    let body = s.b.lam(&[n], call);
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let body = s.b.lam(&[t], body);
    let runner = s.b.define("runner", ty, body);

    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, runner]);
    assert!(!run.erased(runner));
    assert_eq!(only(&answer, runner).origin, Origin(30));
}

// ---- a name that stands for another ------------------------------------------

#[test]
fn an_alias_that_one_branch_does_not_use_is_not_blamed_on_a_branch() {
    let mut s = Setup::new();
    // `picky: function (1 h: Heap, * d: Two) -> Heap`, whose body is
    // `held = h; match d { one => hold(0, held), two(n) => fresh(n) }`.
    let h = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let ty = s.b.pi(&[h, d], s.heap);

    let held = var_at(&mut s.b, 0, 41);
    let zero = s.b.u64_lit(0);
    let head = s.b.global(s.hold);
    let used = s.b.app(head, &[zero, held]);
    let field = var(&mut s.b, 0);
    let head = s.b.global(s.fresh_heap);
    let dropped = s.b.app(head, &[field]);
    let scrutinee = var_at(&mut s.b, 1, 43);
    let cases = [
        Case {
            ctor: s.one_of,
            names: &[],
            body: used,
        },
        Case {
            ctor: s.two_of,
            names: &["n"],
            body: dropped,
        },
    ];
    let two = s.two;
    let heap = s.heap;
    let body = match_on(&mut s.b, scrutinee, two, heap, &cases);
    let value = var_at(&mut s.b, 1, 44);
    let body = let_at(&mut s.b, 45, "held", s.heap, value, body);
    let h = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let body = s.b.lam(&[h, d], body);
    let picky = s.b.define("picky", ty, body);

    let mut run = Run::of(s);
    let answer = run.check(&[picky]);
    let error = only(&answer, picky);
    // `held` is a `Heap`, owned, and the branches disagree on it: the error
    // stands on the path that does not use it and names the use on the other
    // (`lang.md` 1.1). Its value `h` is read once, where the binding stands.
    assert_eq!(error.code, CheckCode::Usage);
    assert_eq!(error.data.last(), Some(&("count", Datum::Text("0 times"))));
    assert_eq!(error.related, vec![(Origin(41), "used here")]);
}

#[test]
fn one_binding_is_named_when_aliases_stand_on_one_another() {
    let mut s = Setup::new();
    // `twice: function (1 h: Heap) -> Heap = function (1 h) { a = h; b = a;
    // join(b, b) };`
    let ty = s.takes_a_heap(s.heap);
    let first = var_at(&mut s.b, 0, 60);
    let second = var_at(&mut s.b, 0, 61);
    let head = s.b.global(s.join);
    let body = s.b.app(head, &[first, second]);
    let alias = var(&mut s.b, 0);
    let body = let_at(&mut s.b, 51, "b", s.heap, alias, body);
    let value = var(&mut s.b, 0);
    let body = let_at(&mut s.b, 50, "a", s.heap, value, body);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], body);
    let twice = s.b.define("twice", ty, body);

    let mut run = Run::of(s);
    let answer = run.check(&[twice]);
    let error = only(&answer, twice);
    // `b` is a `Heap`, owned, and its name is what was read twice. The
    // values of the bindings are each read once (`lang.md` 1.2).
    assert_eq!(error.code, CheckCode::Usage);
    assert_eq!(error.origin, Origin(61));
    assert_eq!(error.related, vec![(Origin(60), "first use")]);
}

// ---- what a type stands for -------------------------------------------------

#[test]
fn a_parameter_whose_type_is_written_under_another_name_is_read_through() {
    let mut s = Setup::new();
    // `Token: Type = Heap;` and `axiom pass: function (1 t: Token) -> Heap;`.
    // `Token` is `Heap`, which has no size, so the axiom produces no code.
    let sort = s.b.sort();
    let token = s.b.define("Token", sort, s.heap);
    let named = s.b.global(token);
    let t = s.b.binder(Mark::One, "t", named);
    let ty = s.b.pi(&[t], s.heap);
    let pass = s.b.axiom("pass", ty);
    let mut run = Run::of(s);
    run.check(&[token]);
    run.check(&[pass]);
    assert!(!run.erased(pass));
}

// ---- errors that are no reason to erase --------------------------------------

#[test]
fn an_erased_kind_beside_a_usage_error_is_reported() {
    let mut s = Setup::new();
    let spin = spinner(&mut s);
    // `mixed: u64 = { x: Heap = spin(); both(fact, 0) };`. The binding is
    // owned (`lang.md` 1.2) and nothing uses it.
    let value = global_at(&mut s.b, spin, 95);
    let mention = global_at(&mut s.b, s.fact, 96);
    let zero = s.b.u64_lit(0);
    let head = s.b.global(s.both);
    let body = s.b.app(head, &[mention, zero]);
    let body = let_at(&mut s.b, 97, "x", s.heap, value, body);
    let mixed = s.b.define("mixed", s.num, body);

    let fact = s.fact;
    let mut run = Run::of(s);
    run.ends(&[spin]);
    run.check(&[fact]);
    let answer = run.check(&[mixed]);
    // One of the two errors is no reason to be erased, so both are reported.
    assert!(!run.erased(mixed));
    let codes: Vec<CheckCode> = errors_of(&answer, mixed)
        .iter()
        .map(|error| error.code)
        .collect();
    assert_eq!(
        codes,
        vec![CheckCode::ErasedDefinitionAtRuntime, CheckCode::Usage]
    );
}

#[test]
fn what_may_not_end_in_an_erased_position_is_no_reason_to_erase() {
    let mut s = Setup::new();
    let spin = spinner(&mut s);
    // `lemma: u64 = ghost(spin(), 0);`, whose first argument is an erased
    // position (`lang.md` 2.8).
    let mention = global_at(&mut s.b, spin, 98);
    let zero = s.b.u64_lit(0);
    let head = s.b.global(s.ghost);
    let body = s.b.app(head, &[mention, zero]);
    let lemma = s.b.define("lemma", s.num, body);

    let mut run = Run::of(s);
    run.ends(&[spin]);
    let answer = run.check(&[lemma]);
    assert!(!run.erased(lemma));
    let error = only(&answer, lemma);
    assert_eq!(error.code, CheckCode::MayNotEndInErasedPosition);
    assert_eq!(error.origin, Origin(98));
}

#[test]
fn a_definition_that_runs_is_left_alone() {
    let mut s = Setup::new();
    // `clean: function (1 h: Heap) -> Heap = function (1 h) { hold(0, h) };`
    let ty = s.takes_a_heap(s.heap);
    let zero = s.b.u64_lit(0);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold);
    let call = s.b.app(head, &[zero, h]);
    let binder = s.b.binder(Mark::One, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let clean = s.b.define("clean", ty, body);
    let mut run = Run::of(s);
    let answer = run.check(&[clean]);
    assert!(!run.erased(clean));
    assert!(errors_of(&answer, clean).is_empty());
}

// ---- the shape of the answer -------------------------------------------------

#[test]
fn the_answer_holds_every_global_in_the_order_of_the_group() {
    let mut s = Setup::new();
    let (lemma, runner) = chain(&mut s);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[runner, fact, lemma]);
    assert_eq!(ids(&answer), vec![runner, fact, lemma]);
}

#[test]
fn a_global_the_signature_does_not_hold_is_an_error_and_not_a_crash() {
    let s = Setup::new();
    let mut run = Run::of(s);
    let missing = GlobalId::new(4_000);
    assert_eq!(run.run(&[missing]).err(), Some(CoreError::BadId));
}

// ---- the marks of a callee under binders -------------------------------------

#[test]
fn the_binders_of_a_callee_are_read_at_the_depth_it_was_found() {
    let mut s = Setup::new();
    let ty = s.takes_a_heap(s.num);
    let run = Run::of(s);
    let value = ok(eval_at(&run.cx, &Env::empty(), ty, 0));
    // `1 h: Heap` is `1` whatever the argument is.
    let args = [Value::U64(0)];
    let locals = Locals::new();
    assert_eq!(
        ok(callee_binders_at(&run.cx, &locals, &value, &args, 1)),
        vec![Class::One]
    );
    assert_eq!(
        callee_binders_at(&run.cx, &locals, &value, &args, MAX_DEPTH).err(),
        Some(CoreError::TooDeep)
    );
}

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

// ---- a hypothesis that says a type has no size -------------------------------

/// `axiom NoSize: function (T: Type) -> Type;`, and the term that names it.
/// The signature has to know it, because the pass reads a binder of that type
/// as a hypothesis (`lang.md` 3.3, the last rule).
fn with_no_size(s: &mut Setup) -> TermId {
    let sort = s.b.sort();
    let t = s.b.binder(Mark::Erased, "T", sort);
    let sort = s.b.sort();
    let ty = s.b.pi(&[t], sort);
    let id = s.b.axiom("NoSize", ty);
    s.b.signature.builtins_mut().no_size = Some(id);
    s.b.global(id)
}

#[test]
fn a_hypothesis_before_a_parameter_says_its_type_has_no_size() {
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    // `axiom take: function (flat: NoSize(u64), 1 x: u64) -> Heap;`
    let said = s.b.app(head, &[s.num]);
    let flat = s.b.binder(Mark::Erased, "flat", said);
    let x = s.b.binder(Mark::One, "x", s.num);
    let ty = s.b.pi(&[flat, x], s.heap);
    let take = s.b.axiom("take", ty);
    let mut run = Run::of(s);
    run.check(&[take]);
    assert!(!run.erased(take));
}

#[test]
fn a_hypothesis_after_the_parameter_it_speaks_of_is_read() {
    // A call gives every argument of a list at once, so a hypothesis counts
    // for every binder of its list, whatever its place (`lang.md` 2.2).
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    let said = s.b.app(head, &[s.num]);
    let x = s.b.binder(Mark::One, "x", s.num);
    let flat = s.b.binder(Mark::Erased, "flat", said);
    let ty = s.b.pi(&[x, flat], s.heap);
    let take = s.b.axiom("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert!(errors_of(&answer, take).is_empty());
}

#[test]
fn a_hypothesis_in_an_earlier_list_is_read_in_a_later_one() {
    // `axiom take: function (flat: NoSize(u64)) -> function (1 x: u64) -> Heap;`
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    let said = s.b.app(head, &[s.num]);
    let x = s.b.binder(Mark::One, "x", s.num);
    let inner = s.b.pi(&[x], s.heap);
    let flat = s.b.binder(Mark::Erased, "flat", said);
    let ty = s.b.pi(&[flat], inner);
    let take = s.b.axiom("take", ty);
    let mut run = Run::of(s);
    run.check(&[take]);
    assert!(!run.erased(take));
}

/// `axiom take: function (F: function (n: u64) -> Type, k: u64, 1 x: F(k),
/// flat: function (n: u64) -> NoSize(S)) -> Heap;`, where `subject` writes
/// `S` under every binder before it and `n`.
fn family_axiom(s: &mut Setup, subject: impl Fn(&mut Builder) -> TermId) -> GlobalId {
    let head = with_no_size(s);
    let n = s.b.binder(Mark::Erased, "n", s.num);
    let sort = s.b.sort();
    let former = s.b.pi(&[n], sort);
    let f = s.b.binder(Mark::Erased, "F", former);
    let k = s.b.binder(Mark::Erased, "k", s.num);
    // Under `F` and `k`, `F(k)` is `#1(#0)`.
    let (f_here, k_here) = (s.b.var(1), s.b.var(0));
    let applied = s.b.app(f_here, &[k_here]);
    let x = s.b.binder(Mark::One, "x", applied);
    // The hypothesis stands under `F`, `k` and `x`, and its own `n`.
    let said_of = subject(&mut s.b);
    let said = s.b.app(head, &[said_of]);
    let n = s.b.binder(Mark::Erased, "n", s.num);
    let family = s.b.pi(&[n], said);
    let flat = s.b.binder(Mark::Erased, "flat", family);
    let ty = s.b.pi(&[f, k, x, flat], s.heap);
    s.b.axiom("take", ty)
}

#[test]
fn a_hypothesis_about_a_family_covers_the_member_a_match_finds() {
    // `flat: function (n: u64) -> NoSize(F(n))` says it of every `F(n)`, and
    // matching `F(n)` against `F(k)` finds `n = k` (`lang.md` 3.3). It stands
    // after `x`, which it speaks of, and is read all the same.
    let mut s = Setup::new();
    let take = family_axiom(&mut s, |b| {
        // Under `F`, `k`, `x` and `n`, `F(n)` is `#3(#0)`.
        let f = b.var(3);
        let n = b.var(0);
        b.app(f, &[n])
    });
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert!(errors_of(&answer, take).is_empty());
}

#[test]
fn a_hypothesis_whose_parameter_the_match_leaves_unbound_says_nothing() {
    // `flat: function (n: u64) -> NoSize(F(k))` names no `n` in its subject,
    // so no match can say which `n` it is, and it covers nothing: `x` has a
    // size, and the axiom is refused.
    let mut s = Setup::new();
    let take = family_axiom(&mut s, |b| {
        // Under `F`, `k`, `x` and `n`, `F(k)` is `#3(#2)`.
        let f = b.var(3);
        let k = b.var(2);
        b.app(f, &[k])
    });
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert_eq!(
        only(&answer, take).code,
        CheckCode::AxiomHandlesAValueWithASize
    );
}

#[test]
fn a_hypothesis_in_a_later_list_is_not_read_in_an_earlier_one() {
    // `axiom take: function (1 x: u64) -> function (flat: NoSize(u64)) -> Heap;`
    // A call of the first list gives `x` before any `flat` is given, so the
    // hypothesis says nothing of it (`lang.md` 2.2): `x` has a size.
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    let said = s.b.app(head, &[s.num]);
    let flat = s.b.binder(Mark::Erased, "flat", said);
    let inner = s.b.pi(&[flat], s.heap);
    let x = s.b.binder(Mark::One, "x", s.num);
    let ty = s.b.pi(&[x], inner);
    let take = s.b.axiom("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    let error = only(&answer, take);
    assert_eq!(error.code, CheckCode::AxiomHandlesAValueWithASize);
    let keys: Vec<&str> = error.data.iter().map(|(key, _)| *key).collect();
    assert_eq!(keys, ["parameter", "type", "reason"]);
}

#[test]
fn a_hypothesis_before_the_result_says_the_result_has_no_size() {
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    let said = s.b.app(head, &[s.num]);
    let flat = s.b.binder(Mark::Erased, "flat", said);
    let ty = s.b.pi(&[flat], s.num);
    let give = s.b.axiom("give", ty);
    let mut run = Run::of(s);
    run.check(&[give]);
    assert!(!run.erased(give));
}
