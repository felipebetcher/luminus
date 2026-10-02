//! Which definitions only work erased (lang.md 1.2 and 1.3), on terms and
//! signatures made by hand with `lus_core::testing`.
//!
//! Each test declares the globals of one group as the elaborator would leave
//! them, runs [`check_group`] and reads what came back: the table of erased
//! definitions, and the errors to report for each global.
//!
//! A definition runs or is erased by the class of its type (`lang.md` 1.2):
//! `Heap` is declared `1 Type`, `u64` is declared `* Type` and `Fact` is
//! declared `0 Type`, so a result of `Fact` is erased, a result of `Heap` or
//! `u64` runs, and a bare `T` with `T: Type` is tried in runtime mode.
//!
//! "No size" is the driver's answer (lang.md 3.3), so the fixture gives one:
//! `Heap` is a token with no size, and every other type has one.
//!
//! The last part is the three kinds of `lang.md` 1.2 on the fixture of
//! tokens, where `Heap` is declared `tracked Type`: a definition is erased,
//! is tracked, or runs.

use lus_core::check::ends::fill_may_not_end;
use lus_core::check::erased::check_group;
use lus_core::check::nosize::{SizeReason, covers};
use lus_core::check::typing::{Locals, callee_binders_at};
use lus_core::check::{CheckCode, CheckError, CheckInfo, Datum, Kind};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, eval_at};
use lus_core::ids::{Class, CtorId, GlobalId, Ix, Lvl, Mark, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::term::{
    Binder, BranchData, FixData, FixKind, LetData, MatchData, PiClass, SortClass, Term, Unfold,
    Written,
};
use lus_core::testing::{Builder, Tokens};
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
    pi_of_at(b, origin, binders, result, PiClass::Computed)
}

fn pi_of_at(
    b: &mut Builder,
    origin: u32,
    binders: &[Binder],
    result: TermId,
    class: PiClass,
) -> TermId {
    let telescope = b.telescope(binders);
    b.add_at(Term::Pi(telescope, result, class), Origin(origin))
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
/// integer that has one, a type of class `0`, two declarations that are
/// erased because a parameter has a size, and functions that take each.
struct Setup {
    b: Builder,
    /// `extern Heap: 1 Type;`, which has no size (`lang.md` 3.3).
    heap_id: GlobalId,
    heap: TermId,
    /// `extern u64: * Type;`, which has a size.
    num: TermId,
    /// `extern Fact: 0 Type;`, the type of a fact.
    fact_id: GlobalId,
    fact_ty: TermId,
    /// `extern fact: function (x: u64) -> Fact;`, a `0 function` by its
    /// result. `x` has a size, so it is erased, and the `u64` it takes stands
    /// at origin 10.
    fact: GlobalId,
    /// `extern other: function (x: u64) -> Fact;`, a second one. Its `u64`
    /// stands at origin 11.
    other: GlobalId,
    /// `extern hold: function (n: u64, h: Heap) -> Heap;`
    hold: GlobalId,
    /// `extern hold_num: function (n: u64, h: Heap) -> u64;`
    hold_num: GlobalId,
    /// `extern hold_any: function (T: 0 Type, n: u64, x: T) -> T;`, whose
    /// result is of the class of `T`.
    hold_any: GlobalId,
    /// `extern both: function (a: u64, b: u64) -> u64;`
    both: GlobalId,
    /// `extern ghost: function (n: 0 u64, m: u64) -> u64;`, whose first
    /// parameter is an erased position.
    ghost: GlobalId,
    /// `extern fresh: function (n: u64) -> Heap;`
    fresh_heap: GlobalId,
    /// `extern join: function (a: Heap, b: Heap) -> Heap;`
    join: GlobalId,
    /// `Two = type { one; two(n: u64); };`, which is no subsingleton.
    two: TypeConId,
    one_of: CtorId,
    two_of: CtorId,
    two_ty: TermId,
}

impl Setup {
    fn new() -> Setup {
        let mut b = Builder::new();
        let sort = b.sort_of(SortClass::One);
        let heap_id = b.declare("Heap", sort);
        let heap = b.global(heap_id);
        let sort = b.sort_of(SortClass::Many);
        let num_id = b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
        let num = b.global(num_id);
        b.signature.builtins_mut().u64_type = Some(num_id);
        let sort = b.sort_of(SortClass::Zero);
        let fact_id = b.declare("Fact", sort);
        let fact_ty = b.global(fact_id);

        // The places the chain of an erased declaration ends at.
        let taken = global_at(&mut b, num_id, 10);
        let x = b.written(Written::None, "x", taken);
        let ty = b.pi(&[x], fact_ty);
        let fact = b.declare("fact", ty);
        let taken = global_at(&mut b, num_id, 11);
        let x = b.written(Written::None, "x", taken);
        let ty = b.pi(&[x], fact_ty);
        let other = b.declare("other", ty);

        let two = b.declare_type("Two", &[], &[]);
        let two_ty = b.type_con(two);
        let one_of = b.declare_ctor(two, "one", &[], &[]);
        let count = b.written(Written::None, "n", num);
        let two_of = b.declare_ctor(two, "two", &[count], &[]);

        let n = b.written(Written::None, "n", num);
        let h = b.written(Written::None, "h", heap);
        let ty = b.pi(&[n, h], heap);
        let hold = b.declare("hold", ty);

        let n = b.written(Written::None, "n", num);
        let h = b.written(Written::None, "h", heap);
        let ty = b.pi(&[n, h], num);
        let hold_num = b.declare("hold_num", ty);

        let sort = b.sort();
        let t = b.erased("T", sort);
        let n = b.written(Written::None, "n", num);
        let carrier = b.var(1);
        let x = b.written(Written::None, "x", carrier);
        let result = b.var(2);
        let ty = b.pi(&[t, n, x], result);
        let hold_any = b.declare("hold_any", ty);

        let a = b.written(Written::None, "a", num);
        let c = b.written(Written::None, "b", num);
        let ty = b.pi(&[a, c], num);
        let both = b.declare("both", ty);

        let shadow = b.erased("n", num);
        let m = b.written(Written::None, "m", num);
        let ty = b.pi(&[shadow, m], num);
        let ghost = b.declare("ghost", ty);

        let n = b.written(Written::None, "n", num);
        let ty = b.pi(&[n], heap);
        let fresh_heap = b.declare("fresh", ty);

        let a = b.written(Written::None, "a", heap);
        let c = b.written(Written::None, "b", heap);
        let ty = b.pi(&[a, c], heap);
        let join = b.declare("join", ty);

        Setup {
            b,
            heap_id,
            heap,
            num,
            fact_id,
            fact_ty,
            fact,
            other,
            hold,
            hold_num,
            hold_any,
            both,
            ghost,
            fresh_heap,
            join,
            two,
            one_of,
            two_of,
            two_ty,
        }
    }

    /// `function (h: Heap) -> T`, the signature of something that runs when
    /// `T` is of class `1` or `*`.
    fn takes_a_heap(&mut self, result: TermId) -> TermId {
        let h = self.b.written(Written::None, "h", self.heap);
        self.b.pi(&[h], result)
    }

    /// `function (h: Heap) -> Heap = function (h) { hold(value, h) }`, a
    /// definition that runs and uses `value` at runtime.
    fn runner(&mut self, value: TermId) -> GlobalId {
        let ty = self.takes_a_heap(self.heap);
        let h = var(&mut self.b, 0);
        let head = self.b.global(self.hold);
        let call = self.b.app(head, &[value, h]);
        let binder = self.b.written(Written::None, "h", self.heap);
        let body = self.b.lam(&[binder], call);
        self.b.define("runner", ty, body)
    }

    /// `function (T: Type, t: T) -> T`, whose result is of a class not known.
    fn tried_type(&mut self) -> TermId {
        let sort = self.b.sort();
        let t = self.b.erased("T", sort);
        let carrier = self.b.var(0);
        let x = self.b.written(Written::None, "t", carrier);
        let result = self.b.var(1);
        self.b.pi(&[t, x], result)
    }

    /// `function (T, t) { body }`, where `body` stands under `T` and `t`.
    fn tried_lam(&mut self, body: TermId) -> TermId {
        let sort = self.b.sort();
        let t = self.b.erased("T", sort);
        let carrier = self.b.var(0);
        let x = self.b.written(Written::None, "t", carrier);
        self.b.lam(&[t, x], body)
    }

    /// `hold_any(T, value, t)` under `T`, `t` and `above` binders more.
    fn hold_any_under(&mut self, above: u32, value: TermId) -> TermId {
        let big = var(&mut self.b, above + 1);
        let small = var(&mut self.b, above);
        let head = self.b.global(self.hold_any);
        self.b.app(head, &[big, value, small])
    }

    /// `name: function (T: Type, t: T) -> T = function (T, t) { hold_any(T,
    /// value, t) }`: its result is of a class not known, so it is tried in
    /// runtime mode, and `value` is what it uses at runtime.
    fn tried(&mut self, name: &str, value: TermId) -> GlobalId {
        let ty = self.tried_type();
        let call = self.hold_any_under(0, value);
        let body = self.tried_lam(call);
        self.b.define(name, ty, body)
    }

    /// The same, declared with no body yet, for a cycle.
    fn tried_forward(&mut self, name: &str) -> GlobalId {
        let ty = self.tried_type();
        self.b
            .declare_global(name, ty, None, Unfold::Transparent, GlobalKind::Def)
    }

    /// Gives a forward declaration of [`Setup::tried_forward`] its body.
    fn set_tried(&mut self, id: GlobalId, value: TermId) {
        let call = self.hold_any_under(0, value);
        let body = self.tried_lam(call);
        ok(self.b.signature.set_global_body(id, body));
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
        self.kind(id) == Kind::Erased
    }

    /// The kind the table has for the global: one it does not reach runs.
    fn kind(&self, id: GlobalId) -> Kind {
        self.info
            .erased
            .get(id.index() as usize)
            .copied()
            .unwrap_or_default()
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

/// The keys an error shows, in order.
fn keys(error: &CheckError) -> Vec<&str> {
    error.data.iter().map(|(key, _)| *key).collect()
}

// ---- a declaration -----------------------------------------------------------

#[test]
fn a_zero_function_written_to_run_whose_parameter_has_a_size_says_so_and_is_not_erased() {
    let mut s = Setup::new();
    // `extern take: 0 function (x: u64) -> Heap;`
    let x = s.b.written(Written::None, "x", s.num);
    let ty = s.b.pi_of(&[x], s.heap, PiClass::Zero);
    let take = s.b.declare("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    // A result of class `1` says it was written to run, so handling a `u64`
    // is an error of its own at the declaration (`lang.md` 2.2): LUS6001,
    // with the parameter, its type and why that type has a size. It is then
    // read as if it produced no code, so it is not erased.
    assert!(!run.erased(take));
    let error = only(&answer, take);
    assert_eq!(error.code, CheckCode::HandlesAValueWithASize);
    assert!(error.origin.is_checker());
    assert_eq!(keys(error), ["parameter", "type", "reason"]);
    assert!(matches!(error.data.first(), Some((_, Datum::Name(_)))));
    assert!(matches!(
        error.data.get(2),
        Some((_, Datum::Size(reason))) if **reason == SizeReason::Unknown
    ));
    assert_eq!(error.related.len(), 1);
    assert_eq!(error.notes.len(), 1);
}

#[test]
fn where_an_address_is_a_value_a_zero_function_that_gives_one_is_erased() {
    let mut s = Setup::new();
    // `extern Ref: function (T: Type) -> * Type;`, which the checker knows
    // by name, and `extern at_cell: 0 function (x: u64) -> u64;`.
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let many = s.b.sort_of(SortClass::Many);
    let ref_ty = s.b.pi(&[t], many);
    let ref_type = s.b.declare("Ref", ref_ty);
    s.b.signature.builtins_mut().ref_type = Some(ref_type);
    let x = s.b.written(Written::None, "x", s.num);
    let ty = s.b.pi_of(&[x], s.num, PiClass::Zero);
    let at_cell = s.b.declare("at_cell", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[at_cell]);
    // It names an address in a type, and is mentioned in erased positions
    // only (`lang.md` 1.2 and 2.10): no error, and it is erased.
    assert!(errors_of(&answer, at_cell).is_empty());
    assert!(run.erased(at_cell));
}

#[test]
fn a_zero_function_written_to_run_whose_result_has_a_size_says_so() {
    let mut s = Setup::new();
    // `extern give: 0 function (h: 0 Heap) -> u64;`
    let h = s.b.written(Written::Ghost, "h", s.heap);
    let ty = s.b.pi_of(&[h], s.num, PiClass::Zero);
    let give = s.b.declare("give", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[give]);
    assert!(!run.erased(give));
    let error = only(&answer, give);
    assert_eq!(error.code, CheckCode::HandlesAValueWithASize);
    // The result has no name, so the error shows its type and why.
    assert_eq!(keys(error), ["type", "reason"]);
}

#[test]
fn a_caller_of_a_zero_function_that_fails_its_size_check_reports_nothing_of_it() {
    let mut s = Setup::new();
    // `extern give: 0 function (h: 0 Heap) -> u64;` and
    // `runner: function (h: 0 Heap) -> u64 = function (h) { give(h) };`
    let h = s.b.written(Written::Ghost, "h", s.heap);
    let ty = s.b.pi_of(&[h], s.num, PiClass::Zero);
    let give = s.b.declare("give", ty);
    let held = s.b.written(Written::Ghost, "h", s.heap);
    let ty = s.b.pi(&[held], s.num);
    let head = global_at(&mut s.b, give, 30);
    let h = var(&mut s.b, 0);
    let call = s.b.app(head, &[h]);
    let binder = s.b.written(Written::Ghost, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let runner = s.b.define("runner", ty, body);
    let mut run = Run::of(s);
    let answer = run.check(&[give]);
    assert_eq!(only(&answer, give).code, CheckCode::HandlesAValueWithASize);
    // The declaration keeps its declared type and is read as if it produced
    // no code (`lang.md` 2.2), so the call is checked against that type and
    // the caller owes nothing for it.
    let answer = run.check(&[runner]);
    assert!(!run.erased(runner));
    assert!(errors_of(&answer, runner).is_empty());
}

#[test]
fn a_zero_function_of_tokens_with_no_size_is_not_erased() {
    let mut s = Setup::new();
    // `extern split: 0 function (h: 0 Heap) -> Heap;`, which produces no code
    // and may be called at runtime.
    let h = s.b.written(Written::Ghost, "h", s.heap);
    let ty = s.b.pi_of(&[h], s.heap, PiClass::Zero);
    let split = s.b.declare("split", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[split]);
    assert!(!run.erased(split));
    assert!(errors_of(&answer, split).is_empty());
}

#[test]
fn a_parameter_written_zero_is_no_runtime_parameter() {
    let mut s = Setup::new();
    // `extern named: 0 function (x: 0 u64) -> Heap;`: nothing of `x` is
    // handed over, so the declaration still produces no code.
    let x = s.b.erased("x", s.num);
    let ty = s.b.pi_of(&[x], s.heap, PiClass::Zero);
    let named = s.b.declare("named", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[named]);
    assert!(!run.erased(named));
    assert!(errors_of(&answer, named).is_empty());
}

#[test]
fn a_parameter_of_class_zero_is_no_runtime_parameter() {
    let mut s = Setup::new();
    // `extern given: 0 function (f: Fact) -> Heap;`: a `Fact` is of class
    // `0`, so nothing of it is there at runtime, whatever the size judgment
    // would say of it.
    let f = s.b.written(Written::None, "f", s.fact_ty);
    let ty = s.b.pi_of(&[f], s.heap, PiClass::Zero);
    let given = s.b.declare("given", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[given]);
    assert!(!run.erased(given));
    assert!(errors_of(&answer, given).is_empty());
}

#[test]
fn a_zero_function_whose_result_is_of_class_zero_is_erased_by_a_parameter_with_a_size() {
    let s = Setup::new();
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact]);
    // `function (x: u64) -> Fact` is a `0 function` by its result, and `x`
    // has a size: a specification function, erased positions only
    // (`lang.md` 2.2). Its result does not say it was written to run, so
    // that is no error.
    assert!(run.erased(fact));
    assert!(errors_of(&answer, fact).is_empty());
}

#[test]
fn a_declared_function_that_runs_is_never_erased() {
    let mut s = Setup::new();
    // `extern take: function (x: u64) -> Heap;`, a symbol or an instruction.
    let x = s.b.written(Written::None, "x", s.num);
    let ty = s.b.pi(&[x], s.heap);
    let take = s.b.declare("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert!(errors_of(&answer, take).is_empty());
}

#[test]
fn a_declared_value_of_class_many_is_a_symbol_and_never_erased() {
    let mut s = Setup::new();
    // A declared value of a type in the program is a symbol: it has a
    // size, as `extern port: Ref(u64);` has (`lang.md` 2.2).
    let limit = s.b.declare("limit", s.num);
    let mut run = Run::of(s);
    let answer = run.check(&[limit]);
    assert!(!run.erased(limit));
    assert!(errors_of(&answer, limit).is_empty());
}

#[test]
fn a_declared_value_of_class_zero_is_a_ghost_constant_and_erased() {
    let mut s = Setup::new();
    // `extern known: Fact;` is a ghost constant: it has no bits, so a
    // runtime mention of it is the second of the three kinds, and the chain
    // says why (`lang.md` 1.2 and 2.2).
    let fact_at = global_at(&mut s.b, s.fact_id, 24);
    let known = s.b.declare("known", fact_at);
    let mention = global_at(&mut s.b, known, 25);
    let runner = s.runner(mention);
    let mut run = Run::of(s);
    let answer = run.check(&[known, runner]);
    assert!(run.erased(known));
    assert!(errors_of(&answer, known).is_empty());
    let error = only(&answer, runner);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(25));
    assert_eq!(error.related, vec![(Origin(24), "a ghost constant")]);
}

#[test]
fn a_declared_type_is_no_ghost_constant() {
    let s = Setup::new();
    let heap = s.heap_id;
    let mut run = Run::of(s);
    run.check(&[heap]);
    assert!(!run.erased(heap));
}

// ---- a definition, by the class of its result --------------------------------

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
    let t = s.b.erased("T", sort);
    let ty = s.b.pi(&[t], sort);
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let body = s.b.lam(&[t], s.two_ty);
    let holder = s.b.define("Holder", ty, body);
    let mut run = Run::of(s);
    run.check(&[holder]);
    assert!(run.erased(holder));
}

#[test]
fn a_definition_whose_result_is_of_class_zero_is_erased_with_no_count() {
    let mut s = Setup::new();
    // `proof: function (n: u64) -> Fact = function (n) { held: u64 = n;
    // fact }`. Counted, `fact` would be a mention of an erased declaration
    // at runtime; erased, nothing is counted (`lang.md` 1.2).
    let n = s.b.written(Written::None, "n", s.num);
    let ty = s.b.pi(&[n], s.fact_ty);
    let mention = global_at(&mut s.b, s.fact, 30);
    let value = var(&mut s.b, 0);
    let body = let_in(&mut s.b, "held", s.num, value, mention);
    let binder = s.b.written(Written::None, "n", s.num);
    let body = s.b.lam(&[binder], body);
    let proof = s.b.define("proof", ty, body);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, proof]);
    assert!(run.erased(proof));
    assert!(errors_of(&answer, proof).is_empty());
    assert!(run.info.let_marks.is_empty());
}

#[test]
fn a_zero_function_is_erased_whatever_its_result_and_says_so_to_a_caller() {
    let mut s = Setup::new();
    // `pick: 0 function (n: u64) -> u64 = function (n) { n };`, and a runner
    // that calls it where the program runs.
    let n = s.b.written(Written::None, "n", s.num);
    let ty = pi_of_at(&mut s.b, 20, &[n], s.num, PiClass::Zero);
    let n = s.b.written(Written::None, "n", s.num);
    let used = var(&mut s.b, 0);
    let body = s.b.lam(&[n], used);
    let pick = s.b.define("pick", ty, body);
    let head = global_at(&mut s.b, pick, 21);
    let zero = s.b.u64_lit(0);
    let call = s.b.app(head, &[zero]);
    let runner = s.runner(call);
    let mut run = Run::of(s);
    let answer = run.check(&[pick, runner]);
    assert!(run.erased(pick));
    assert!(errors_of(&answer, pick).is_empty());
    let error = only(&answer, runner);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(21));
    assert_eq!(error.related, vec![(Origin(20), "a `0 function`")]);
}

#[test]
fn a_caller_of_a_definition_whose_result_is_of_class_zero_is_told_why() {
    let mut s = Setup::new();
    // `proof: function (n: u64) -> Fact`, whose result stands at origin 22.
    let n = s.b.written(Written::None, "n", s.num);
    let result = global_at(&mut s.b, s.fact_id, 22);
    let ty = s.b.pi(&[n], result);
    let n = s.b.written(Written::None, "n", s.num);
    let body = s.b.lam(&[n], s.fact_ty);
    let proof = s.b.define("proof", ty, body);
    let mention = global_at(&mut s.b, proof, 23);
    let runner = s.runner(mention);
    let mut run = Run::of(s);
    let answer = run.check(&[proof, runner]);
    assert!(run.erased(proof));
    let error = only(&answer, runner);
    assert_eq!(error.origin, Origin(23));
    assert_eq!(error.related, vec![(Origin(22), "a result of class `0`")]);
}

#[test]
fn a_result_of_class_many_runs_and_reports_a_mention() {
    let mut s = Setup::new();
    // `lemma: u64 = fact;`. A `u64` is of class `*`, so the definition runs
    // and the mention is an error where it stands (`lang.md` 1.2).
    let body = global_at(&mut s.b, s.fact, 30);
    let lemma = s.b.define("lemma", s.num, body);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, lemma]);
    assert!(!run.erased(lemma));
    let error = only(&answer, lemma);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(30));
    assert_eq!(error.data, vec![("definition", Datum::Global(fact))]);
    assert_eq!(
        error.related,
        vec![(Origin(10), "the parameter that has a size")]
    );
}

#[test]
fn a_result_of_class_one_runs_and_reports_a_mention() {
    let mut s = Setup::new();
    // `runner: function (h: Heap) -> Heap = function (h) { hold(fact, h) };`
    let mention = global_at(&mut s.b, s.fact, 30);
    let runner = s.runner(mention);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, runner]);
    assert!(!run.erased(runner));
    let error = only(&answer, runner);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(30));
}

#[test]
fn a_function_type_with_a_mut_parameter_runs_whatever_its_result() {
    let mut s = Setup::new();
    // `fill: function (h: mut Heap) -> Fact`, written with a `mut`, so its
    // class is `Runs`: it writes, so it runs (`lang.md` 2.5).
    let h = s.b.written(Written::None, "h", s.heap);
    let ty = s.b.pi_of(&[h], s.fact_ty, PiClass::Runs);
    let mention = global_at(&mut s.b, s.fact, 30);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.written(Written::None, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let fill = s.b.define("fill", ty, body);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, fill]);
    assert!(!run.erased(fill));
    assert_eq!(only(&answer, fill).origin, Origin(30));
}

#[test]
fn the_result_of_a_curried_type_decides() {
    let mut s = Setup::new();
    // `runner: function (T: Type) -> function (h: Heap) -> Heap`, which
    // mentions an erased declaration.
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let inner = s.takes_a_heap(s.heap);
    let ty = s.b.pi(&[t], inner);

    let mention = global_at(&mut s.b, s.fact, 30);
    let h = var(&mut s.b, 0);
    let head = s.b.global(s.hold);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.written(Written::None, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let body = s.b.lam(&[t], body);
    let runner = s.b.define("runner", ty, body);

    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, runner]);
    // The last result is a `Heap`, of class `1`: it runs.
    assert!(!run.erased(runner));
    assert_eq!(only(&answer, runner).origin, Origin(30));
}

#[test]
fn a_curried_type_whose_last_result_is_of_class_zero_is_erased() {
    let mut s = Setup::new();
    // `later: function (T: Type) -> function (n: u64) -> Fact`.
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let n = s.b.written(Written::None, "n", s.num);
    let inner = s.b.pi(&[n], s.fact_ty);
    let ty = s.b.pi(&[t], inner);
    let binder = s.b.written(Written::None, "n", s.num);
    let body = s.b.lam(&[binder], s.fact_ty);
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let body = s.b.lam(&[t], body);
    let later = s.b.define("later", ty, body);
    let mut run = Run::of(s);
    run.check(&[later]);
    assert!(run.erased(later));
}

#[test]
fn a_zero_function_inside_a_curried_type_is_erased() {
    let mut s = Setup::new();
    // `later: function (T: Type) -> 0 function (n: u64) -> u64`.
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let n = s.b.written(Written::None, "n", s.num);
    let inner = s.b.pi_of(&[n], s.num, PiClass::Zero);
    let ty = s.b.pi(&[t], inner);
    let n = s.b.written(Written::None, "n", s.num);
    let used = var(&mut s.b, 0);
    let body = s.b.lam(&[n], used);
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let body = s.b.lam(&[t], body);
    let later = s.b.define("later", ty, body);
    let mut run = Run::of(s);
    run.check(&[later]);
    assert!(run.erased(later));
}

// ---- a result whose class is not known ---------------------------------------

#[test]
fn a_definition_of_unknown_result_that_mentions_an_erased_declaration_is_erased() {
    let mut s = Setup::new();
    // `lemma: function (T: Type, t: T) -> T = function (T, t) {
    // hold_any(T, fact, t) }`.
    let mention = global_at(&mut s.b, s.fact, 30);
    let lemma = s.tried("lemma", mention);
    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, lemma]);
    assert!(run.erased(lemma));
    assert!(errors_of(&answer, lemma).is_empty());
}

#[test]
fn a_definition_of_unknown_result_that_uses_nothing_erased_runs() {
    let mut s = Setup::new();
    let zero = s.b.u64_lit(0);
    let plain = s.tried("plain", zero);
    let mut run = Run::of(s);
    let answer = run.check(&[plain]);
    assert!(!run.erased(plain));
    assert!(errors_of(&answer, plain).is_empty());
}

#[test]
fn a_definition_of_unknown_result_that_matches_on_an_erased_value_is_erased() {
    let mut s = Setup::new();
    // `peek: function (T: Type, t: T, d: 0 Two) -> T = function (T, t, d) {
    // match d { one => t, two(n) => t } }`.
    let sort = s.b.sort();
    let big = s.b.erased("T", sort);
    let carrier = s.b.var(0);
    let small = s.b.written(Written::None, "t", carrier);
    let d = s.b.erased("d", s.two_ty);
    let result = s.b.var(2);
    let ty = s.b.pi(&[big, small, d], result);
    let left = var(&mut s.b, 1);
    // The branch of `two` binds its field, so `t` stands one binder further.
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
    let num = s.num;
    let body = match_on(&mut s.b, scrutinee, two, num, &cases);
    let sort = s.b.sort();
    let big = s.b.erased("T", sort);
    let carrier = s.b.var(0);
    let small = s.b.written(Written::None, "t", carrier);
    let d = s.b.erased("d", s.two_ty);
    let body = s.b.lam(&[big, small, d], body);
    let peek = s.b.define("peek", ty, body);
    let mut run = Run::of(s);
    let answer = run.check(&[peek]);
    assert!(run.erased(peek));
    assert!(errors_of(&answer, peek).is_empty());
}

#[test]
fn a_definition_that_runs_keeps_the_error_of_a_match_on_an_erased_value() {
    let mut s = Setup::new();
    // `peek: function (d: 0 Two) -> u64 = function (d) { match d { one => 0,
    // two(n) => n } }`: a `u64` runs, so the `match` is reported.
    let d = s.b.erased("d", s.two_ty);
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
    let d = s.b.erased("d", s.two_ty);
    let body = s.b.lam(&[d], body);
    let peek = s.b.define("peek", ty, body);
    let mut run = Run::of(s);
    let answer = run.check(&[peek]);
    assert!(!run.erased(peek));
    let codes: Vec<CheckCode> = errors_of(&answer, peek)
        .iter()
        .map(|error| error.code)
        .collect();
    assert!(codes.contains(&CheckCode::RuntimeMatchOnErased));
}

// ---- the chain of an erased definition ---------------------------------------

/// `lemma`, tried and erased because it mentions `fact` at origin 30, and a
/// runner that mentions the lemma at runtime at origin 40.
fn chain(s: &mut Setup) -> (GlobalId, GlobalId) {
    let mention = global_at(&mut s.b, s.fact, 30);
    let lemma = s.tried("lemma", mention);
    let mention = global_at(&mut s.b, lemma, 40);
    let runner = s.runner(mention);
    (lemma, runner)
}

/// What the chain of a mention of `lemma` at runtime has to say: where the
/// lemma mentions the declaration, and where the declaration takes a value
/// with a size.
fn chain_related() -> Vec<(Origin, &'static str)> {
    vec![
        (Origin(30), "what makes it erased"),
        (Origin(10), "the parameter that has a size"),
    ]
}

#[test]
fn a_mention_of_a_lemma_names_why_the_lemma_is_erased() {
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
    let mention = global_at(&mut s.b, lemma, 50);
    let also = s.tried("also", mention);
    let fact = s.fact;
    let mut run = Run::of(s);
    run.check(&[fact]);
    run.check(&[lemma]);
    let answer = run.check(&[also]);
    assert!(run.erased(also));
    assert!(errors_of(&answer, also).is_empty());
}

#[test]
fn a_chain_of_three_links_ends_at_the_declaration() {
    let mut s = Setup::new();
    // `deep` mentions `fact`, `near` mentions `deep`, and a runner mentions
    // `near` where the program runs.
    let mention = global_at(&mut s.b, s.fact, 30);
    let deep = s.tried("deep", mention);
    let mention = global_at(&mut s.b, deep, 31);
    let near = s.tried("near", mention);
    let mention = global_at(&mut s.b, near, 32);
    let runner = s.runner(mention);

    let fact = s.fact;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, deep, near, runner]);
    assert_eq!(
        only(&answer, runner).related,
        vec![
            (Origin(31), "what makes it erased"),
            (Origin(30), "what makes it erased"),
            (Origin(10), "the parameter that has a size"),
        ]
    );
}

#[test]
fn a_chain_over_a_cycle_names_each_definition_once() {
    let mut s = Setup::new();
    // `ping` mentions `pong`, and `pong` mentions `ping` and `fact`: a cycle
    // of forward declarations. A runner mentions `ping` where the program
    // runs.
    let ping = s.tried_forward("ping");
    let pong = s.tried_forward("pong");
    let mention = global_at(&mut s.b, pong, 60);
    s.set_tried(ping, mention);
    let head = s.b.global(s.both);
    let mention = global_at(&mut s.b, ping, 61);
    let fact_at = global_at(&mut s.b, s.fact, 62);
    let value = s.b.app(head, &[mention, fact_at]);
    s.set_tried(pong, value);
    let mention = global_at(&mut s.b, ping, 63);
    let runner = s.runner(mention);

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
    // `mix = function (T, t) { x = other; hold_any(T, both(x, fact), t) }`.
    // The body of a binding is counted before its value, so the walk meets
    // the mention of `fact` first and the source has the mention of `other`
    // first.
    let value = global_at(&mut s.b, s.other, 80);
    let x = var(&mut s.b, 0);
    let mention = global_at(&mut s.b, s.fact, 81);
    let head = s.b.global(s.both);
    let sum = s.b.app(head, &[x, mention]);
    let inner = s.hold_any_under(1, sum);
    let body = let_at(&mut s.b, 82, "x", s.num, value, inner);
    let body = s.tried_lam(body);
    let ty = s.tried_type();
    let mix = s.b.define("mix", ty, body);
    let mention = global_at(&mut s.b, mix, 83);
    let runner = s.runner(mention);

    let fact = s.fact;
    let other = s.other;
    let mut run = Run::of(s);
    let answer = run.check(&[fact, other, mix, runner]);
    assert!(run.erased(mix));
    assert_eq!(
        only(&answer, runner).related,
        vec![
            (Origin(80), "what makes it erased"),
            (Origin(11), "the parameter that has a size"),
        ]
    );
}

#[test]
fn a_chain_that_ends_at_a_definition_of_a_type_counts_nothing_in_it() {
    let mut s = Setup::new();
    // `Holder: function (T: Type) -> Type = function (T) { held = Two; Two };`
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let sort = s.b.sort();
    let ty = pi_at(&mut s.b, 90, &[t], sort);
    let sort = s.b.sort();
    let body = let_in(&mut s.b, "held", sort, s.two_ty, s.two_ty);
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let body = s.b.lam(&[t], body);
    let holder = s.b.define("Holder", ty, body);

    // `lemma` mentions `Holder` where the program runs.
    let mention = global_at(&mut s.b, holder, 91);
    let lemma = s.tried("lemma", mention);
    let mention = global_at(&mut s.b, lemma, 92);
    let runner = s.runner(mention);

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
    // `lemma: Fact = fact;` would be erased by its result.
    let body = global_at(&mut s.b, s.fact, 30);
    let lemma = s.b.define("lemma", s.fact_ty, body);
    let fact = s.fact;
    let mut run = Run::of(s);
    run.check(&[fact]);
    // `lang.md` 2.8: what may not end is never erased, so it runs and the
    // mention is reported instead.
    run.may_not_end(lemma);
    let answer = run.check(&[lemma]);
    assert!(!run.erased(lemma));
    let error = only(&answer, lemma);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(30));
}

#[test]
fn a_zero_function_that_may_not_end_is_never_erased() {
    let mut s = Setup::new();
    let n = s.b.written(Written::None, "n", s.num);
    let ty = s.b.pi_of(&[n], s.num, PiClass::Zero);
    let n = s.b.written(Written::None, "n", s.num);
    let used = var(&mut s.b, 0);
    let body = s.b.lam(&[n], used);
    let pick = s.b.define("pick", ty, body);
    let mut run = Run::of(s);
    run.may_not_end(pick);
    run.check(&[pick]);
    assert!(!run.erased(pick));
}

// ---- a cycle -----------------------------------------------------------------

#[test]
fn a_cycle_is_counted_again_when_one_member_turns_erased() {
    let mut s = Setup::new();
    // `ping` mentions `pong`, and `pong` mentions `ping` and `fact`. `pong`
    // turns erased first, and `ping` is counted again and follows.
    let ping = s.tried_forward("ping");
    let pong = s.tried_forward("pong");
    let mention = global_at(&mut s.b, pong, 60);
    s.set_tried(ping, mention);
    let head = s.b.global(s.both);
    let mention = global_at(&mut s.b, ping, 63);
    let fact_at = global_at(&mut s.b, s.fact, 64);
    let value = s.b.app(head, &[fact_at, mention]);
    s.set_tried(pong, value);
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
fn a_member_of_a_cycle_that_runs_keeps_its_errors() {
    let mut s = Setup::new();
    // `runner: function (h: Heap) -> u64 = function (h) { hold_num(ghost, h) };`
    // `ghost = function (T, t) { hold_any(T, both(runner, fact), t) };`
    let ty = s.takes_a_heap(s.num);
    let runner =
        s.b.declare_global("runner", ty, None, Unfold::Transparent, GlobalKind::Def);
    let ghost = s.tried_forward("ghost");

    let head = s.b.global(s.hold_num);
    let mention = global_at(&mut s.b, ghost, 70);
    let h = var(&mut s.b, 0);
    let call = s.b.app(head, &[mention, h]);
    let binder = s.b.written(Written::None, "h", s.heap);
    let body = s.b.lam(&[binder], call);
    ok(s.b.signature.set_global_body(runner, body));

    let head = s.b.global(s.both);
    let mention = global_at(&mut s.b, runner, 71);
    let fact_at = global_at(&mut s.b, s.fact, 72);
    let value = s.b.app(head, &[mention, fact_at]);
    s.set_tried(ghost, value);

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
            (Origin(10), "the parameter that has a size"),
        ]
    );
}

// ---- a name that stands for another ------------------------------------------

#[test]
fn an_alias_that_one_branch_does_not_use_is_not_blamed_on_a_branch() {
    let mut s = Setup::new();
    // `picky: function (h: Heap, d: Two) -> Heap`, whose body is
    // `held = h; match d { one => hold(0, held), two(n) => fresh(n) }`.
    let h = s.b.written(Written::None, "h", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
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
    let h = s.b.written(Written::None, "h", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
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
    // `twice: function (h: Heap) -> Heap = function (h) { a = h; b = a;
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
    let binder = s.b.written(Written::None, "h", s.heap);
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
    // `Token: Type = Heap;` and `extern pass: 0 function (t: Token) ->
    // Heap;`. `Token` is `Heap`, of class `1`, so the binder owes its `0`
    // (`lang.md` 1.2).
    let mut s = Setup::new();
    let sort = s.b.sort();
    let token = s.b.define("Token", sort, s.heap);
    let named = s.b.global(token);
    let t = s.b.written(Written::None, "t", named);
    let ty = s.b.pi_of(&[t], s.heap, PiClass::Zero);
    let pass = s.b.declare("pass", ty);
    let mut run = Run::of(s);
    run.check(&[token]);
    let answer = run.check(&[pass]);
    assert!(!run.erased(pass));
    assert_eq!(only(&answer, pass).code, CheckCode::MarkMissing);

    // `Count: Type = u64;` and `extern take: 0 function (n: Count) -> Heap;`.
    // `Count` is `u64`, which has a size.
    let mut s = Setup::new();
    let sort = s.b.sort();
    let count = s.b.define("Count", sort, s.num);
    let named = s.b.global(count);
    let n = s.b.written(Written::None, "n", named);
    let ty = s.b.pi_of(&[n], s.heap, PiClass::Zero);
    let take = s.b.declare("take", ty);
    let mut run = Run::of(s);
    run.check(&[count]);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert_eq!(only(&answer, take).code, CheckCode::HandlesAValueWithASize);
}

// ---- errors that are no reason to erase --------------------------------------

#[test]
fn an_erased_kind_beside_a_usage_error_is_reported() {
    let mut s = Setup::new();
    let spin = spinner(&mut s);
    // `mixed = function (T, t) { x: Heap = spin(); hold_any(T, fact, t) }`.
    // The binding is owned (`lang.md` 1.2) and nothing uses it.
    let value = global_at(&mut s.b, spin, 95);
    let mention = global_at(&mut s.b, s.fact, 96);
    let inner = s.hold_any_under(1, mention);
    let body = let_at(&mut s.b, 97, "x", s.heap, value, inner);
    let body = s.tried_lam(body);
    let ty = s.tried_type();
    let mixed = s.b.define("mixed", ty, body);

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
    // `lemma = function (T, t) { hold_any(T, ghost(spin(), 0), t) }`, where
    // the first argument of `ghost` is an erased position (`lang.md` 2.8).
    let mention = global_at(&mut s.b, spin, 98);
    let zero = s.b.u64_lit(0);
    let head = s.b.global(s.ghost);
    let value = s.b.app(head, &[mention, zero]);
    let lemma = s.tried("lemma", value);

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
    // `clean: function (h: Heap) -> Heap = function (h) { hold(0, h) };`
    let zero = s.b.u64_lit(0);
    let clean = s.runner(zero);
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

// ---- the classes of a callee under binders -----------------------------------

#[test]
fn the_binders_of_a_callee_are_read_at_the_depth_it_was_found() {
    let mut s = Setup::new();
    let ty = s.takes_a_heap(s.num);
    let run = Run::of(s);
    let value = ok(eval_at(&run.cx, &Env::empty(), ty, 0));
    // `h: Heap` is `1` whatever the argument is.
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

/// `extern NoSize: function (T: Type) -> 0 Type;`, and the term that names
/// it. The signature has to know it, because the pass reads a binder of that
/// type as a hypothesis (`lang.md` 3.3, the last rule).
fn with_no_size(s: &mut Setup) -> TermId {
    let sort = s.b.sort();
    let t = s.b.erased("T", sort);
    let sort = s.b.sort_of(SortClass::Zero);
    let ty = s.b.pi(&[t], sort);
    let id = s.b.declare("NoSize", ty);
    s.b.signature.builtins_mut().no_size = Some(id);
    s.b.global(id)
}

#[test]
fn a_hypothesis_before_a_parameter_says_its_type_has_no_size() {
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    // `extern take: 0 function (flat: NoSize(u64), x: u64) -> Heap;`
    let said = s.b.app(head, &[s.num]);
    let flat = s.b.written(Written::None, "flat", said);
    let x = s.b.written(Written::None, "x", s.num);
    let ty = s.b.pi_of(&[flat, x], s.heap, PiClass::Zero);
    let take = s.b.declare("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert!(errors_of(&answer, take).is_empty());
}

#[test]
fn a_hypothesis_after_the_parameter_it_speaks_of_is_read() {
    // A call gives every argument of a list at once, so a hypothesis counts
    // for every binder of its list, whatever its place (`lang.md` 2.2).
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    let said = s.b.app(head, &[s.num]);
    let x = s.b.written(Written::None, "x", s.num);
    let flat = s.b.written(Written::None, "flat", said);
    let ty = s.b.pi_of(&[x, flat], s.heap, PiClass::Zero);
    let take = s.b.declare("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert!(errors_of(&answer, take).is_empty());
}

#[test]
fn a_hypothesis_in_an_earlier_list_is_read_in_a_later_one() {
    // `extern take: 0 function (flat: NoSize(u64)) -> function (x: u64) ->
    // Heap;`
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    let said = s.b.app(head, &[s.num]);
    let x = s.b.written(Written::None, "x", s.num);
    let inner = s.b.pi(&[x], s.heap);
    let flat = s.b.written(Written::None, "flat", said);
    let ty = s.b.pi_of(&[flat], inner, PiClass::Zero);
    let take = s.b.declare("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert!(errors_of(&answer, take).is_empty());
}

/// `extern take: 0 function (F: function (n: u64) -> Type, k: u64, x: F(k),
/// flat: function (n: u64) -> NoSize(S)) -> Heap;`, where `subject` writes
/// `S` under every binder before it and `n`.
fn family_declaration(s: &mut Setup, subject: impl Fn(&mut Builder) -> TermId) -> GlobalId {
    let head = with_no_size(s);
    let n = s.b.erased("n", s.num);
    let sort = s.b.sort_of(SortClass::One);
    let former = s.b.pi(&[n], sort);
    let f = s.b.erased("F", former);
    let k = s.b.erased("k", s.num);
    // Under `F` and `k`, `F(k)` is `#1(#0)`.
    let (f_here, k_here) = (s.b.var(1), s.b.var(0));
    let applied = s.b.app(f_here, &[k_here]);
    let x = s.b.written(Written::None, "x", applied);
    // The hypothesis stands under `F`, `k` and `x`, and its own `n`.
    let said_of = subject(&mut s.b);
    let said = s.b.app(head, &[said_of]);
    let n = s.b.erased("n", s.num);
    let family = s.b.pi(&[n], said);
    let flat = s.b.written(Written::None, "flat", family);
    let ty = s.b.pi_of(&[f, k, x, flat], s.heap, PiClass::Zero);
    s.b.declare("take", ty)
}

#[test]
fn a_hypothesis_about_a_family_covers_the_member_a_match_finds() {
    // `flat: function (n: u64) -> NoSize(F(n))` says it of every `F(n)`, and
    // matching `F(n)` against `F(k)` finds `n = k` (`lang.md` 3.3). It stands
    // after `x`, which it speaks of, and is read all the same.
    let mut s = Setup::new();
    let take = family_declaration(&mut s, |b| {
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
    // size, and the declaration is refused.
    let mut s = Setup::new();
    let take = family_declaration(&mut s, |b| {
        // Under `F`, `k`, `x` and `n`, `F(k)` is `#3(#2)`.
        let f = b.var(3);
        let k = b.var(2);
        b.app(f, &[k])
    });
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert!(!run.erased(take));
    assert_eq!(only(&answer, take).code, CheckCode::HandlesAValueWithASize);
}

#[test]
fn a_hypothesis_in_a_later_list_is_not_read_in_an_earlier_one() {
    // `extern take: 0 function (x: u64) -> function (flat: NoSize(u64)) ->
    // Heap;` A call of the first list gives `x` before any `flat` is given,
    // so the hypothesis says nothing of it (`lang.md` 2.2): `x` has a size.
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    let said = s.b.app(head, &[s.num]);
    let flat = s.b.written(Written::None, "flat", said);
    let inner = s.b.pi(&[flat], s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    let ty = s.b.pi_of(&[x], inner, PiClass::Zero);
    let take = s.b.declare("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    let error = only(&answer, take);
    assert_eq!(error.code, CheckCode::HandlesAValueWithASize);
    assert_eq!(keys(error), ["parameter", "type", "reason"]);
}

#[test]
fn a_hypothesis_before_the_result_says_the_result_has_no_size() {
    let mut s = Setup::new();
    let head = with_no_size(&mut s);
    let said = s.b.app(head, &[s.num]);
    let flat = s.b.written(Written::None, "flat", said);
    let ty = s.b.pi_of(&[flat], s.num, PiClass::Zero);
    let give = s.b.declare("give", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[give]);
    assert!(!run.erased(give));
    assert!(errors_of(&answer, give).is_empty());
}

#[test]
fn a_mark_that_is_no_prefix_of_a_parameter_is_read_from_its_type() {
    // `Mark` stands for what the builder writes on a binder, and the pass
    // reads the class of the type: a `1` on a `u64` still hands over eight
    // bytes (`lang.md` 1.2).
    let mut s = Setup::new();
    let x = s.b.binder(Mark::One, "x", s.num);
    let ty = s.b.pi_of(&[x], s.heap, PiClass::Zero);
    let take = s.b.declare("take", ty);
    let mut run = Run::of(s);
    let answer = run.check(&[take]);
    assert_eq!(only(&answer, take).code, CheckCode::HandlesAValueWithASize);
}

// ---- the three kinds ---------------------------------------------------------

/// What the pass answers for one group of the fixture of tokens, and the
/// tables it wrote. Nothing has a size there: the tests are about kinds.
fn kinds(t: &mut Tokens, group: &[GlobalId]) -> (Vec<(GlobalId, Vec<CheckError>)>, CheckInfo) {
    let mut levels = t.b.level_graph();
    let mut cx = t.b.take_cx();
    let mut info = CheckInfo::default();
    ok(fill_may_not_end(
        cx.store(),
        cx.signature(),
        group,
        &mut info,
    ));
    let no_size =
        |_: &mut Cx, _: &mut LevelGraph, _: Lvl, _: &Value, _: &[Value]| Ok(None::<SizeReason>);
    let answer = ok(check_group(
        &mut cx,
        &mut levels,
        &mut info,
        group,
        &no_size,
    ));
    (answer, info)
}

/// The kind the table has for a global.
fn kind_of(info: &CheckInfo, id: GlobalId) -> Kind {
    info.erased
        .get(id.index() as usize)
        .copied()
        .unwrap_or_default()
}

/// `extern freeze: tracked function (heap: Heap) -> Fact;`
fn freeze(t: &mut Tokens) -> GlobalId {
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let ty = t.b.tracked_pi(&[heap], t.fact_ty);
    t.b.declare("freeze", ty)
}

/// The three kinds of `lang.md` 1.2, one definition of each way to be of
/// each kind.
#[test]
fn a_definition_is_erased_tracked_or_runs_by_its_type() {
    let mut t = Tokens::new();
    let freeze = freeze(&mut t);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let prove_ty = t.b.pi(&[x], t.fact_ty);
    let prove = t.b.declare("prove", prove_ty);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let mint_ty = t.b.pi(&[x], t.heap_ty);
    let mint = t.b.declare("mint", mint_ty);
    let mut defined = Vec::new();

    // function (x: u64) -> Fact { prove(x) }: a fact for a result.
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[x], t.fact_ty);
    let arg = t.b.var(0);
    let body = t.call(prove, &[arg]);
    let body = t.b.lam(&[x], body);
    defined.push((t.b.define("lemma", ty, body), Kind::Erased));

    // 0 function (x: u64) -> u64 { x }: written so.
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi_of(&[x], t.u64_ty, PiClass::Zero);
    let body = t.b.var(0);
    let body = t.b.lam(&[x], body);
    defined.push((t.b.define("shadow", ty, body), Kind::Erased));

    // tracked function (heap: Heap, at: u64) -> Heap { renew(heap, at) }
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let at = t.b.written(Written::None, "at", t.u64_ty);
    let ty = t.b.tracked_pi(&[heap, at], t.heap_ty);
    let taken = t.b.var(1);
    let mentioned = t.b.var(0);
    let body = t.call(t.renew, &[taken, mentioned]);
    let body = t.b.lam(&[heap, at], body);
    defined.push((t.b.define("again", ty, body), Kind::Tracked));

    // function (a: u64) -> u64 { plus(a, a) }: bytes for a result.
    let a = t.b.written(Written::None, "a", t.u64_ty);
    let ty = t.b.pi(&[a], t.u64_ty);
    let left = t.b.var(0);
    let right = t.b.var(0);
    let body = t.call(t.plus, &[left, right]);
    let body = t.b.lam(&[a], body);
    defined.push((t.b.define("double", ty, body), Kind::Runs));

    // function (x: u64) -> Heap { mint(x) }: a token for a result.
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[x], t.heap_ty);
    let arg = t.b.var(0);
    let body = t.call(mint, &[arg]);
    let body = t.b.lam(&[x], body);
    defined.push((t.b.define("made", ty, body), Kind::Runs));

    // function (heap: Heap) -> Fact { freeze(heap) }: a fact for a result,
    // and a binder declared `tracked`, so it takes a token and runs.
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let ty = t.b.pi(&[heap], t.fact_ty);
    let taken = t.b.var(0);
    let body = t.call(freeze, &[taken]);
    let body = t.b.lam(&[heap], body);
    defined.push((t.b.define("pinned", ty, body), Kind::Runs));

    let group: Vec<GlobalId> = defined.iter().map(|(id, _)| *id).collect();
    let mut found = Vec::new();
    let mut levels = t.b.level_graph();
    let mut cx = t.b.take_cx();
    let mut info = CheckInfo::default();
    let no_size =
        |_: &mut Cx, _: &mut LevelGraph, _: Lvl, _: &Value, _: &[Value]| Ok(None::<SizeReason>);
    for id in &group {
        let answer = ok(check_group(
            &mut cx,
            &mut levels,
            &mut info,
            &[*id],
            &no_size,
        ));
        assert!(errors_of(&answer, *id).is_empty(), "{answer:#?}");
        found.push(kind_of(&info, *id));
    }
    let expected: Vec<Kind> = defined.iter().map(|(_, kind)| *kind).collect();
    assert_eq!(found, expected);
}

#[test]
fn a_declared_tracked_function_is_tracked() {
    let mut t = Tokens::new();
    let (renew, join) = (t.renew, t.join);
    let (answer, info) = kinds(&mut t, &[renew, join]);
    assert_eq!(kind_of(&info, renew), Kind::Tracked);
    assert_eq!(kind_of(&info, join), Kind::Tracked);
    assert!(errors_of(&answer, renew).is_empty());
}

/// A tracked function counts its tokens (`lang.md` 1.2): one it takes and
/// does not give back is the usage error.
#[test]
fn a_tracked_function_that_drops_a_token_is_refused() {
    // tracked function (heap: Heap, spare: Heap) -> Heap { heap }
    let mut t = Tokens::new();
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let spare_ty = {
        let Some(Term::Global(id)) = t.b.store.term(t.heap_ty) else {
            panic!("the fixture holds `Heap` as a global");
        };
        global_at(&mut t.b, id, 7)
    };
    let spare = t.b.written(Written::None, "spare", spare_ty);
    let ty = t.b.tracked_pi(&[heap, spare], t.heap_ty);
    let body = t.b.var(1);
    let body = t.b.lam(&[heap, spare], body);
    let keep = t.b.define("keep", ty, body);
    let (answer, info) = kinds(&mut t, &[keep]);
    assert_eq!(kind_of(&info, keep), Kind::Tracked);
    let error = only(&answer, keep);
    assert_eq!(error.code, CheckCode::Usage);
    assert_eq!(error.origin, Origin(7));
    assert!(error.data.contains(&("mark", Datum::Mark(Mark::Tracked))));
    assert!(error.data.contains(&("count", Datum::Text("0 times"))));
}

/// A binder declared `1` makes a function with a fact for a result run
/// (`lang.md` 1.2).
#[test]
fn a_resource_for_a_fact_runs() {
    // extern retire: function (thread: Thread) -> Fact;
    // function (thread: Thread) -> Fact { retire(thread) }
    let mut t = Tokens::new();
    let thread = t.b.written(Written::None, "thread", t.thread_ty);
    let retire_ty = t.b.pi(&[thread], t.fact_ty);
    let retire = t.b.declare("retire", retire_ty);
    let thread = t.b.written(Written::None, "thread", t.thread_ty);
    let ty = t.b.pi(&[thread], t.fact_ty);
    let taken = t.b.var(0);
    let body = t.call(retire, &[taken]);
    let body = t.b.lam(&[thread], body);
    let done = t.b.define("done", ty, body);
    let (answer, info) = kinds(&mut t, &[done]);
    assert_eq!(kind_of(&info, done), Kind::Runs);
    assert!(errors_of(&answer, done).is_empty());
}

/// A function whose result is a type is erased whatever its binders are: it
/// only mentions them (`lang.md` 1.2). Its binder declared `1` is held at
/// `0`, so a body that never uses it reports nothing.
#[test]
fn a_function_to_a_type_is_erased_whatever_it_takes() {
    // Read = function (thread: Thread) -> Type { u64 };
    let mut t = Tokens::new();
    let thread = t.b.written(Written::None, "thread", t.thread_ty);
    let sort = t.b.sort();
    let ty = t.b.pi(&[thread], sort);
    let body = t.b.lam(&[thread], t.u64_ty);
    let read = t.b.define("Read", ty, body);
    // Curried = function (thread: Thread) -> function (x: u64) -> Type: the
    // result is a function of class `0`, and a binder is used once, so it
    // runs.
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let sort = t.b.sort();
    let inner = t.b.pi(&[x], sort);
    let curried_ty = t.b.pi(&[thread], inner);
    let curried = t.b.declare("Curried", curried_ty);
    let (answer, info) = kinds(&mut t, &[read, curried]);
    assert_eq!(kind_of(&info, read), Kind::Erased);
    assert!(errors_of(&answer, read).is_empty());
    assert_eq!(kind_of(&info, curried), Kind::Runs);
}

/// `0 function (<binder>) -> u64 { size }`, with the type of the binder at
/// origin 7. Its result is of class `*`, so only the `0` erases it.
fn zero_function(t: &mut Tokens, written: Written, ty: TermId) -> GlobalId {
    let size = t.b.declare("size", t.u64_ty);
    let ty = match t.b.store.term(ty) {
        Some(Term::Global(id)) => global_at(&mut t.b, id, 7),
        _ => ty,
    };
    let binder = t.b.written(written, "held", ty);
    let ty = t.b.pi_of(&[binder], t.u64_ty, PiClass::Zero);
    let body = t.b.global(size);
    let body = t.b.lam(&[binder], body);
    t.b.define("shadow", ty, body)
}

/// A binder of a type of class `1` or `tracked` in a `0 function` writes its
/// `0` (`lang.md` 1.2).
#[test]
fn a_token_in_a_binder_of_a_zero_function_with_no_mark_is_refused() {
    for (class, mark) in [
        (SortClass::Tracked, Mark::Tracked),
        (SortClass::One, Mark::One),
    ] {
        let mut t = Tokens::new();
        let ty = match class {
            SortClass::Tracked => t.heap_ty,
            _ => t.thread_ty,
        };
        let shadow = zero_function(&mut t, Written::None, ty);
        let (answer, info) = kinds(&mut t, &[shadow]);
        assert_eq!(kind_of(&info, shadow), Kind::Erased);
        let error = only(&answer, shadow);
        assert_eq!(error.code, CheckCode::MarkMissing);
        assert_eq!(error.code.number(), 2018);
        assert_eq!(error.origin, Origin(7));
        assert_eq!(keys(error), ["binder", "class"]);
        assert!(error.data.contains(&("class", Datum::Mark(mark))));
        assert_eq!(error.notes.len(), 1);
    }
}

#[test]
fn a_token_in_a_binder_of_a_zero_function_written_zero_is_accepted() {
    let mut t = Tokens::new();
    let ty = t.heap_ty;
    let shadow = zero_function(&mut t, Written::Ghost, ty);
    let (answer, info) = kinds(&mut t, &[shadow]);
    assert_eq!(kind_of(&info, shadow), Kind::Erased);
    assert!(errors_of(&answer, shadow).is_empty());
}

/// A binder whose class is not known and one of class `*` or `0` are not
/// declared used once: nothing is owed for them.
#[test]
fn a_binder_of_a_zero_function_that_is_not_used_once_needs_no_mark() {
    for ty in [SortClass::Many, SortClass::Zero, SortClass::Any] {
        let mut t = Tokens::new();
        let binder_ty = match ty {
            SortClass::Many => t.u64_ty,
            SortClass::Zero => t.fact_ty,
            _ => {
                let sort = t.b.sort();
                let open = t.b.declare("Open", sort);
                t.b.global(open)
            }
        };
        let shadow = zero_function(&mut t, Written::None, binder_ty);
        let (answer, _) = kinds(&mut t, &[shadow]);
        assert!(errors_of(&answer, shadow).is_empty(), "{ty:?}");
    }
}

/// A tracked function ends (`lang.md` 2.8): an `unbounded` loop in it is
/// LUS5003, and it is tracked all the same.
#[test]
fn a_tracked_function_that_may_not_end_is_refused() {
    // tracked function (heap: Heap) -> Heap {
    //     never: u64 = loop () unbounded { self() };
    //     heap
    // }
    let mut t = Tokens::new();
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let ty = t.b.tracked_pi(&[heap], t.heap_ty);
    let itself = t.b.var(0);
    let name = t.b.name("spin");
    let telescope = t.b.telescope(&[]);
    let spin = t.b.store.add_fix(FixData {
        name,
        kind: FixKind::Loop,
        telescope,
        result: t.u64_ty,
        body: itself,
        unfold: Unfold::Opaque,
    });
    let spin = t.b.add_at(Term::Fix(spin), Origin(9));
    let rest = t.b.var(1);
    let num = t.u64_ty;
    let body = t.b.let_in("never", num, spin, rest);
    let body = t.b.lam(&[heap], body);
    let stuck = t.b.define("stuck", ty, body);
    let (answer, info) = kinds(&mut t, &[stuck]);
    assert_eq!(info.may_not_end.get(stuck.index() as usize), Some(&true));
    assert_eq!(kind_of(&info, stuck), Kind::Tracked);
    let error = only(&answer, stuck);
    assert_eq!(error.code, CheckCode::MayNotEndInErasedPosition);
    assert_eq!(error.origin, Origin(9));
}

/// An erased function is mentioned in erased positions only (`lang.md`
/// 1.2): a mention in a tracked position is LUS4002, as one where the
/// program runs is.
#[test]
fn an_erased_definition_mentioned_in_a_tracked_position_is_refused() {
    // mint: 0 function (x: u64) -> Heap = function (x) { make(x) };
    // tracked function (heap: Heap, at: u64) -> Heap { join(heap, mint(at)) }
    let mut t = Tokens::new();
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let make_ty = t.b.pi(&[x], t.heap_ty);
    let make = t.b.declare("make", make_ty);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let mint_ty = t.b.pi_of(&[x], t.heap_ty, PiClass::Zero);
    let arg = t.b.var(0);
    let body = t.call(make, &[arg]);
    let body = t.b.lam(&[x], body);
    let mint = t.b.define("mint", mint_ty, body);
    let heap = t.b.written(Written::None, "heap", t.heap_ty);
    let at = t.b.written(Written::None, "at", t.u64_ty);
    let ty = t.b.tracked_pi(&[heap, at], t.heap_ty);
    let taken = t.b.var(1);
    let head = global_at(&mut t.b, mint, 5);
    let arg = t.b.var(0);
    let minted = t.b.app(head, &[arg]);
    let body = t.call(t.join, &[taken, minted]);
    let body = t.b.lam(&[heap, at], body);
    let both = t.b.define("both", ty, body);
    let mut levels = t.b.level_graph();
    let mut cx = t.b.take_cx();
    let mut info = CheckInfo::default();
    let no_size =
        |_: &mut Cx, _: &mut LevelGraph, _: Lvl, _: &Value, _: &[Value]| Ok(None::<SizeReason>);
    let first = ok(check_group(
        &mut cx,
        &mut levels,
        &mut info,
        &[mint],
        &no_size,
    ));
    assert!(errors_of(&first, mint).is_empty());
    assert_eq!(kind_of(&info, mint), Kind::Erased);
    let answer = ok(check_group(
        &mut cx,
        &mut levels,
        &mut info,
        &[both],
        &no_size,
    ));
    assert_eq!(kind_of(&info, both), Kind::Tracked);
    let error = only(&answer, both);
    assert_eq!(error.code, CheckCode::ErasedDefinitionAtRuntime);
    assert_eq!(error.origin, Origin(5));
}

/// A lemma generic in `T` is erased (`lang.md` 1.2): a binder `a: T` is of
/// no class that is known, whatever the sort of `T`, so it does not make the
/// function run, and every binder of it is held at `0`.
#[test]
fn a_lemma_generic_in_its_type_is_erased() {
    for sort in [SortClass::Any, SortClass::One, SortClass::Tracked] {
        // extern given: Fact;
        // function (T: <sort>, a: T, b: T) -> Fact { given }
        let mut t = Tokens::new();
        let given = t.b.declare("given", t.fact_ty);
        let sort_ty = t.b.sort_of(sort);
        let param = t.b.erased("T", sort_ty);
        let t_var = t.b.var(0);
        let a = t.b.written(Written::None, "a", t_var);
        let t_var = t.b.var(1);
        let b = t.b.written(Written::None, "b", t_var);
        let ty = t.b.pi(&[param, a, b], t.fact_ty);
        let body = t.b.global(given);
        let body = t.b.lam(&[param, a, b], body);
        let lemma = t.b.define("lemma", ty, body);
        let (answer, info) = kinds(&mut t, &[lemma]);
        assert_eq!(kind_of(&info, lemma), Kind::Erased, "{sort:?}");
        assert!(errors_of(&answer, lemma).is_empty());
    }
}
