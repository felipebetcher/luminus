//! The usage pass (lang.md 1.1), on terms made by hand with
//! `lus_core::testing`.
//!
//! Each test builds the body of one definition as the elaborator would build
//! it, runs [`check_body`] and reads what came back: the errors, and the marks
//! the pass inferred for the bindings and for the state of the loops.
//!
//! Every term a test asserts on is given an origin of its own, so that an
//! error can be read as the line it would stand on.

use lus_core::check::CheckInfo;
use lus_core::check::usage::{ErasedKind, UsageError, check_body};
use lus_core::check::{CheckCode, Datum};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::Cx;
use lus_core::ids::{CtorId, FixId, GlobalId, Ix, Mark, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::term::{
    Binder, BranchData, FixData, FixKind, LetData, MatchData, Term, Unfold, Written,
};
use lus_core::testing::Builder;

// ---- making terms with origins ----------------------------------------------

fn var(b: &mut Builder, ix: u32, origin: u32) -> TermId {
    b.add_at(Term::Var(Ix(ix)), Origin(origin))
}

fn global_at(b: &mut Builder, id: GlobalId, origin: u32) -> TermId {
    b.add_at(Term::Global(id), Origin(origin))
}

fn app_at(b: &mut Builder, origin: u32, fun: TermId, args: &[TermId]) -> TermId {
    let range = b.store.add_terms(args);
    b.add_at(Term::App(fun, range), Origin(origin))
}

fn call(b: &mut Builder, id: GlobalId, args: &[TermId]) -> TermId {
    let head = b.global(id);
    b.app(head, args)
}

fn proj_at(b: &mut Builder, origin: u32, base: TermId, field: u32, name: &str) -> TermId {
    let name = b.name(name);
    b.add_at(Term::Proj(base, field, name), Origin(origin))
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

/// One branch a test writes: its constructor, the names of its fields and its
/// body.
struct Case<'a> {
    ctor: Option<CtorId>,
    names: &'a [&'a str],
    body: TermId,
}

fn match_at(
    b: &mut Builder,
    origin: u32,
    scrutinee: TermId,
    type_con: Option<TypeConId>,
    motive: TermId,
    cases: &[Case<'_>],
    default: Option<TermId>,
) -> TermId {
    let motive_name = b.name("it");
    let branches: Vec<BranchData> = cases
        .iter()
        .map(|case| {
            let names: Vec<Name> = case.names.iter().map(|text| b.name(text)).collect();
            let hypotheses = b.store.add_telescope(&[]);
            BranchData {
                ctor: case.ctor,
                names: b.store.add_names(&names),
                hypotheses,
                body: case.body,
            }
        })
        .collect();
    let range = b.store.add_branches(&branches);
    let id = b.store.add_match(MatchData {
        scrutinee,
        type_con,
        motive_name,
        motive,
        branches: range,
        default,
    });
    b.add_at(Term::Match(id), Origin(origin))
}

/// A local function or a loop, with where it stands. `how` says which
/// statement made it and whether it may be unfolded.
fn fix_at(
    b: &mut Builder,
    origin: u32,
    name: &str,
    how: (FixKind, Unfold),
    binders: &[Binder],
    result: TermId,
    body: TermId,
) -> TermId {
    let (kind, unfold) = how;
    let name = b.name(name);
    let telescope = b.telescope(binders);
    let id = b.store.add_fix(FixData {
        name,
        kind,
        telescope,
        result,
        body,
        unfold,
    });
    b.add_at(Term::Fix(id), Origin(origin))
}

// ---- the fixture -------------------------------------------------------------

/// The types and the functions every test is written against. They stand for
/// the parts of `memory.lus` and `effects.lus` the rules are about: a resource
/// with no size, records over it, and functions that take it at each mark.
struct Setup {
    b: Builder,
    /// The type `Heap`, an axiom.
    heap: TermId,
    /// The type `u64`, an extern.
    num: TermId,
    /// `Box = type { box(1 heap: Heap, * tag: u64); };`
    boxed: TypeConId,
    box_of: CtorId,
    box_ty: TermId,
    /// `Twin = type { twin(1 first: Heap, 1 spare: Heap); };`
    twin_ty: TermId,
    /// `Opt = type { none; some(1 value: Heap); };`
    opt: TypeConId,
    none: CtorId,
    some: CtorId,
    opt_ty: TermId,
    /// `Two = type { one; two(* n: u64); };`, which is no subsingleton.
    two: TypeConId,
    one_of: CtorId,
    two_of: CtorId,
    two_ty: TermId,
    /// `Unit = type { unit; };`, which is one.
    unit: TypeConId,
    unit_of: CtorId,
    unit_ty: TermId,
    /// `Empty = type { };`
    empty: TypeConId,
    empty_ty: TermId,
    /// `keep: function(1 h: Heap) -> Heap;`
    keep: GlobalId,
    /// `twice: function(* h: Heap) -> Heap;`
    twice: GlobalId,
    /// `box_up: function(1 h: Heap) -> Box;`
    box_up: GlobalId,
    /// `ignore: function(h: Heap, * x: u64) -> u64;`, the first erased.
    ignore: GlobalId,
    /// `ignore_num: function(n: u64, * x: u64) -> u64;`, the first erased.
    ignore_num: GlobalId,
    /// `join: function(1 a: Heap, 1 b: Heap) -> Heap;`
    join: GlobalId,
    /// `plus: function(* a: u64, * b: u64) -> u64;`
    plus: GlobalId,
    /// `run_many: function(* f: function (* y: u64) -> Heap, * x: u64) -> Heap;`
    run_many: GlobalId,
    /// The same with the lambda at `1`.
    run_one: GlobalId,
    /// `join_opt: function(1 a: Opt, 1 b: Opt) -> Opt;`
    join_opt: GlobalId,
    /// `lemma: function(* x: u64) -> u64;`, which a test marks erased.
    lemma: GlobalId,
    /// `axiom Wrap: function (n: u64) -> Type;`, to write a type that holds a
    /// term.
    wrap: GlobalId,
    /// `drain: function(1 a: Heap, 1 b: Heap, * n: u64) -> Empty;`
    drain: GlobalId,
    /// The same with one `Heap`.
    drain_one: GlobalId,
}

impl Setup {
    fn new() -> Setup {
        let mut b = Builder::new();
        let sort = b.sort();
        let heap_id = b.axiom("Heap", sort);
        let heap = b.global(heap_id);
        let sort = b.sort();
        let num_id = b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
        let num = b.global(num_id);
        b.signature.builtins_mut().u64_type = Some(num_id);

        let boxed = b.declare_type("Box", &[], &[]);
        let box_ty = b.type_con(boxed);
        let field = b.binder(Mark::One, "heap", heap);
        let tag = b.binder(Mark::Many, "tag", num);
        let box_of = b.declare_ctor(boxed, "box", &[field, tag], &[]);

        let twin = b.declare_type("Twin", &[], &[]);
        let twin_ty = b.type_con(twin);
        let first = b.binder(Mark::One, "first", heap);
        let spare = b.binder(Mark::One, "spare", heap);
        let _twin_of = b.declare_ctor(twin, "twin", &[first, spare], &[]);

        let opt = b.declare_type("Opt", &[], &[]);
        let opt_ty = b.type_con(opt);
        let none = b.declare_ctor(opt, "none", &[], &[]);
        let value = b.binder(Mark::One, "value", heap);
        let some = b.declare_ctor(opt, "some", &[value], &[]);

        let two = b.declare_type("Two", &[], &[]);
        let two_ty = b.type_con(two);
        let one_of = b.declare_ctor(two, "one", &[], &[]);
        let count = b.binder(Mark::Many, "n", num);
        let two_of = b.declare_ctor(two, "two", &[count], &[]);

        let unit = b.declare_type("Unit", &[], &[]);
        let unit_ty = b.type_con(unit);
        let unit_of = b.declare_ctor(unit, "unit", &[], &[]);

        let empty = b.declare_type("Empty", &[], &[]);
        let empty_ty = b.type_con(empty);

        let binder = b.binder(Mark::One, "h", heap);
        let ty = b.pi(&[binder], heap);
        let keep = b.declare_global("keep", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let binder = b.binder(Mark::Many, "h", heap);
        let ty = b.pi(&[binder], heap);
        let twice = b.declare_global("twice", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let binder = b.binder(Mark::One, "h", heap);
        let ty = b.pi(&[binder], box_ty);
        let box_up = b.declare_global("box_up", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let shadow = b.binder(Mark::Erased, "h", heap);
        let x = b.binder(Mark::Many, "x", num);
        let ty = b.pi(&[shadow, x], num);
        let ignore = b.declare_global("ignore", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let shadow = b.binder(Mark::Erased, "n", num);
        let x = b.binder(Mark::Many, "x", num);
        let ty = b.pi(&[shadow, x], num);
        let ignore_num = b.declare_global(
            "ignore_num",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        let left = b.binder(Mark::One, "a", heap);
        let right = b.binder(Mark::One, "b", heap);
        let ty = b.pi(&[left, right], heap);
        let join = b.declare_global("join", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let left = b.binder(Mark::Many, "a", num);
        let right = b.binder(Mark::Many, "b", num);
        let ty = b.pi(&[left, right], num);
        let plus = b.declare_global("plus", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let y = b.binder(Mark::Many, "y", num);
        let lambda_ty = b.pi(&[y], heap);
        let f = b.binder(Mark::Many, "f", lambda_ty);
        let x = b.binder(Mark::Many, "x", num);
        let ty = b.pi(&[f, x], heap);
        let run_many = b.declare_global(
            "run_many",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );
        let f = b.binder(Mark::One, "f", lambda_ty);
        let x = b.binder(Mark::Many, "x", num);
        let ty = b.pi(&[f, x], heap);
        let run_one =
            b.declare_global("run_one", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let left = b.binder(Mark::One, "a", opt_ty);
        let right = b.binder(Mark::One, "b", opt_ty);
        let ty = b.pi(&[left, right], opt_ty);
        let join_opt = b.declare_global(
            "join_opt",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        let x = b.binder(Mark::Many, "x", num);
        let ty = b.pi(&[x], num);
        let lemma = b.declare_global("lemma", ty, None, Unfold::Transparent, GlobalKind::Def);

        let n = b.binder(Mark::Erased, "n", num);
        let sort = b.sort();
        let ty = b.pi(&[n], sort);
        let wrap = b.axiom("Wrap", ty);

        let left = b.binder(Mark::One, "a", heap);
        let right = b.binder(Mark::One, "b", heap);
        let fuel = b.binder(Mark::Many, "n", num);
        let ty = b.pi(&[left, right, fuel], empty_ty);
        let drain = b.declare_global("drain", ty, None, Unfold::Transparent, GlobalKind::Extern);
        let left = b.binder(Mark::One, "a", heap);
        let fuel = b.binder(Mark::Many, "n", num);
        let ty = b.pi(&[left, fuel], empty_ty);
        let drain_one = b.declare_global(
            "drain_one",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        Setup {
            b,
            heap,
            num,
            boxed,
            box_of,
            box_ty,
            twin_ty,
            opt,
            none,
            some,
            opt_ty,
            two,
            one_of,
            two_of,
            two_ty,
            unit,
            unit_of,
            unit_ty,
            empty,
            empty_ty,
            keep,
            twice,
            box_up,
            ignore,
            ignore_num,
            join,
            plus,
            run_many,
            run_one,
            join_opt,
            lemma,
            wrap,
            drain,
            drain_one,
        }
    }

    /// The type `Heap` written at a place of its own, so that the binder it
    /// stands on can be pointed at.
    fn heap_at(&mut self, origin: u32) -> TermId {
        let id = match self.b.store.term(self.heap) {
            Some(Term::Global(id)) => id,
            _ => panic!("the fixture holds `Heap` as a global"),
        };
        global_at(&mut self.b, id, origin)
    }
}

/// The fixture moved into a context, with the tables the pass reads and
/// writes.
struct Run {
    s: Setup,
    cx: Cx,
    levels: LevelGraph,
    info: CheckInfo,
}

impl Run {
    fn of(mut s: Setup) -> Run {
        let levels = s.b.level_graph();
        let cx = s.b.take_cx();
        Run {
            s,
            cx,
            levels,
            info: CheckInfo::default(),
        }
    }

    /// What the pass refuses in one body, or a test that fails saying why.
    fn errors(&mut self, body: TermId) -> Vec<UsageError> {
        match check_body(&mut self.cx, &mut self.levels, &mut self.info, body) {
            Ok(errors) => errors,
            Err(error) => panic!("the core said: {error}"),
        }
    }

    /// The path an error is expected to show.
    fn path(&mut self, base: &str, fields: &[&str]) -> Datum {
        let base = self.s.b.name(base);
        let fields: Vec<Name> = fields.iter().map(|text| self.s.b.name(text)).collect();
        Datum::Path(base, fields)
    }

    /// The mark the pass inferred for the first `Let` of the body.
    fn let_mark(&self, at: u32) -> Option<Mark> {
        self.info.let_marks.get(at as usize).copied()
    }

    /// The marks the pass inferred for the state of one loop.
    fn loop_marks(&self, id: FixId) -> Vec<Mark> {
        self.info
            .loop_marks
            .get(id.index() as usize)
            .cloned()
            .unwrap_or_default()
    }
}

/// The one error a test expects, or a failure that shows what came instead.
fn only(errors: &[UsageError]) -> &UsageError {
    match errors {
        [one] => one,
        other => panic!("expected one error, got {}: {other:#?}", other.len()),
    }
}

/// Asserts the code, the place, the kind and the path of one error.
fn refused(error: &UsageError, code: CheckCode, origin: u32, kind: Option<ErasedKind>) {
    assert_eq!(error.error.code, code);
    assert_eq!(error.error.origin, Origin(origin));
    assert_eq!(error.kind, kind);
}

/// What an error shows under one key.
fn shows<'a>(error: &'a UsageError, key: &str) -> &'a Datum {
    match error.error.data.iter().find(|(found, _)| *found == key) {
        Some((_, datum)) => datum,
        None => panic!("the error shows no `{key}`: {:#?}", error.error.data),
    }
}

// ---- one name, counted -------------------------------------------------------

#[test]
fn an_owned_name_used_once_is_what_its_binder_asks_for() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let use_once = var(&mut s.b, 0, 2);
    let body = call(&mut s.b, s.keep, &[use_once]);
    let body = s.b.lam(&[h], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn an_owned_name_used_twice_is_refused_at_the_second_use() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let first = var(&mut s.b, 0, 2);
    let second = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.join, &[first, second]);
    let body = s.b.lam(&[h], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 3, None);
    let path = run.path("h", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(2), "first use")]);
}

/// The walk counts the body of a `Let` before its value, so the two uses are
/// told apart by their origins and not by the order they were counted in.
#[test]
fn a_use_in_the_value_of_a_binding_is_the_first_of_the_two() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    // y = keep(h); join(y, h)
    let taken = var(&mut s.b, 0, 60);
    let value = call(&mut s.b, s.keep, &[taken]);
    let bound = var(&mut s.b, 0, 3);
    let again = var(&mut s.b, 1, 61);
    let rest = call(&mut s.b, s.join, &[bound, again]);
    let ty = s.heap;
    let body = let_at(&mut s.b, 50, "y", ty, value, rest);
    let body = s.b.lam(&[h], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 61, None);
    let path = run.path("h", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(60), "first use")]);
}

#[test]
fn an_owned_name_that_nothing_uses_is_refused_at_its_binder() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let spare = s.b.binder(Mark::One, "spare", ty);
    let h = s.b.binder(Mark::One, "h", s.heap);
    let body = var(&mut s.b, 1, 2);
    let body = s.b.lam(&[h, spare], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 10, None);
    let path = run.path("spare", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

#[test]
fn an_owned_name_at_a_copyable_parameter_is_already_too_many() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let head = s.b.global(s.twice);
    let use_once = var(&mut s.b, 0, 2);
    let body = app_at(&mut s.b, 3, head, &[use_once]);
    let body = s.b.lam(&[h], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, None);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

#[test]
fn an_owned_name_at_an_erased_parameter_is_not_used_at_all() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let h = s.b.binder(Mark::One, "h", ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let shadow = var(&mut s.b, 1, 2);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.ignore, &[shadow, count]);
    let body = s.b.lam(&[h, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
}

// ---- paths -------------------------------------------------------------------

#[test]
fn a_copyable_field_that_no_path_reaches_is_no_error() {
    let mut s = Setup::new();
    let boxed = s.b.binder(Mark::One, "b", s.box_ty);
    let base = var(&mut s.b, 0, 2);
    let body = proj_at(&mut s.b, 2, base, 0, "heap");
    let body = s.b.lam(&[boxed], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn an_owned_field_that_no_path_reaches_is_refused_at_the_binder() {
    let mut s = Setup::new();
    let ty = s.twin_ty;
    let ty = {
        // The binder stands where its type is written.
        let id = match s.b.store.term(ty) {
            Some(Term::TypeCon(id)) => id,
            _ => panic!("the fixture holds `Twin` as a type former"),
        };
        s.b.add_at(Term::TypeCon(id), Origin(10))
    };
    let twin = s.b.binder(Mark::One, "t", ty);
    let base = var(&mut s.b, 0, 2);
    let body = proj_at(&mut s.b, 2, base, 0, "first");
    let body = s.b.lam(&[twin], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 10, None);
    let path = run.path("t", &["spare"]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

#[test]
fn a_field_moved_out_and_put_back_is_used_once() {
    let mut s = Setup::new();
    let boxed = s.b.binder(Mark::One, "b", s.box_ty);
    // p = b.heap; box(p, b.tag);
    let base = var(&mut s.b, 0, 2);
    let moved = proj_at(&mut s.b, 2, base, 0, "heap");
    let held = var(&mut s.b, 0, 3);
    let base = var(&mut s.b, 1, 4);
    let tag = proj_at(&mut s.b, 4, base, 1, "tag");
    let head = s.b.ctor(s.box_of);
    let rebuilt = s.b.app(head, &[held, tag]);
    let body = let_at(&mut s.b, 5, "p", s.heap, moved, rebuilt);
    let body = s.b.lam(&[boxed], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

#[test]
fn a_field_moved_out_and_then_the_whole_record_is_the_path_twice() {
    let mut s = Setup::new();
    let boxed = s.b.binder(Mark::One, "b", s.box_ty);
    let base = var(&mut s.b, 0, 2);
    let moved = proj_at(&mut s.b, 2, base, 0, "heap");
    let whole = var(&mut s.b, 0, 3);
    let head = s.b.global(s.join);
    // `join` takes two `Heap`s; the shape is what is counted here, and the
    // second argument is the record as a whole.
    let body = s.b.app(head, &[moved, whole]);
    let body = s.b.lam(&[boxed], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 3, None);
    let path = run.path("b", &["heap"]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(2), "first use")]);
}

// ---- bindings ----------------------------------------------------------------

#[test]
fn a_binding_that_nothing_uses_is_erased_and_counts_nothing_in_its_value() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let h = s.b.binder(Mark::One, "h", ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let taken = var(&mut s.b, 1, 2);
    let value = call(&mut s.b, s.keep, &[taken]);
    let rest = var(&mut s.b, 1, 3);
    let body = let_at(&mut s.b, 4, "unused", s.heap, value, rest);
    let body = s.b.lam(&[h, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
    assert_eq!(run.let_mark(0), Some(Mark::Erased));
}

#[test]
fn a_binding_used_once_is_owned_and_its_value_is_counted_once() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let taken = var(&mut s.b, 0, 2);
    let value = call(&mut s.b, s.keep, &[taken]);
    let rest = var(&mut s.b, 0, 3);
    let body = let_at(&mut s.b, 4, "held", s.heap, value, rest);
    let body = s.b.lam(&[h], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

#[test]
fn a_binding_used_twice_is_copyable_and_its_value_runs_many_times() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let value = var(&mut s.b, 0, 2);
    let first = var(&mut s.b, 0, 3);
    let second = var(&mut s.b, 0, 4);
    let rest = call(&mut s.b, s.join, &[first, second]);
    let body = let_at(&mut s.b, 5, "held", s.heap, value, rest);
    let body = s.b.lam(&[h], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    // The value of the binding is `h` itself, so `h` is read where `held` is
    // read: the error stands at the second use of the name, names the first,
    // and names the binding that asked for many uses.
    refused(error, CheckCode::Usage, 4, None);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(
        error.error.related,
        vec![(Origin(3), "first use"), (Origin(5), "the binding")]
    );
    assert_eq!(run.let_mark(0), Some(Mark::Many));
}

// ---- `match` -----------------------------------------------------------------

#[test]
fn branches_that_disagree_on_an_owned_name_are_refused_where_it_is_not_used() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let taken = var(&mut s.b, 1, 2);
    let head = s.b.ctor(s.some);
    let used = app_at(&mut s.b, 20, head, &[taken]);
    let dropped = s.b.add_at(Term::Ctor(s.none), Origin(21));
    let scrutinee = var(&mut s.b, 0, 3);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.opt_ty,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: used,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: dropped,
            },
        ],
        None,
    );
    let body = s.b.lam(&[h, d], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 21, None);
    let path = run.path("h", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
    assert_eq!(error.error.related, vec![(Origin(2), "used here")]);
}

#[test]
fn an_empty_match_agrees_with_any_usage() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let h = s.b.binder(Mark::One, "h", ty);
    let nothing = s.b.binder(Mark::Many, "e", s.empty_ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let body = match_at(&mut s.b, 30, scrutinee, Some(s.empty), s.heap, &[], None);
    let body = s.b.lam(&[h, nothing], body);
    let mut run = Run::of(s);
    // `h` is never used and nothing is refused: control never gets past the
    // `match`, so the binder owes nothing (`lang.md` 2.6).
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn an_underscore_catch_all_on_an_owned_scrutinee_never_uses_it() {
    let mut s = Setup::new();
    let ty = {
        let id = match s.b.store.term(s.opt_ty) {
            Some(Term::TypeCon(id)) => id,
            _ => panic!("the fixture holds `Opt` as a type former"),
        };
        s.b.add_at(Term::TypeCon(id), Origin(10))
    };
    let opt = s.b.binder(Mark::One, "o", ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let default = s.b.add_at(Term::Ctor(s.none), Origin(21));
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.opt),
        s.opt_ty,
        &[],
        Some(default),
    );
    let body = s.b.lam(&[opt], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
}

#[test]
fn an_underscore_catch_all_on_a_copyable_scrutinee_is_no_error() {
    let mut s = Setup::new();
    let opt = s.b.binder(Mark::Many, "o", s.opt_ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let default = s.b.add_at(Term::Ctor(s.none), Origin(21));
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.opt),
        s.opt_ty,
        &[],
        Some(default),
    );
    let body = s.b.lam(&[opt], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn a_catch_all_with_a_name_is_a_use_of_the_scrutinee() {
    let mut s = Setup::new();
    let opt = s.b.binder(Mark::One, "o", s.opt_ty);
    let scrutinee = var(&mut s.b, 0, 2);
    // The elaborator writes the name as a `Let` of the scrutinee.
    let value = var(&mut s.b, 0, 3);
    let named = var(&mut s.b, 0, 4);
    let used = call(&mut s.b, s.join_opt, &[named, named]);
    let default = let_at(&mut s.b, 21, "other", s.opt_ty, value, used);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.opt),
        s.opt_ty,
        &[],
        Some(default),
    );
    let body = s.b.lam(&[opt], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    // `other` is used twice, so its value, the scrutinee, is needed many
    // times, and the binding says so. The error stands at the use of `other`,
    // which is what the source has: the `Let` is what the elaborator wrote for
    // the catch-all (`lang.md` 2.6).
    refused(error, CheckCode::Usage, 4, None);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(21), "the binding")]);
}

#[test]
fn the_fields_of_a_branch_come_in_at_the_mark_of_the_scrutinee() {
    let mut s = Setup::new();
    // A copyable scrutinee gives copyable fields (`lang.md` 2.4), so the owned
    // field of `some` may be dropped here.
    let opt = s.b.binder(Mark::Many, "o", s.opt_ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let scrutinee = var(&mut s.b, 1, 2);
    let missing = var(&mut s.b, 0, 3);
    let dropped = var(&mut s.b, 1, 4);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.opt),
        s.num,
        &[
            Case {
                ctor: Some(s.none),
                names: &[],
                body: missing,
            },
            Case {
                ctor: Some(s.some),
                names: &["value"],
                body: dropped,
            },
        ],
        None,
    );
    let body = s.b.lam(&[opt, x], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn a_field_that_a_branch_binds_and_drops_is_refused_at_the_match() {
    let mut s = Setup::new();
    let opt = s.b.binder(Mark::One, "o", s.opt_ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let scrutinee = var(&mut s.b, 1, 2);
    let plain = var(&mut s.b, 0, 3);
    // The `some` branch stands under its field, so `x` is one further in.
    let under_field = var(&mut s.b, 1, 4);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.opt),
        s.num,
        &[
            Case {
                ctor: Some(s.none),
                names: &[],
                body: plain,
            },
            Case {
                ctor: Some(s.some),
                names: &["value"],
                body: under_field,
            },
        ],
        None,
    );
    let body = s.b.lam(&[opt, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    // The field `value` of the `some` branch is owned and nothing uses it, so
    // the error stands at the `match` that binds it.
    refused(error, CheckCode::Usage, 30, None);
    let path = run.path("value", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

#[test]
fn a_match_on_a_binding_takes_it_apart_at_the_scale_it_stands_at() {
    let mut s = Setup::new();
    // held = box_up(h); match held { box(f, t) => keep(f) };
    let h = s.b.binder(Mark::One, "h", s.heap);
    let taken = var(&mut s.b, 0, 2);
    let value = call(&mut s.b, s.box_up, &[taken]);
    let scrutinee = var(&mut s.b, 0, 3);
    let field = var(&mut s.b, 1, 4);
    let used = call(&mut s.b, s.keep, &[field]);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.boxed),
        s.heap,
        &[Case {
            ctor: Some(s.box_of),
            names: &["f", "t"],
            body: used,
        }],
        None,
    );
    let body = let_at(&mut s.b, 50, "held", s.box_ty, value, inner);
    let body = s.b.lam(&[h], body);
    let mut run = Run::of(s);
    // A binding has no mark of its own yet, so nothing here is a `match` on an
    // erased value. Its owned field is used once and its `*` field is not
    // used, so it is `1` and the owned field arrives owned (`lang.md` 2.6).
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

/// The owned field of a binding with no mark yet, read in a `*` position, is
/// a path of the binding read more than once: the binding is `*`, and the
/// owned `h` in its value is what fails. The error names the binding and the
/// use of the field that asked for `*` (`lang.md` 1.2 and 2.6).
#[test]
fn a_match_on_a_binding_whose_owned_field_is_read_many_times_makes_it_many() {
    let mut s = Setup::new();
    // held = box_up(h); match held { box(f, t) => twice(f) };
    let h = s.b.binder(Mark::One, "h", s.heap);
    let taken = var(&mut s.b, 0, 2);
    let value = call(&mut s.b, s.box_up, &[taken]);
    let scrutinee = var(&mut s.b, 0, 3);
    let field = var(&mut s.b, 1, 4);
    let used = call(&mut s.b, s.twice, &[field]);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.boxed),
        s.heap,
        &[Case {
            ctor: Some(s.box_of),
            names: &["f", "t"],
            body: used,
        }],
        None,
    );
    let body = let_at(&mut s.b, 50, "held", s.box_ty, value, inner);
    let body = s.b.lam(&[h], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, None);
    let path = run.path("h", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(
        error.error.related,
        vec![(Origin(50), "the binding"), (Origin(4), "the field")]
    );
    assert_eq!(run.let_mark(0), Some(Mark::Many));
}

/// `held` has no mark yet, so the fields its pattern binds are paths of it
/// (`lang.md` 2.6). The owned field `f` is left unused, which makes `held`
/// `*`, and its value is then needed many times: the owned `h` inside it is
/// what fails, and the error names the binding and the `match` that dropped
/// the field (`lang.md` 1.2).
#[test]
fn a_match_on_a_binding_that_drops_an_owned_field_needs_its_value_many_times() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let taken = var(&mut s.b, 1, 2);
    let value = call(&mut s.b, s.box_up, &[taken]);
    // The branch stands under the binding and its two fields, so `x` is
    // index 3 there.
    let dropped = var(&mut s.b, 3, 4);
    let inner = {
        let scrutinee = var(&mut s.b, 0, 3);
        match_at(
            &mut s.b,
            30,
            scrutinee,
            Some(s.boxed),
            s.num,
            &[Case {
                ctor: Some(s.box_of),
                names: &["f", "t"],
                body: dropped,
            }],
            None,
        )
    };
    let body = let_at(&mut s.b, 50, "held", s.box_ty, value, inner);
    let body = s.b.lam(&[h, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, None);
    let path = run.path("h", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(
        error.error.related,
        vec![(Origin(50), "the binding"), (Origin(30), "the field")]
    );
    assert_eq!(run.let_mark(0), Some(Mark::Many));
}

#[test]
fn a_tuple_taken_apart_brings_its_fields_in_at_their_marks() {
    let mut s = Setup::new();
    let a = s.b.binder(Mark::One, "a", s.heap);
    let b = s.b.binder(Mark::One, "b", s.heap);
    let held_ty = s.b.tuple_ty(&[a, b]);
    let held = s.b.binder(Mark::One, "held", held_ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let left = var(&mut s.b, 1, 3);
    let right = var(&mut s.b, 0, 4);
    let used = call(&mut s.b, s.join, &[left, right]);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        None,
        s.heap,
        &[Case {
            ctor: None,
            names: &["a", "b"],
            body: used,
        }],
        None,
    );
    let body = s.b.lam(&[held], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn a_tuple_field_that_a_pattern_binding_drops_is_refused_at_the_binding() {
    let mut s = Setup::new();
    let a = s.b.binder(Mark::One, "a", s.heap);
    let b = s.b.binder(Mark::One, "b", s.heap);
    let held_ty = s.b.tuple_ty(&[a, b]);
    let held = s.b.binder(Mark::One, "held", held_ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let left = var(&mut s.b, 1, 3);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        None,
        s.heap,
        &[Case {
            ctor: None,
            names: &["a", "b"],
            body: left,
        }],
        None,
    );
    let body = s.b.lam(&[held], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 30, None);
    let path = run.path("b", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

/// A branch that ends in a `match` with no branch, with the owned name used
/// `how_many` times before it. The binding is owned because its value holds an
/// `unbounded` loop (`lang.md` 2.8), so the value is really counted.
fn neutral_branch(s: &mut Setup, how_many: usize) -> TermId {
    let fuel = s.b.var(1);
    let spun = unbounded_loop(s, 41, fuel);
    let value = if how_many == 2 {
        let first = var(&mut s.b, 2, 60);
        let second = var(&mut s.b, 2, 61);
        let head = s.b.global(s.drain);
        s.b.app(head, &[first, second, spun])
    } else {
        let only_use = var(&mut s.b, 2, 60);
        let head = s.b.global(s.drain_one);
        s.b.app(head, &[only_use, spun])
    };
    let ty = s.empty_ty;
    neutral_block(s, "gone", ty, value, 0)
}

/// `name: ty = value; match <e> {}`: a block that control never gets past, with
/// `value` counted before it. `e` is a value of `Empty` at index `ix` from
/// inside the binding, which is the binding itself at index 0.
fn neutral_block(s: &mut Setup, name: &str, ty: TermId, value: TermId, ix: u32) -> TermId {
    let scrutinee = s.b.var(ix);
    let nothing = match_at(&mut s.b, 31, scrutinee, Some(s.empty), s.num, &[], None);
    let_at(&mut s.b, 62, name, ty, value, nothing)
}

#[test]
fn a_branch_control_never_gets_past_still_gives_up_a_double_use() {
    let mut s = Setup::new();
    let w = s.b.binder(Mark::One, "w", s.heap);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let lost = neutral_branch(&mut s, 2);
    // The `two(n)` branch stands under its field, so `w` is index 3 there.
    let kept = var(&mut s.b, 3, 20);
    let used = call(&mut s.b, s.keep, &[kept]);
    let scrutinee = var(&mut s.b, 0, 2);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.heap,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: lost,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: used,
            },
        ],
        None,
    );
    let body = s.b.lam(&[w, x, d], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 61, None);
    let path = run.path("w", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(60), "first use")]);
}

#[test]
fn a_branch_control_never_gets_past_owes_nothing_for_one_use() {
    let mut s = Setup::new();
    let w = s.b.binder(Mark::One, "w", s.heap);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let lost = neutral_branch(&mut s, 1);
    let kept = var(&mut s.b, 3, 20);
    let used = call(&mut s.b, s.keep, &[kept]);
    let scrutinee = var(&mut s.b, 0, 2);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.heap,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: lost,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: used,
            },
        ],
        None,
    );
    let body = s.b.lam(&[w, x, d], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

/// The two branches of the outer `match` every test of a neutral branch
/// writes: the first is the block that control never gets past, the second
/// runs.
fn two_branches(s: &mut Setup, d_ix: u32, lost: TermId, kept: TermId, motive: TermId) -> TermId {
    let scrutinee = var(&mut s.b, d_ix, 2);
    match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        motive,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: lost,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: kept,
            },
        ],
        None,
    )
}

/// A neutral branch reads an erased binder, and
/// that is the third erased kind: a branch control never gets past excuses a
/// value it did not use and nothing else. Its read is joined with the branch
/// that does not read the binder, as two branches of any `match` are, so the
/// count is the one of two branches that disagree.
#[test]
fn a_neutral_branch_that_reads_an_erased_binder_is_the_third_kind() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Erased, "x", s.heap);
    let i = s.b.binder(Mark::Many, "i", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    // one => { gone = drain_one(x, spin(i)); match gone {} }
    let lost = neutral_branch(&mut s, 1);
    // two(n) => i, one binder deeper.
    let kept = var(&mut s.b, 2, 20);
    let motive = s.num;
    let body = two_branches(&mut s, 0, lost, kept, motive);
    let body = s.b.lam(&[x, i, d], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 60, Some(ErasedKind::ErasedPath));
    let path = run.path("x", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Erased));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

#[test]
fn a_runtime_match_on_an_erased_value_in_a_neutral_branch_is_the_first_kind() {
    let mut s = Setup::new();
    let i = s.b.binder(Mark::Many, "i", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let z = s.b.binder(Mark::Many, "z", s.empty_ty);
    let e = s.b.binder(Mark::Erased, "e", s.two_ty);
    // one => { held = plus(spin(i), match e { one => i, two(n) => i });
    //          match z {} }
    let left = s.b.var(3);
    let right = s.b.var(4);
    let scrutinee = s.b.var(0);
    let pick = match_at(
        &mut s.b,
        35,
        scrutinee,
        Some(s.two),
        s.num,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: left,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: right,
            },
        ],
        None,
    );
    let fuel = s.b.var(3);
    let spun = unbounded_loop(&mut s, 41, fuel);
    let value = call(&mut s.b, s.plus, &[spun, pick]);
    let ty = s.num;
    let lost = neutral_block(&mut s, "held", ty, value, 2);
    let kept = s.b.var(4);
    let motive = s.num;
    let body = two_branches(&mut s, 2, lost, kept, motive);
    let body = s.b.lam(&[i, d, z, e], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(
        error,
        CheckCode::RuntimeMatchOnErased,
        35,
        Some(ErasedKind::MatchOnErased),
    );
    let path = run.path("e", &[]);
    assert_eq!(shows(only(&errors), "value"), &path);
}

#[test]
fn a_runtime_mention_of_an_erased_definition_in_a_neutral_branch_is_the_second_kind() {
    let mut s = Setup::new();
    let i = s.b.binder(Mark::Many, "i", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let z = s.b.binder(Mark::Many, "z", s.empty_ty);
    // one => { held = plus(spin(i), lemma(i)); match z {} }
    let head = global_at(&mut s.b, s.lemma, 70);
    let count = s.b.var(2);
    let proved = s.b.app(head, &[count]);
    let fuel = s.b.var(2);
    let spun = unbounded_loop(&mut s, 41, fuel);
    let value = call(&mut s.b, s.plus, &[spun, proved]);
    let ty = s.num;
    let lost = neutral_block(&mut s, "held", ty, value, 1);
    let kept = s.b.var(3);
    let motive = s.num;
    let body = two_branches(&mut s, 1, lost, kept, motive);
    let body = s.b.lam(&[i, d, z], body);
    let lemma = s.lemma;
    let mut run = Run::of(s);
    run.info.erased.resize(lemma.index() as usize + 1, false);
    if let Some(slot) = run.info.erased.get_mut(lemma.index() as usize) {
        *slot = true;
    }
    let errors = run.errors(body);
    let error = only(&errors);
    refused(
        error,
        CheckCode::ErasedDefinitionAtRuntime,
        70,
        Some(ErasedKind::ErasedDefinition),
    );
    assert_eq!(shows(error, "definition"), &Datum::Global(lemma));
}

/// The one thing a neutral branch excuses: an owned value it did not use.
#[test]
fn an_owned_field_a_neutral_branch_does_not_use_is_excused() {
    let mut s = Setup::new();
    let opt = s.b.binder(Mark::One, "o", s.opt_ty);
    let z = s.b.binder(Mark::Many, "z", s.empty_ty);
    // match o { none => 0, some(value) => match z {} }
    let zero = s.b.u64_lit(0);
    let scrutinee = var(&mut s.b, 1, 2);
    let lost = {
        let empty = s.b.var(1);
        match_at(&mut s.b, 31, empty, Some(s.empty), s.num, &[], None)
    };
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.opt),
        s.num,
        &[
            Case {
                ctor: Some(s.none),
                names: &[],
                body: zero,
            },
            Case {
                ctor: Some(s.some),
                names: &["value"],
                body: lost,
            },
        ],
        None,
    );
    let body = s.b.lam(&[opt, z], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

/// `match d { one => { gone = drain(y.heap, y.heap, spin(i)); match gone {} },
/// two(n) => keep(y.heap) }`, where `y` holds a `Box`.
fn drained_twice(s: &mut Setup, d_ix: u32, y_ix: u32, i_ix: u32) -> TermId {
    let base = s.b.var(y_ix);
    let first = proj_at(&mut s.b, 60, base, 0, "heap");
    let base = s.b.var(y_ix);
    let second = proj_at(&mut s.b, 61, base, 0, "heap");
    let fuel = s.b.var(i_ix);
    let spun = unbounded_loop(s, 41, fuel);
    let head = s.b.global(s.drain);
    let value = s.b.app(head, &[first, second, spun]);
    let ty = s.empty_ty;
    let lost = neutral_block(s, "gone", ty, value, 0);
    // The `two(n)` branch stands under its field.
    let base = s.b.var(y_ix.saturating_add(1));
    let held = proj_at(&mut s.b, 22, base, 0, "heap");
    let kept = call(&mut s.b, s.keep, &[held]);
    let motive = s.heap;
    two_branches(s, d_ix, lost, kept, motive)
}

/// A branch control never gets past is a path like any other up to where
/// control stops (`lang.md` 2.6), so a path of a binding that such a branch
/// uses twice makes the binding `*` (`lang.md` 1.2). Its value is then needed
/// many times, and the owned name in it is the error, which names the binding.
#[test]
fn a_binding_a_neutral_branch_uses_twice_is_many() {
    // y = box_up(h); match d { one => { gone = drain(y.heap, y.heap, spin(i));
    // match gone {} }, two(n) => keep(y.heap) }
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let i = s.b.binder(Mark::Many, "i", s.num);
    let inner = drained_twice(&mut s, 2, 0, 1);
    let taken = s.b.var(2);
    let value = call(&mut s.b, s.box_up, &[taken]);
    let ty = s.box_ty;
    let body = let_at(&mut s.b, 50, "y", ty, value, inner);
    let body = s.b.lam(&[h, d, i], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    let path = run.path("h", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(50), "the binding")]);
    // The `gone` of the neutral block is the first `Let`.
    assert_eq!(run.let_mark(1), Some(Mark::Many));
}

/// A parameter at `1` that a neutral branch uses twice is refused at the
/// second use, as on any path (`lang.md` 1.1).
#[test]
fn a_parameter_a_neutral_branch_uses_twice_is_refused_at_the_second_use() {
    let mut s = Setup::new();
    let y = s.b.binder(Mark::One, "y", s.box_ty);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let i = s.b.binder(Mark::Many, "i", s.num);
    let body = drained_twice(&mut s, 1, 2, 0);
    let body = s.b.lam(&[y, d, i], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 61, None);
    let path = run.path("y", &["heap"]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(60), "first use")]);
}

/// In a neutral block a binding nothing reads is erased, so what
/// its value would have used counts nothing.
#[test]
fn a_binding_nothing_reads_in_a_neutral_block_is_erased_and_counts_nothing() {
    let mut s = Setup::new();
    let w = s.b.binder(Mark::One, "w", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let z = s.b.binder(Mark::Many, "z", s.empty_ty);
    // one => { a = keep(w); b = keep(w); match z {} }
    let taken = s.b.var(3);
    let inner_value = call(&mut s.b, s.keep, &[taken]);
    let ty = s.heap;
    let inner = neutral_block(&mut s, "b", ty, inner_value, 2);
    let taken = s.b.var(2);
    let outer_value = call(&mut s.b, s.keep, &[taken]);
    let lost = let_at(&mut s.b, 63, "a", ty, outer_value, inner);
    // two(n) => keep(w), one binder deeper.
    let held = s.b.var(3);
    let kept = call(&mut s.b, s.keep, &[held]);
    let motive = s.heap;
    let body = two_branches(&mut s, 1, lost, kept, motive);
    let body = s.b.lam(&[w, d, z], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
    // `b` is the first `Let` written, `a` the second, and neither is read.
    assert_eq!(run.let_mark(0), Some(Mark::Erased));
    assert_eq!(run.let_mark(1), Some(Mark::Erased));
}

// ---- lambdas and local functions ---------------------------------------------

#[test]
fn a_copyable_lambda_captures_an_owned_name_many_times() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let captured = var(&mut s.b, 2, 2);
    let y = s.b.binder(Mark::Many, "y", s.num);
    let lambda = s.b.lam(&[y], captured);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.run_many, &[lambda, count]);
    let body = s.b.lam(&[h, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, None);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

#[test]
fn an_owned_lambda_captures_an_owned_name_once() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let captured = var(&mut s.b, 2, 2);
    let y = s.b.binder(Mark::Many, "y", s.num);
    let lambda = s.b.lam(&[y], captured);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.run_one, &[lambda, count]);
    let body = s.b.lam(&[h, x], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn a_local_function_that_calls_itself_captures_many_times() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let x = s.b.binder(Mark::Many, "x", s.num);
    // rec(* y: u64) -> Heap { join(h, rec(y)); }
    let captured = var(&mut s.b, 3, 2);
    let itself = var(&mut s.b, 0, 3);
    let argument = var(&mut s.b, 1, 4);
    let again = s.b.app(itself, &[argument]);
    let inner = call(&mut s.b, s.join, &[captured, again]);
    let y = s.b.binder(Mark::Many, "y", s.num);
    let function = fix_at(
        &mut s.b,
        40,
        "rec",
        (FixKind::Function, Unfold::Transparent),
        &[y],
        s.heap,
        inner,
    );
    let count = var(&mut s.b, 0, 5);
    let body = s.b.app(function, &[count]);
    let body = s.b.lam(&[h, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, None);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

// ---- tuples ------------------------------------------------------------------

#[test]
fn a_tuple_counts_each_field_at_its_own_mark() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let first = s.b.binder(Mark::One, "a", s.heap);
    let second = s.b.binder(Mark::Many, "b", s.num);
    let ty = s.b.tuple_ty(&[first, second]);
    let taken = var(&mut s.b, 1, 2);
    let count = var(&mut s.b, 0, 3);
    let body = s.b.tuple(ty, &[taken, count]);
    let body = s.b.lam(&[h, x], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn an_owned_name_in_an_erased_field_of_a_tuple_is_not_used() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let h = s.b.binder(Mark::One, "h", ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let first = s.b.binder(Mark::Erased, "a", s.heap);
    let second = s.b.binder(Mark::Many, "b", s.num);
    let tuple_ty = s.b.tuple_ty(&[first, second]);
    let taken = var(&mut s.b, 1, 2);
    let count = var(&mut s.b, 0, 3);
    let body = s.b.tuple(tuple_ty, &[taken, count]);
    let body = s.b.lam(&[h, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
}

// ---- the erased kinds --------------------------------------------------------

#[test]
fn a_runtime_match_on_an_erased_value_of_two_constructors_is_the_first_kind() {
    let mut s = Setup::new();
    let d = s.b.binder(Mark::Erased, "d", s.two_ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let scrutinee = var(&mut s.b, 1, 2);
    let left = var(&mut s.b, 0, 3);
    let right = var(&mut s.b, 1, 4);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.num,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: left,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: right,
            },
        ],
        None,
    );
    let body = s.b.lam(&[d, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(
        error,
        CheckCode::RuntimeMatchOnErased,
        30,
        Some(ErasedKind::MatchOnErased),
    );
    let path = run.path("d", &[]);
    assert_eq!(shows(only(&errors), "value"), &path);
    let two = run.s.two;
    assert_eq!(shows(only(&errors), "type"), &Datum::TypeCon(two));
}

/// A tuple has no type former to name, so `lang.md` section 8 shows the type
/// of the value in words.
#[test]
fn a_runtime_match_on_an_erased_tuple_says_it_is_a_tuple() {
    let mut s = Setup::new();
    let first = s.b.binder(Mark::One, "a", s.heap);
    let second = s.b.binder(Mark::Many, "b", s.num);
    let held_ty = s.b.tuple_ty(&[first, second]);
    let held = s.b.binder(Mark::Erased, "t", held_ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let scrutinee = var(&mut s.b, 1, 2);
    // The branch stands under both fields, and uses neither: they are erased
    // with the tuple they come from.
    let count = var(&mut s.b, 2, 3);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        None,
        s.num,
        &[Case {
            ctor: None,
            names: &["a", "b"],
            body: count,
        }],
        None,
    );
    let body = s.b.lam(&[held, x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(
        error,
        CheckCode::RuntimeMatchOnErased,
        30,
        Some(ErasedKind::MatchOnErased),
    );
    let path = run.path("t", &[]);
    assert_eq!(shows(only(&errors), "value"), &path);
    assert_eq!(shows(error, "type"), &Datum::Text("a tuple"));
}

#[test]
fn a_runtime_match_on_an_erased_subsingleton_is_allowed() {
    let mut s = Setup::new();
    let d = s.b.binder(Mark::Erased, "d", s.unit_ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    let scrutinee = var(&mut s.b, 1, 2);
    let only_body = var(&mut s.b, 0, 3);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.unit),
        s.num,
        &[Case {
            ctor: Some(s.unit_of),
            names: &[],
            body: only_body,
        }],
        None,
    );
    let body = s.b.lam(&[d, x], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn a_runtime_mention_of_an_erased_definition_is_the_second_kind() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let head = global_at(&mut s.b, s.lemma, 2);
    let count = var(&mut s.b, 0, 3);
    let body = s.b.app(head, &[count]);
    let body = s.b.lam(&[x], body);
    let lemma = s.lemma;
    let mut run = Run::of(s);
    run.info.erased.resize(lemma.index() as usize + 1, false);
    if let Some(slot) = run.info.erased.get_mut(lemma.index() as usize) {
        *slot = true;
    }
    let errors = run.errors(body);
    let error = only(&errors);
    refused(
        error,
        CheckCode::ErasedDefinitionAtRuntime,
        2,
        Some(ErasedKind::ErasedDefinition),
    );
    assert_eq!(shows(error, "definition"), &Datum::Global(lemma));
}

#[test]
fn a_runtime_use_of_an_erased_path_is_the_third_kind() {
    let mut s = Setup::new();
    let shadow = s.b.binder(Mark::Erased, "h", s.heap);
    let taken = var(&mut s.b, 0, 2);
    let body = call(&mut s.b, s.keep, &[taken]);
    let body = s.b.lam(&[shadow], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Erased));
    assert_eq!(shows(error, "count"), &Datum::Text("once"));
}

// ---- what may not end --------------------------------------------------------

/// `loop spin(x) unbounded { spin(x); }`, which is the one thing that may not
/// end (`lang.md` 2.14).
fn unbounded_loop(s: &mut Setup, origin: u32, first: TermId) -> TermId {
    let state = s.b.binder(Mark::Many, "i", s.num);
    let itself = s.b.var(0);
    let argument = s.b.var(1);
    let again = s.b.app(itself, &[argument]);
    let spin = fix_at(
        &mut s.b,
        origin,
        "spin",
        (FixKind::Loop, Unfold::Opaque),
        &[state],
        s.num,
        again,
    );
    s.b.app(spin, &[first])
}

#[test]
fn something_that_may_not_end_in_an_erased_argument_is_refused() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let first = s.b.var(0);
    let spun = unbounded_loop(&mut s, 40, first);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.ignore_num, &[spun, count]);
    let body = s.b.lam(&[x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    refused(
        only(&errors),
        CheckCode::MayNotEndInErasedPosition,
        40,
        None,
    );
}

#[test]
fn a_binding_that_may_not_end_is_owned_even_when_nothing_uses_it() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let first = s.b.var(0);
    let spun = unbounded_loop(&mut s, 40, first);
    // The rest of the block stands under the binding, so `x` is index 1.
    let rest = var(&mut s.b, 1, 3);
    let body = let_at(&mut s.b, 50, "spun", s.num, spun, rest);
    let body = s.b.lam(&[x], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 50, None);
    let path = run.path("spun", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

// ---- loops -------------------------------------------------------------------

#[test]
fn the_state_of_a_loop_of_counters_comes_out_copyable() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    // loop go(i = x) { match d { one => i, two(n) => go(plus(i, i)) } }
    let index = s.b.binder(Mark::Many, "i", s.num);
    let leaves = s.b.var(1);
    // The `two(n)` branch stands under its field, so the state is index 2 and
    // the name of the loop is index 1.
    let first = s.b.var(2);
    let second = s.b.var(2);
    let doubled = call(&mut s.b, s.plus, &[first, second]);
    let itself = s.b.var(1);
    let again = s.b.app(itself, &[doubled]);
    let scrutinee = s.b.var(2);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.num,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: leaves,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: again,
            },
        ],
        None,
    );
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[index],
        s.num,
        inner,
    );
    let start = s.b.var(1);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[x, d], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.loop_marks(fix), vec![Mark::Many]);
}

#[test]
fn a_loop_that_threads_an_owned_value_comes_out_owned() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    // loop go(s = h) { match d { one => s, two(n) => go(keep(s)) } }
    let state = s.b.binder(Mark::One, "s", s.heap);
    let leaves = s.b.var(1);
    // The `two(n)` branch stands under its field.
    let carried = s.b.var(2);
    let kept = call(&mut s.b, s.keep, &[carried]);
    let itself = s.b.var(1);
    let again = s.b.app(itself, &[kept]);
    let scrutinee = s.b.var(2);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.heap,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: leaves,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: again,
            },
        ],
        None,
    );
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.heap,
        inner,
    );
    let start = var(&mut s.b, 1, 5);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[h, d], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.loop_marks(fix), vec![Mark::One]);
}

#[test]
fn a_loop_that_drops_an_owned_state_on_an_exit_names_the_exit() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let x = s.b.binder(Mark::Many, "x", s.num);
    // loop go(s = h) { match d { one => x, two(n) => go(s) } }
    let state = s.b.binder(Mark::One, "s", s.heap);
    let leaves = s.b.add_at(Term::Var(Ix(2)), Origin(20));
    // The `two(n)` branch stands under its field.
    let carried = var(&mut s.b, 2, 21);
    let itself = s.b.var(1);
    let again = app_at(&mut s.b, 22, itself, &[carried]);
    let scrutinee = s.b.var(3);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.num,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: leaves,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: again,
            },
        ],
        None,
    );
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.num,
        inner,
    );
    let start = var(&mut s.b, 2, 5);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[h, d, x], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 20, None);
    let path = run.path("s", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
    assert_eq!(run.loop_marks(fix), vec![Mark::One]);
}

/// `loop serve(w, h) unbounded { w = touch(w); serve(w, h); }` of `lang.md`
/// 2.14, as the elaborator writes it: a `Fix` of kind `Loop` applied to its
/// first values.
fn serve(s: &mut Setup, world: u32, held: u32) -> TermId {
    let first = s.b.binder(Mark::Many, "w", s.heap);
    let second = s.b.binder(Mark::One, "h", s.heap);
    // w1 = keep(w); serve(w1, h);
    let carried = s.b.var(2);
    let touched = call(&mut s.b, s.keep, &[carried]);
    let itself = s.b.var(1);
    let fresh = s.b.var(0);
    let kept = s.b.var(2);
    let again = s.b.app(itself, &[fresh, kept]);
    let inner = let_at(&mut s.b, 60, "w1", s.heap, touched, again);
    let go = fix_at(
        &mut s.b,
        40,
        "serve",
        (FixKind::Loop, Unfold::Opaque),
        &[first, second],
        s.heap,
        inner,
    );
    let start_world = var(&mut s.b, world, 5);
    let start_heap = var(&mut s.b, held, 6);
    s.b.app(go, &[start_world, start_heap])
}

#[test]
fn a_state_that_is_only_passed_on_is_owned_when_its_first_value_would_be_dropped() {
    let mut s = Setup::new();
    let w = s.b.binder(Mark::One, "w", s.heap);
    let h = s.b.binder(Mark::One, "h", s.heap);
    let body = serve(&mut s, 1, 0);
    let body = s.b.lam(&[w, h], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    assert_eq!(errors, Vec::new());
    // Neither state has a use to count, and leaving either erased would drop
    // an owned value outside the loop, so both come out `1` (`lang.md` 2.14).
    // `w` stands inside the value of a binding whose own mark is decided by
    // the mark of `w`, and it is only passed on all the same.
    assert_eq!(run.loop_marks(fix), vec![Mark::One, Mark::One]);
}

#[test]
fn a_state_that_is_only_passed_on_stays_erased_when_its_value_is_used_already() {
    let mut s = Setup::new();
    let w = s.b.binder(Mark::Many, "w", s.heap);
    let h = s.b.binder(Mark::One, "h", s.heap);
    // kept = keep(h); spun = loop serve(w, h) { .. }; join(kept, spun);
    let taken = s.b.var(0);
    let value = call(&mut s.b, s.keep, &[taken]);
    let spun = serve(&mut s, 2, 1);
    let left = s.b.var(1);
    let right = s.b.var(0);
    let rest = call(&mut s.b, s.join, &[left, right]);
    let inner = let_at(&mut s.b, 51, "spun", s.heap, spun, rest);
    let body = let_at(&mut s.b, 50, "kept", s.heap, value, inner);
    let body = s.b.lam(&[w, h], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    assert_eq!(errors, Vec::new());
    // `h` is already used once, so the pending use is dropped and the state
    // stays erased: what the loop holds is the erased shadow.
    assert_eq!(run.loop_marks(fix), vec![Mark::Erased, Mark::Erased]);
}

#[test]
fn a_definition_is_counted_again_once_for_each_state_variable() {
    let mut s = Setup::new();
    let w = s.b.binder(Mark::Many, "w", s.heap);
    let first = s.b.binder(Mark::One, "h1", s.heap);
    let second = s.b.binder(Mark::One, "h2", s.heap);
    // Two loops, each with a state that is only passed on, so the definition
    // is counted again once for each.
    let one = serve(&mut s, 2, 1);
    let two = serve(&mut s, 3, 1);
    let left = s.b.var(1);
    let right = s.b.var(0);
    let rest = call(&mut s.b, s.join, &[left, right]);
    let inner = let_at(&mut s.b, 51, "b", s.heap, two, rest);
    let body = let_at(&mut s.b, 50, "a", s.heap, one, inner);
    let body = s.b.lam(&[w, first, second], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    assert_eq!(errors, Vec::new());
    assert_eq!(
        run.loop_marks(Builder::fix_id(0)),
        vec![Mark::Erased, Mark::One]
    );
    assert_eq!(
        run.loop_marks(Builder::fix_id(1)),
        vec![Mark::Erased, Mark::One]
    );
}

#[test]
fn a_literal_counts_nothing() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let seven = s.b.u64_lit(7);
    let count = var(&mut s.b, 0, 2);
    let body = call(&mut s.b, s.plus, &[seven, count]);
    let body = s.b.lam(&[x], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

/// A state variable with no use to count whose first value owns nothing has
/// nothing to save, so it stays erased.
#[test]
fn a_state_with_no_use_and_no_owned_first_value_stays_erased() {
    let mut s = Setup::new();
    let w = s.b.binder(Mark::Many, "w", s.heap);
    let c = s.b.binder(Mark::Many, "c", s.heap);
    let body = serve(&mut s, 1, 0);
    let body = s.b.lam(&[w, c], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.loop_marks(fix), vec![Mark::Erased, Mark::Erased]);
}

/// The iterations that raise the marks of a loop walk its body over and over, and
/// none of what they read may reach a reader twice.
#[test]
fn the_rounds_of_a_loop_report_what_may_not_end_once() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    // The result type of the loop holds an `unbounded` loop of its own.
    let first = s.b.var(1);
    let spun = unbounded_loop(&mut s, 41, first);
    let head = s.b.global(s.wrap);
    let result = s.b.app(head, &[spun]);
    let index = s.b.binder(Mark::Many, "i", s.num);
    let leaves = s.b.var(1);
    let carried = s.b.var(2);
    let itself = s.b.var(1);
    let again = s.b.app(itself, &[carried]);
    let scrutinee = s.b.var(2);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.num,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: leaves,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: again,
            },
        ],
        None,
    );
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[index],
        result,
        inner,
    );
    let start = s.b.var(1);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[x, d], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    refused(
        only(&errors),
        CheckCode::MayNotEndInErasedPosition,
        41,
        None,
    );
}

/// The walk counts the body of a loop before its first values, and here too
/// the later origin is where the error stands.
#[test]
fn a_use_in_the_first_value_of_a_loop_is_the_first_of_the_two() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    // y = loop go(s = h) { match d { one => s, two(n) => go(s) } }; join(y, h)
    let state = s.b.binder(Mark::One, "s", s.heap);
    let leaves = s.b.var(1);
    // The `two(n)` branch stands under its field.
    let carried = s.b.var(2);
    let itself = s.b.var(1);
    let again = s.b.app(itself, &[carried]);
    let scrutinee = s.b.var(2);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.heap,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: leaves,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: again,
            },
        ],
        None,
    );
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.heap,
        inner,
    );
    let start = var(&mut s.b, 1, 60);
    let value = s.b.app(go, &[start]);
    let bound = var(&mut s.b, 0, 3);
    let held = var(&mut s.b, 2, 61);
    let rest = call(&mut s.b, s.join, &[bound, held]);
    let ty = s.heap;
    let body = let_at(&mut s.b, 50, "y", ty, value, rest);
    let body = s.b.lam(&[h, d], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 61, None);
    let path = run.path("h", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(60), "first use")]);
    assert_eq!(run.loop_marks(fix), vec![Mark::One]);
}

/// `loop go(s = h) { match d { one => s, two(n) => go(keep(h)) } }`: `s` is
/// dropped on the way around, and both its values need the owned `h`, so it
/// stays `1` with the error of that path. The body runs many times and
/// uses `h`, which is an error of its own, and both are reported.
#[test]
fn an_owned_state_dropped_on_the_way_around_keeps_its_error_beside_the_one_on_its_value() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let state = s.b.binder(Mark::Many, "s", s.heap);
    let leaves = var(&mut s.b, 1, 20);
    // Under `n`: `go` 1, `s` 2, `d` 3, `h` 4.
    let owned = var(&mut s.b, 4, 23);
    let kept = call(&mut s.b, s.keep, &[owned]);
    let itself = s.b.var(1);
    let again = app_at(&mut s.b, 22, itself, &[kept]);
    let scrutinee = s.b.var(2);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.heap,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: leaves,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: again,
            },
        ],
        None,
    );
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.heap,
        inner,
    );
    let start = var(&mut s.b, 1, 5);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[h, d], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    assert_eq!(errors.len(), 2, "{errors:#?}");
    let state_path = run.path("s", &[]);
    let held_path = run.path("h", &[]);
    let of = |path: &Datum| {
        errors
            .iter()
            .find(|error| shows(error, "path") == path)
            .unwrap_or_else(|| panic!("no error on {path:?}: {errors:#?}"))
    };
    refused(of(&state_path), CheckCode::Usage, 22, None);
    assert_eq!(shows(of(&state_path), "count"), &Datum::Text("0 times"));
    assert_eq!(
        shows(of(&held_path), "count"),
        &Datum::Text("more than once")
    );
    assert_eq!(run.loop_marks(fix), vec![Mark::One]);
}

/// `y = keep(h); loop go(s = y) { match d { one => s, two(n) => go(spare) } }`:
/// `s` is read on the way out only, and its first value is a binding whose
/// mark is not known yet. At `*` the binding would be needed many times, and
/// its value holds the owned `h`, so `s` stays `1` and keeps the error of the
/// way around (`lang.md` 1.2).
#[test]
fn a_state_whose_first_value_is_a_binding_of_an_owned_value_stays_one() {
    let mut s = Setup::new();
    let h = s.b.binder(Mark::One, "h", s.heap);
    let spare = s.b.binder(Mark::Many, "spare", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let state = s.b.binder(Mark::Many, "s", s.heap);
    // Inside `one`: `go` 0, `s` 1, `y` 2, `d` 3.
    let leaves = var(&mut s.b, 1, 20);
    // Inside `two(n)`: `n` 0, `go` 1, `s` 2, `y` 3, `d` 4, `spare` 5.
    let itself = s.b.var(1);
    let other = s.b.var(5);
    let again = app_at(&mut s.b, 22, itself, &[other]);
    let scrutinee = s.b.var(3);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.heap,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: leaves,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: again,
            },
        ],
        None,
    );
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.heap,
        inner,
    );
    let start = var(&mut s.b, 0, 5);
    let rest = s.b.app(go, &[start]);
    let owned = var(&mut s.b, 2, 6);
    let value = call(&mut s.b, s.keep, &[owned]);
    let ty = s.heap;
    let body = let_at(&mut s.b, 50, "y", ty, value, rest);
    let body = s.b.lam(&[h, spare, d], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 22, None);
    let path = run.path("s", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
    assert_eq!(run.loop_marks(fix), vec![Mark::One]);
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

/// `loop go(a = firsts[0], b = firsts[1]) { match d { one => exit, two(n) =>
/// around } }` under `function (x, start, d)`: the exit stands at 20 and the
/// way around at 22.
///
/// Inside `one` the scope is `go` 0, `b` 1, `a` 2, `d` 3, `start` 4 and `x`
/// 5; inside `two(n)` everything is one further, under `n` 0. The first
/// values stand under `d` 0, `start` 1 and `x` 2.
fn crossing(s: &mut Setup, ty: TermId, exit: TermId, around: TermId, firsts: &[TermId]) -> TermId {
    let first = s.b.binder(Mark::Many, "a", ty);
    let second = s.b.binder(Mark::Many, "b", ty);
    let scrutinee = s.b.var(3);
    let inner = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        ty,
        &[
            Case {
                ctor: Some(s.one_of),
                names: &[],
                body: exit,
            },
            Case {
                ctor: Some(s.two_of),
                names: &["n"],
                body: around,
            },
        ],
        None,
    );
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[first, second],
        ty,
        inner,
    );
    s.b.app(go, firsts)
}

/// `a` is read on the way out only, and `b` goes around into the place of
/// `a`: neither is used once on every path, so each is `*` when its values
/// fit `*` (`lang.md` 1.2). The values of `a` are `start` and `b`, those of
/// `b` are `x` and `n`, and with both at `*` all of them fit.
#[test]
fn two_states_that_pass_values_to_each_other_are_both_many() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let start = s.b.binder(Mark::Many, "start", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    // go(b, n) under `n`.
    let exit = var(&mut s.b, 2, 20);
    let itself = s.b.var(1);
    let moved = s.b.var(2);
    let fresh = s.b.var(0);
    let around = app_at(&mut s.b, 22, itself, &[moved, fresh]);
    let from = s.b.var(1);
    let other = s.b.var(2);
    let num = s.num;
    let body = crossing(&mut s, num, exit, around, &[from, other]);
    let body = s.b.lam(&[x, start, d], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.loop_marks(fix), vec![Mark::Many, Mark::Many]);
}

/// The same loop with `x` owned: at `*` the first value of `b` would be
/// needed many times, so `b` stays `1`; then `a` gets `b`, a state at `1`, in
/// a place that would be `*`, so `a` stays `1` too. Each keeps the error that
/// names the path it is not used on (`lang.md` 1.2).
#[test]
fn a_state_whose_value_is_an_owned_parameter_stays_one_and_so_does_the_state_it_feeds() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::One, "x", s.num);
    let start = s.b.binder(Mark::Many, "start", s.num);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    let exit = var(&mut s.b, 2, 20);
    let itself = s.b.var(1);
    let moved = s.b.var(2);
    let fresh = s.b.var(0);
    let around = app_at(&mut s.b, 22, itself, &[moved, fresh]);
    let from = s.b.var(1);
    let other = s.b.var(2);
    let num = s.num;
    let body = crossing(&mut s, num, exit, around, &[from, other]);
    let body = s.b.lam(&[x, start, d], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    assert_eq!(errors.len(), 2, "{errors:#?}");
    let a_path = run.path("a", &[]);
    let b_path = run.path("b", &[]);
    let of = |path: &Datum| {
        errors
            .iter()
            .find(|error| shows(error, "path") == path)
            .unwrap_or_else(|| panic!("no error on {path:?}: {errors:#?}"))
    };
    // `a` is not used on the way around, and `b` is not used on the way out.
    refused(of(&a_path), CheckCode::Usage, 22, None);
    assert_eq!(shows(of(&a_path), "count"), &Datum::Text("0 times"));
    refused(of(&b_path), CheckCode::Usage, 20, None);
    assert_eq!(shows(of(&b_path), "count"), &Datum::Text("0 times"));
    assert_eq!(run.loop_marks(fix), vec![Mark::One, Mark::One]);
}

/// `a` is read on the way out only and gets `b` on the way around, and `b`
/// is used once on every path, so it is `1` and not in question. At `*` the
/// value `b` of `a` would be needed many times, so `a` stays `1` with the
/// error of its path.
#[test]
fn a_state_whose_value_is_a_state_at_one_stays_one() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::One, "x", s.heap);
    let start = s.b.binder(Mark::Many, "start", s.heap);
    let d = s.b.binder(Mark::Many, "d", s.two_ty);
    // one => join(a, b); two(n) => go(b, start)
    let left = s.b.var(2);
    let right = s.b.var(1);
    let head = s.b.global(s.join);
    let exit = app_at(&mut s.b, 20, head, &[left, right]);
    let itself = s.b.var(1);
    let moved = s.b.var(2);
    let spare = s.b.var(5);
    let around = app_at(&mut s.b, 22, itself, &[moved, spare]);
    let from = s.b.var(1);
    let other = s.b.var(2);
    let heap = s.heap;
    let body = crossing(&mut s, heap, exit, around, &[from, other]);
    let body = s.b.lam(&[x, start, d], body);
    let fix = Builder::fix_id(0);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 22, None);
    let path = run.path("a", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
    assert_eq!(run.loop_marks(fix), vec![Mark::One, Mark::One]);
}

/// `loop go(i, j) { go(i, j) }`, applied to `firsts`.
fn two_state_loop(s: &mut Setup, firsts: &[TermId]) -> TermId {
    let first = s.b.binder(Mark::Many, "i", s.num);
    let second = s.b.binder(Mark::Many, "j", s.num);
    let itself = s.b.var(0);
    let left = s.b.var(2);
    let right = s.b.var(1);
    let again = s.b.app(itself, &[left, right]);
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[first, second],
        s.num,
        again,
    );
    s.b.app(go, firsts)
}

/// The `Fix` of a loop is applied where it is written, and an `App` of the
/// wrong number of arguments is `CoreError::Arity` like any other.
#[test]
fn a_loop_applied_to_too_many_first_values_is_an_arity_error() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let one = s.b.var(0);
    let two = s.b.var(0);
    let three = s.b.var(0);
    let body = two_state_loop(&mut s, &[one, two, three]);
    let body = s.b.lam(&[x], body);
    let mut run = Run::of(s);
    assert_eq!(
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body),
        Err(CoreError::Arity)
    );
}

#[test]
fn a_loop_applied_to_too_few_first_values_is_an_arity_error() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let one = s.b.var(0);
    let body = two_state_loop(&mut s, &[one]);
    let body = s.b.lam(&[x], body);
    let mut run = Run::of(s);
    assert_eq!(
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body),
        Err(CoreError::Arity)
    );
}

#[test]
fn a_call_of_the_name_of_a_loop_with_too_many_arguments_is_an_arity_error() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    // loop go(i) { go(i, i) }
    let state = s.b.binder(Mark::Many, "i", s.num);
    let itself = s.b.var(0);
    let left = s.b.var(1);
    let right = s.b.var(1);
    let again = s.b.app(itself, &[left, right]);
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.num,
        again,
    );
    let start = s.b.var(0);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[x], body);
    let mut run = Run::of(s);
    assert_eq!(
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body),
        Err(CoreError::Arity)
    );
}

// ---- what the pass refuses to read -------------------------------------------

#[test]
fn a_term_nested_past_the_limit_is_too_deep_and_not_a_crash() {
    let answer = lus_testkit::with_big_stack(|| {
        let mut s = Setup::new();
        let x = s.b.binder(Mark::Many, "x", s.num);
        let mut body = s.b.var(0);
        let value = s.b.var(0);
        for _ in 0..MAX_DEPTH.saturating_add(20) {
            body = let_at(&mut s.b, 0, "step", s.num, value, body);
        }
        let body = s.b.lam(&[x], body);
        let mut run = Run::of(s);
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body).err()
    });
    assert_eq!(answer, Some(CoreError::TooDeep));
}

#[test]
fn a_projection_on_something_that_is_no_path_is_an_error_and_not_a_crash() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let head = s.b.ctor(s.box_of);
    let taken = s.b.var(0);
    let count = s.b.var(0);
    let _ = taken;
    let built = s.b.app(head, &[count, count]);
    let body = proj_at(&mut s.b, 2, built, 1, "tag");
    let body = s.b.lam(&[x], body);
    let mut run = Run::of(s);
    assert_eq!(
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body),
        Err(CoreError::Malformed)
    );
}

#[test]
fn a_let_id_the_pass_never_met_keeps_the_erased_mark() {
    let mut s = Setup::new();
    let x = s.b.binder(Mark::Many, "x", s.num);
    let body = s.b.var(0);
    let body = s.b.lam(&[x], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), None);
    assert_eq!(run.info.let_marks, Vec::<Mark>::new());
}

/// An empty `match` is a refutation: it looks at nothing, so rule 5 of
/// `lang.md` 1.3 lets it stand on an erased value of any type. This is `nth`
/// of the prelude, which refutes an erased `Lt(index, zero)`.
#[test]
fn a_runtime_match_with_no_branch_on_an_erased_value_is_allowed() {
    let mut s = Setup::new();
    let d = s.b.binder(Mark::Erased, "d", s.two_ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let body = match_at(&mut s.b, 30, scrutinee, Some(s.two), s.num, &[], None);
    let body = s.b.lam(&[d], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

/// `Rec = type { mk(* tag: u64, spec: u64); };`, a record with one runtime
/// field and one erased one, and a binder `* r: Rec` over it.
fn record_with_an_erased_field(s: &mut Setup) -> Binder {
    let num = s.num;
    let tag = s.b.binder(Mark::Many, "tag", num);
    let num = s.num;
    let spec = s.b.binder(Mark::Erased, "spec", num);
    let id = s.b.declare_type("Rec", &[], &[]);
    s.b.declare_ctor(id, "mk", &[tag, spec], &[]);
    let ty = s.b.add_at(Term::TypeCon(id), Origin(10));
    s.b.binder(Mark::Many, "r", ty)
}

#[test]
fn a_whole_move_of_a_record_reads_no_erased_field_of_it() {
    // A use of the record as a whole is one use of every field of it
    // (`lang.md` 2.10), and an erased field has nothing there to be used
    // (`lang.md` 1.2), so the move owes it nothing.
    let mut s = Setup::new();
    let r = record_with_an_erased_field(&mut s);
    let body = var(&mut s.b, 0, 2);
    let body = s.b.lam(&[r], body);
    let mut run = Run::of(s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn a_runtime_read_of_an_erased_field_is_still_refused() {
    // The path names the field itself, where a `u64` runs: that is a read of
    // what nothing holds at runtime (`lang.md` 1.1 and 1.2).
    let mut s = Setup::new();
    let r = record_with_an_erased_field(&mut s);
    let base = var(&mut s.b, 0, 2);
    let body = proj_at(&mut s.b, 20, base, 1, "spec");
    let body = s.b.lam(&[r], body);
    let mut run = Run::of(s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 20, Some(ErasedKind::ErasedPath));
    let path = run.path("r", &["spec"]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Erased));
    assert_eq!(shows(error, "count"), &Datum::Text("once"));
}
