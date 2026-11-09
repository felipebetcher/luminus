//! The usage pass (lang.md 1.1), on terms made by hand with
//! `lus_core::testing`.
//!
//! Each test builds the body of one definition as the elaborator would build
//! it, runs [`check_body`] and reads what came back: the errors, and the
//! classes the pass wrote for the bindings and for the state of the loops.
//!
//! Every variable counts at the class of its type (`lang.md` 1.3, rule 2):
//! `Heap` is declared `linear Type` and `u64` is declared `free Type`, so a `Heap` is
//! used exactly once and a `u64` any number of times. Nothing is written on
//! a binder but `ghost`, `linear` and `tracked` (`lang.md` 1.2).
//!
//! The last part is the fourth class, on the fixture of tokens: `Heap` there
//! is declared `tracked Type`, a token, which is counted and never in the
//! program.
//!
//! Every term a test asserts on is given an origin of its own, so that an
//! error can be read as the line it would stand on.

use lus_core::check::usage::{ErasedKind, UsageError, check_body, check_global};
use lus_core::check::{CheckCode, Datum};
use lus_core::eval::Cx;
use lus_core::level::LevelGraph;
use lus_core::region::Region;
use lus_core::testing::{Builder, Memory, Tokens};
use lus_term::check::CheckInfo;
use lus_term::check::Kind;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, CtorId, FixId, GlobalId, Ix, Mark, Name, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::{
    Binder, BranchData, FixData, FixKind, LetData, MatchData, PiClass, SortClass, Term, Unfold,
    Written,
};

// ---- making terms with origins ----------------------------------------------

fn var(b: &mut Builder, ix: u32, origin: u32) -> TermId {
    b.add_at(Term::Var(Ix(ix)), Origin(origin))
}

fn global_at(b: &mut Builder, id: GlobalId, origin: u32) -> TermId {
    b.add_at(Term::own_global(id), Origin(origin))
}

fn app_at(b: &mut Builder, origin: u32, fun: TermId, args: &[TermId]) -> TermId {
    let range = b.store.add_terms(args);
    b.add_at(Term::App(fun, range), Origin(origin))
}

fn call(b: &mut Builder, id: GlobalId, args: &[TermId]) -> TermId {
    let head = b.global(id);
    b.app(head, args)
}

fn lam_at(b: &mut Builder, origin: u32, binders: &[Binder], body: TermId) -> TermId {
    let telescope = b.telescope(binders);
    b.add_at(Term::Lam(telescope, body), Origin(origin))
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
                trace: lus_term::term::Range::empty(),
                ctor: case.ctor,
                names: b.store.add_names(&names),
                hypotheses,
                body: case.body,
            }
        })
        .collect();
    let range = b.store.add_branches(&branches);
    let id = b.store.add_match(MatchData {
        omitted: lus_term::term::Range::empty(),
        scrutinee,
        type_con,
        motive_name,
        motive,
        branches: range,
        default,
        place: None,
        of: None,
        respects: None,
        invert: None,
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
/// with no size, records over it, and functions that take it at each class.
struct Setup {
    b: Builder,
    /// The type `Heap`, declared of `linear Type`.
    heap: TermId,
    /// The type `u64`, declared of `free Type`.
    num: TermId,
    /// `Box = type { box(heap: Heap, tag: u64); };`, of class `linear`.
    boxed: TypeConId,
    box_of: CtorId,
    box_ty: TermId,
    /// `Pair = type { pair(first: Heap, spare: Heap); };`
    pair_ty: TermId,
    /// `Opt = type { none; some(value: Heap); };`, of class `linear`.
    opt: TypeConId,
    none: CtorId,
    some: CtorId,
    opt_ty: TermId,
    /// `Maybe = type (T: Type) { nothing; just(value: T); };`, of the class
    /// of `T`.
    maybe: TypeConId,
    nothing: CtorId,
    just: CtorId,
    /// `Two = type { one; two(n: u64); };`, of class `free` and no subsingleton.
    two: TypeConId,
    one_of: CtorId,
    two_of: CtorId,
    two_ty: TermId,
    /// `Unit = type { unit; };`, a subsingleton of class `ghost`.
    unit: TypeConId,
    unit_of: CtorId,
    unit_ty: TermId,
    /// `Empty = type { };`
    empty: TypeConId,
    empty_ty: TermId,
    /// `keep: function(h: Heap) -> Heap;`
    keep: GlobalId,
    /// `pass: function(T: Type, x: T) -> T;`, whose `x` has the class of the
    /// `T` of each call.
    pass: GlobalId,
    /// `box_up: function(h: Heap) -> Box;`
    box_up: GlobalId,
    /// `spend: function(h: Heap) -> u64;`
    spend: GlobalId,
    /// `ignore: function(h: ghost Heap, x: u64) -> u64;`
    ignore: GlobalId,
    /// `ignore_num: function(n: ghost u64, x: u64) -> u64;`
    ignore_num: GlobalId,
    /// `join: function(a: Heap, b: Heap) -> Heap;`
    join: GlobalId,
    /// `plus: function(a: u64, b: u64) -> u64;`
    plus: GlobalId,
    /// `run_many: function(f: function (y: u64) -> Heap, x: u64) -> Heap;`
    run_many: GlobalId,
    /// The same with the lambda written `linear`.
    run_one: GlobalId,
    /// `join_opt: function(a: Opt, b: Opt) -> Opt;`
    join_opt: GlobalId,
    /// `lemma: function(x: u64) -> u64;`, which a test marks erased.
    lemma: GlobalId,
    /// `external Wrap: function (n: ghost u64) -> Type;`, to write a type that holds
    /// a term.
    wrap: GlobalId,
    /// `drain: function(a: Heap, b: Heap, n: u64) -> Empty;`
    drain: GlobalId,
    /// The same with one `Heap`.
    drain_one: GlobalId,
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

        let boxed = b.declare_type("Box", &[], &[]);
        let box_ty = b.type_con(boxed);
        let field = b.written(Written::None, "heap", heap);
        let tag = b.written(Written::None, "tag", num);
        let box_of = b.declare_ctor(boxed, "box", &[field, tag], &[]);

        let pair = b.declare_type("Pair", &[], &[]);
        let pair_ty = b.type_con(pair);
        let first = b.written(Written::None, "first", heap);
        let spare = b.written(Written::None, "spare", heap);
        let _pair_of = b.declare_ctor(pair, "pair", &[first, spare], &[]);

        let opt = b.declare_type("Opt", &[], &[]);
        let opt_ty = b.type_con(opt);
        let none = b.declare_ctor(opt, "none", &[], &[]);
        let value = b.written(Written::None, "value", heap);
        let some = b.declare_ctor(opt, "some", &[value], &[]);

        let sort = b.sort();
        let param = b.written(Written::None, "T", sort);
        let maybe = b.declare_type("Maybe", &[param], &[]);
        let nothing = b.declare_ctor(maybe, "nothing", &[], &[]);
        // The field stands under the parameter: `T` is index 0.
        let t_in_value = b.var(0);
        let value = b.written(Written::None, "value", t_in_value);
        let just = b.declare_ctor(maybe, "just", &[value], &[]);

        let two = b.declare_type("Two", &[], &[]);
        let two_ty = b.type_con(two);
        let one_of = b.declare_ctor(two, "one", &[], &[]);
        let count = b.written(Written::None, "n", num);
        let two_of = b.declare_ctor(two, "two", &[count], &[]);

        let unit = b.declare_type("Unit", &[], &[]);
        let unit_ty = b.type_con(unit);
        let unit_of = b.declare_ctor(unit, "unit", &[], &[]);

        let empty = b.declare_type("Empty", &[], &[]);
        let empty_ty = b.type_con(empty);

        let binder = b.written(Written::None, "h", heap);
        let ty = b.pi(&[binder], heap);
        let keep = b.declare_global("keep", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let sort = b.sort();
        let t = b.written(Written::None, "T", sort);
        let t_in_x = b.var(0);
        let x = b.written(Written::None, "x", t_in_x);
        let t_in_result = b.var(1);
        let ty = b.pi(&[t, x], t_in_result);
        let pass = b.declare_global("pass", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let binder = b.written(Written::None, "h", heap);
        let ty = b.pi(&[binder], box_ty);
        let box_up = b.declare_global("box_up", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let binder = b.written(Written::None, "h", heap);
        let ty = b.pi(&[binder], num);
        let spend = b.declare_global("spend", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let shadow = b.written(Written::Ghost, "h", heap);
        let x = b.written(Written::None, "x", num);
        let ty = b.pi(&[shadow, x], num);
        let ignore = b.declare_global("ignore", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let shadow = b.written(Written::Ghost, "n", num);
        let x = b.written(Written::None, "x", num);
        let ty = b.pi(&[shadow, x], num);
        let ignore_num = b.declare_global(
            "ignore_num",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        let left = b.written(Written::None, "a", heap);
        let right = b.written(Written::None, "b", heap);
        let ty = b.pi(&[left, right], heap);
        let join = b.declare_global("join", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let left = b.written(Written::None, "a", num);
        let right = b.written(Written::None, "b", num);
        let ty = b.pi(&[left, right], num);
        let plus = b.declare_global("plus", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let y = b.written(Written::None, "y", num);
        let lambda_ty = b.pi(&[y], heap);
        let f = b.written(Written::None, "f", lambda_ty);
        let x = b.written(Written::None, "x", num);
        let ty = b.pi(&[f, x], heap);
        let run_many = b.declare_global(
            "run_many",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );
        let f = b.written(Written::Once, "f", lambda_ty);
        let x = b.written(Written::None, "x", num);
        let ty = b.pi(&[f, x], heap);
        let run_one =
            b.declare_global("run_one", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let left = b.written(Written::None, "a", opt_ty);
        let right = b.written(Written::None, "b", opt_ty);
        let ty = b.pi(&[left, right], opt_ty);
        let join_opt = b.declare_global(
            "join_opt",
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );

        let x = b.written(Written::None, "x", num);
        let ty = b.pi(&[x], num);
        let lemma = b.declare_global("lemma", ty, None, Unfold::Transparent, GlobalKind::Def);

        let n = b.written(Written::Ghost, "n", num);
        let sort = b.sort();
        let ty = b.pi(&[n], sort);
        let wrap = b.declare("Wrap", ty);

        let left = b.written(Written::None, "a", heap);
        let right = b.written(Written::None, "b", heap);
        let fuel = b.written(Written::None, "n", num);
        let ty = b.pi(&[left, right, fuel], empty_ty);
        let drain = b.declare_global("drain", ty, None, Unfold::Transparent, GlobalKind::Extern);
        let left = b.written(Written::None, "a", heap);
        let fuel = b.written(Written::None, "n", num);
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
            pair_ty,
            opt,
            none,
            some,
            opt_ty,
            maybe,
            nothing,
            just,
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
            pass,
            box_up,
            spend,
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
            Some(Term::Global(id, ..)) => id,
            _ => panic!("the fixture holds `Heap` as a global"),
        };
        global_at(&mut self.b, id, origin)
    }

    /// `Maybe(arg)`.
    fn maybe_of(&mut self, arg: TermId) -> TermId {
        let head = self.b.type_con(self.maybe);
        self.b.app(head, &[arg])
    }
}

/// The fixture moved into a context, with the tables the pass reads and
/// writes.
struct Run<'r> {
    s: Setup,
    cx: Cx<'r>,
    levels: LevelGraph,
    info: CheckInfo,
}

impl<'r> Run<'r> {
    fn of(region: &'r Region, mut s: Setup) -> Run<'r> {
        let levels = s.b.level_graph();
        let cx = s.b.take_cx(region);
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

    /// The class the pass wrote for a `Let` of the body, as its mark.
    fn let_mark(&self, at: u32) -> Option<Mark> {
        self.info.let_marks.get(at as usize).copied()
    }

    /// The classes the pass wrote for the state of one loop, as marks.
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
    let h = s.b.written(Written::None, "h", s.heap);
    let use_once = var(&mut s.b, 0, 2);
    let body = call(&mut s.b, s.keep, &[use_once]);
    let body = s.b.lam(&[h], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn an_owned_name_used_twice_is_refused_at_the_second_use() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let first = var(&mut s.b, 0, 2);
    let second = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.join, &[first, second]);
    let body = s.b.lam(&[h], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let h = s.b.written(Written::None, "h", s.heap);
    // y = keep(h); join(y, h)
    let taken = var(&mut s.b, 0, 60);
    let value = call(&mut s.b, s.keep, &[taken]);
    let bound = var(&mut s.b, 0, 3);
    let again = var(&mut s.b, 1, 61);
    let rest = call(&mut s.b, s.join, &[bound, again]);
    let ty = s.heap;
    let body = let_at(&mut s.b, 50, "y", ty, value, rest);
    let body = s.b.lam(&[h], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let spare = s.b.written(Written::None, "spare", ty);
    let h = s.b.written(Written::None, "h", s.heap);
    let body = var(&mut s.b, 1, 2);
    let body = s.b.lam(&[h, spare], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 10, None);
    let path = run.path("spare", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

/// `pass(T, x)` counts `x` at the class `T` has at the call (`lang.md` 1.3,
/// rule 2): at `T = Heap` an owned name is used once, at `T = Unit` it is
/// not used at all, and at `T = u64` it stands where it may be copied.
#[test]
fn an_argument_counts_at_the_class_of_its_binder_at_the_instance() {
    let passed = |pick: fn(&Setup) -> TermId| {
        let mut s = Setup::new();
        let ty = s.heap_at(10);
        let h = s.b.written(Written::None, "h", ty);
        let at = pick(&s);
        let use_once = var(&mut s.b, 0, 2);
        let body = call(&mut s.b, s.pass, &[at, use_once]);
        let body = s.b.lam(&[h], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        run.errors(body)
    };
    assert_eq!(passed(|s| s.heap), Vec::new());
    let errors = passed(|s| s.unit_ty);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
    let errors = passed(|s| s.num);
    refused(only(&errors), CheckCode::Usage, 2, None);
    assert_eq!(
        shows(only(&errors), "count"),
        &Datum::Text("more than once")
    );
}

#[test]
fn an_owned_name_at_an_erased_parameter_is_not_used_at_all() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let h = s.b.written(Written::None, "h", ty);
    let x = s.b.written(Written::None, "x", s.num);
    let shadow = var(&mut s.b, 1, 2);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.ignore, &[shadow, count]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
}

/// `linear x: u64` is a copyable value this binder consumes once (`lang.md` 1.2):
/// it counts at `linear`, so a second use is refused.
#[test]
fn a_copyable_value_written_one_is_used_exactly_once() {
    let mut s = Setup::new();
    let x = s.b.written(Written::Once, "x", s.num);
    let first = var(&mut s.b, 0, 2);
    let second = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.plus, &[first, second]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 3, None);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(error.error.related, vec![(Origin(2), "first use")]);
}

/// `x: T` has the class the sort of `T` says (`lang.md` 1.3, rule 2): under
/// `T: free Type` it may be used twice, and under bare `Type` its class is not
/// known and counts as `linear`.
#[test]
fn a_variable_of_a_type_variable_counts_at_the_class_of_its_sort() {
    let used_twice = |class: SortClass| {
        let mut s = Setup::new();
        let sort = s.b.sort_of(class);
        let t = s.b.written(Written::None, "T", sort);
        let t_in_x = s.b.var(0);
        let x = s.b.written(Written::None, "x", t_in_x);
        // pass(T, x) twice, joined as two `u64`s: the shape is what is counted.
        let t_here = s.b.var(1);
        let first = var(&mut s.b, 0, 2);
        let left = call(&mut s.b, s.pass, &[t_here, first]);
        let t_here = s.b.var(1);
        let second = var(&mut s.b, 0, 3);
        let right = call(&mut s.b, s.pass, &[t_here, second]);
        let body = call(&mut s.b, s.plus, &[left, right]);
        let body = s.b.lam(&[t, x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        run.errors(body)
    };
    assert_eq!(used_twice(SortClass::Many), Vec::new());
    for class in [SortClass::Any, SortClass::One] {
        let errors = used_twice(class);
        refused(only(&errors), CheckCode::Usage, 3, None);
    }
    // Under `ghost Type` the value is erased, and `pass` takes it at the class
    // of `T`, which is `ghost` too: nothing is used.
    assert_eq!(used_twice(SortClass::Zero), Vec::new());
}

// ---- paths -------------------------------------------------------------------

#[test]
fn a_copyable_field_that_no_path_reaches_is_no_error() {
    let mut s = Setup::new();
    let boxed = s.b.written(Written::None, "b", s.box_ty);
    let base = var(&mut s.b, 0, 2);
    let body = proj_at(&mut s.b, 2, base, 0, "heap");
    let body = s.b.lam(&[boxed], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn an_owned_field_that_no_path_reaches_is_refused_at_the_binder() {
    let mut s = Setup::new();
    let ty = s.pair_ty;
    let ty = {
        // The binder stands where its type is written.
        let id = match s.b.store.term(ty) {
            Some(Term::TypeCon(id, ..)) => id,
            _ => panic!("the fixture holds `Pair` as a type former"),
        };
        s.b.add_at(Term::own_type_con(id), Origin(10))
    };
    let pair = s.b.written(Written::None, "t", ty);
    let base = var(&mut s.b, 0, 2);
    let body = proj_at(&mut s.b, 2, base, 0, "first");
    let body = s.b.lam(&[pair], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let boxed = s.b.written(Written::None, "b", s.box_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

#[test]
fn a_field_moved_out_and_then_the_whole_record_is_the_path_twice() {
    let mut s = Setup::new();
    let boxed = s.b.written(Written::None, "b", s.box_ty);
    let base = var(&mut s.b, 0, 2);
    let moved = proj_at(&mut s.b, 2, base, 0, "heap");
    let whole = var(&mut s.b, 0, 3);
    let head = s.b.global(s.join);
    // `join` takes two `Heap`s; the shape is what is counted here, and the
    // second argument is the record as a whole.
    let body = s.b.app(head, &[moved, whole]);
    let body = s.b.lam(&[boxed], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 3, None);
    let path = run.path("b", &["heap"]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(2), "first use")]);
}

// ---- bindings ----------------------------------------------------------------

/// A binding has the class of its type (`lang.md` 1.2): an owned binding
/// that nothing uses is refused at the binding, and its value still runs
/// once, so the `h` it takes is used.
#[test]
fn an_owned_binding_that_nothing_uses_is_refused_at_the_binding() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let h = s.b.written(Written::None, "h", ty);
    let x = s.b.written(Written::None, "x", s.num);
    let taken = var(&mut s.b, 1, 2);
    let value = call(&mut s.b, s.keep, &[taken]);
    let rest = var(&mut s.b, 1, 3);
    let body = let_at(&mut s.b, 4, "unused", s.heap, value, rest);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 4, None);
    let path = run.path("unused", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

/// A copyable binding that nothing uses is no error, and a binding written
/// `ghost` is erased: its value counts nothing (`lang.md` 1.3, rule 1).
#[test]
fn a_binding_counts_its_value_by_its_class() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let h = s.b.written(Written::None, "h", ty);
    let x = s.b.written(Written::None, "x", s.num);
    // n = plus(x, x); m: ghost Heap = keep(h); x
    let first = var(&mut s.b, 0, 2);
    let second = var(&mut s.b, 0, 3);
    let sum = call(&mut s.b, s.plus, &[first, second]);
    let taken = var(&mut s.b, 2, 4);
    let kept = call(&mut s.b, s.keep, &[taken]);
    let rest = var(&mut s.b, 2, 5);
    let name = s.b.name("m");
    let id = s.b.store.add_let(LetData {
        name,
        ty: s.heap,
        written: Written::Ghost,
        value: kept,
        body: rest,
    });
    let inner = s.b.add_at(Term::Let(id), Origin(51));
    let body = let_at(&mut s.b, 50, "n", s.num, sum, inner);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    // `h` is only in the value of `m`, which is erased, so it is never used.
    refused(only(&errors), CheckCode::Usage, 10, None);
    let path = run.path("h", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    // `m` is the first `Let` written and `n` the second.
    assert_eq!(run.let_mark(0), Some(Mark::Erased));
    assert_eq!(run.let_mark(1), Some(Mark::Many));
}

#[test]
fn a_binding_used_once_is_owned_and_its_value_is_counted_once() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let taken = var(&mut s.b, 0, 2);
    let value = call(&mut s.b, s.keep, &[taken]);
    let rest = var(&mut s.b, 0, 3);
    let body = let_at(&mut s.b, 4, "held", s.heap, value, rest);
    let body = s.b.lam(&[h], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

/// An owned binding used twice is refused at its second use, as a parameter
/// is. Its value runs once where it is written, so the `h` it reads is used
/// once.
#[test]
fn an_owned_binding_used_twice_is_refused_and_its_value_is_counted_once() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let value = var(&mut s.b, 0, 2);
    let first = var(&mut s.b, 0, 3);
    let second = var(&mut s.b, 0, 4);
    let rest = call(&mut s.b, s.join, &[first, second]);
    let body = let_at(&mut s.b, 5, "held", s.heap, value, rest);
    let body = s.b.lam(&[h], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 4, None);
    let path = run.path("held", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(3), "first use")]);
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

/// A copyable binding may be used twice, and its value still runs once: the
/// owned `h` it consumes is used once.
#[test]
fn a_copyable_binding_used_twice_runs_its_value_once() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    // n = spend(h); plus(n, n)
    let taken = var(&mut s.b, 0, 2);
    let value = call(&mut s.b, s.spend, &[taken]);
    let first = var(&mut s.b, 0, 3);
    let second = var(&mut s.b, 0, 4);
    let rest = call(&mut s.b, s.plus, &[first, second]);
    let body = let_at(&mut s.b, 5, "n", s.num, value, rest);
    let body = s.b.lam(&[h], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), Some(Mark::Many));
}

/// A path bound to a name flows into the binder and is counted at its class
/// (`lang.md` 2.7): `y: u64 = z; plus(y, y)` with `z: linear u64` uses `z` more
/// than once, as `plus(z, z)` does. The value `spend(h)` above runs once
/// instead, and `h` is used once however often `n` is.
#[test]
fn a_path_bound_to_a_copyable_name_is_used_at_the_class_of_the_binder() {
    let mut s = Setup::new();
    let z = s.b.written(Written::Once, "z", s.num);
    let value = var(&mut s.b, 0, 2);
    let first = var(&mut s.b, 0, 3);
    let second = var(&mut s.b, 0, 4);
    let rest = call(&mut s.b, s.plus, &[first, second]);
    let body = let_at(&mut s.b, 5, "y", s.num, value, rest);
    let body = s.b.lam(&[z], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, None);
    let path = run.path("z", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(run.let_mark(0), Some(Mark::Many));
}

/// A copyable path bound to a copyable name is no error. The same path bound
/// to a name written `linear` is one use of `z`: the name is what a copyable
/// argument then uses more than once, so the error is on `y` alone.
#[test]
fn a_path_bound_to_a_name_written_one_is_one_use_of_the_path() {
    let bound = |z_written: Written, y_written: Written| {
        let mut s = Setup::new();
        let z = s.b.written(z_written, "z", s.num);
        let value = var(&mut s.b, 0, 2);
        let first = var(&mut s.b, 0, 3);
        let second = s.b.u64_lit(1);
        let rest = call(&mut s.b, s.plus, &[first, second]);
        let name = s.b.name("y");
        let id = s.b.store.add_let(LetData {
            name,
            ty: s.num,
            written: y_written,
            value,
            body: rest,
        });
        let body = s.b.add_at(Term::Let(id), Origin(5));
        let body = s.b.lam(&[z], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        let errors = run.errors(body);
        (errors, run.path("y", &[]))
    };
    let (errors, _) = bound(Written::None, Written::None);
    assert_eq!(errors, Vec::new());
    let (errors, path) = bound(Written::Once, Written::Once);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 3, None);
    assert_eq!(shows(error, "path"), &path);
}

/// A copyable field bound to a copyable name may be used twice; the owned
/// field next to it, which no path reached, is what is refused.
#[test]
fn a_copyable_field_bound_to_a_copyable_name_may_be_used_twice() {
    let mut s = Setup::new();
    let bx = s.b.written(Written::None, "bx", s.box_ty);
    // t = bx.tag; plus(t, t), and bx.heap is left in bx.
    let base = var(&mut s.b, 0, 2);
    let tag = proj_at(&mut s.b, 3, base, 1, "tag");
    let first = var(&mut s.b, 0, 4);
    let second = var(&mut s.b, 0, 5);
    let rest = call(&mut s.b, s.plus, &[first, second]);
    let body = let_at(&mut s.b, 6, "t", s.num, tag, rest);
    let body = s.b.lam(&[bx], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    // The copyable field is fine; the owned field `heap` no path reached is
    // what is refused.
    let error = only(&errors);
    let path = run.path("bx", &["heap"]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

// ---- `match` -----------------------------------------------------------------

#[test]
fn branches_that_disagree_on_an_owned_name_are_refused_where_it_is_not_used() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let taken = var(&mut s.b, 1, 2);
    let head = s.b.ctor(s.some);
    let used = app_at(&mut s.b, 20, head, &[taken]);
    let dropped = s.b.add_at(Term::own_ctor(s.none), Origin(21));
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let h = s.b.written(Written::None, "h", ty);
    let nothing = s.b.written(Written::None, "e", s.empty_ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let body = match_at(&mut s.b, 30, scrutinee, Some(s.empty), s.heap, &[], None);
    let body = s.b.lam(&[h, nothing], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    // `h` is never used and nothing is refused: control never gets past the
    // `match`, so the binder owes nothing (`lang.md` 2.6).
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn an_underscore_catch_all_on_an_owned_scrutinee_never_uses_it() {
    let mut s = Setup::new();
    let ty = {
        let id = match s.b.store.term(s.opt_ty) {
            Some(Term::TypeCon(id, ..)) => id,
            _ => panic!("the fixture holds `Opt` as a type former"),
        };
        s.b.add_at(Term::own_type_con(id), Origin(10))
    };
    let opt = s.b.written(Written::None, "o", ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let default = s.b.add_at(Term::own_ctor(s.none), Origin(21));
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
}

/// `Maybe(u64)` is copyable, so a catch-all that drops it is no error.
#[test]
fn an_underscore_catch_all_on_a_copyable_scrutinee_is_no_error() {
    let mut s = Setup::new();
    let num = s.num;
    let ty = s.maybe_of(num);
    let opt = s.b.written(Written::None, "o", ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let default = s.b.add_at(Term::own_ctor(s.nothing), Origin(21));
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.maybe),
        ty,
        &[],
        Some(default),
    );
    let body = s.b.lam(&[opt], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn a_catch_all_with_a_name_is_a_use_of_the_scrutinee() {
    let mut s = Setup::new();
    let opt = s.b.written(Written::None, "o", s.opt_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    // `other` is an `Opt`, owned, and used twice. Its value, the scrutinee,
    // is read once where the catch-all stands (`lang.md` 2.6).
    refused(error, CheckCode::Usage, 4, None);
    let path = run.path("other", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

/// `match o { nothing => x, just(value) => x }` on `o: Maybe(T)`: the field
/// comes in at its class at the instance (`lang.md` 1.3, rule 2), so at
/// `T = u64` it may be dropped and at `T = Heap` it may not.
#[test]
fn the_fields_of_a_branch_come_in_at_the_class_of_the_instance() {
    let dropped = |pick: fn(&Setup) -> TermId| {
        let mut s = Setup::new();
        let arg = pick(&s);
        let ty = s.maybe_of(arg);
        let opt = s.b.written(Written::None, "o", ty);
        let x = s.b.written(Written::None, "x", s.num);
        let scrutinee = var(&mut s.b, 1, 2);
        let missing = var(&mut s.b, 0, 3);
        let dropped = var(&mut s.b, 1, 4);
        let body = match_at(
            &mut s.b,
            30,
            scrutinee,
            Some(s.maybe),
            s.num,
            &[
                Case {
                    ctor: Some(s.nothing),
                    names: &[],
                    body: missing,
                },
                Case {
                    ctor: Some(s.just),
                    names: &["value"],
                    body: dropped,
                },
            ],
            None,
        );
        let body = s.b.lam(&[opt, x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        let errors = run.errors(body);
        let path = run.path("value", &[]);
        (errors, path)
    };
    let (errors, _) = dropped(|s| s.num);
    assert_eq!(errors, Vec::new());
    let (errors, path) = dropped(|s| s.heap);
    refused(only(&errors), CheckCode::Usage, 30, None);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
}

#[test]
fn a_field_that_a_branch_binds_and_drops_is_refused_at_the_match() {
    let mut s = Setup::new();
    let opt = s.b.written(Written::None, "o", s.opt_ty);
    let x = s.b.written(Written::None, "x", s.num);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let h = s.b.written(Written::None, "h", s.heap);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    // A `Box` is owned. Taking it apart is its one use; its owned field is
    // used once and its copyable field is not used (`lang.md` 2.6).
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

/// The owned field of a binding, used twice, is refused at its second use:
/// the field has the class of its type, whatever binds the value it comes
/// from (`lang.md` 1.2 and 2.6).
#[test]
fn an_owned_field_of_a_binding_used_twice_is_refused_at_the_second_use() {
    let mut s = Setup::new();
    // held = box_up(h); match held { box(f, t) => join(f, f) };
    let h = s.b.written(Written::None, "h", s.heap);
    let taken = var(&mut s.b, 0, 2);
    let value = call(&mut s.b, s.box_up, &[taken]);
    let scrutinee = var(&mut s.b, 0, 3);
    let field = var(&mut s.b, 1, 4);
    let again = var(&mut s.b, 1, 5);
    let used = call(&mut s.b, s.join, &[field, again]);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 5, None);
    let path = run.path("f", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(error.error.related, vec![(Origin(4), "first use")]);
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

/// The owned field `f` of a binding is left unused by the branch that binds
/// it, which is refused at the `match` (`lang.md` 2.6). The binding itself is
/// used once, by the `match`, and its value once.
#[test]
fn a_match_on_a_binding_that_drops_an_owned_field_is_refused_at_the_match() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 30, None);
    let path = run.path("f", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
    assert_eq!(run.let_mark(0), Some(Mark::One));
}

#[test]
fn a_tuple_taken_apart_brings_its_fields_in_at_their_classes() {
    let mut s = Setup::new();
    let a = s.b.written(Written::None, "a", s.heap);
    let b = s.b.written(Written::None, "b", s.heap);
    let held_ty = s.b.tuple_ty(&[a, b]);
    let held = s.b.written(Written::None, "held", held_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

#[test]
fn a_tuple_field_that_a_pattern_binding_drops_is_refused_at_the_binding() {
    let mut s = Setup::new();
    let a = s.b.written(Written::None, "a", s.heap);
    let b = s.b.written(Written::None, "b", s.heap);
    let held_ty = s.b.tuple_ty(&[a, b]);
    let held = s.b.written(Written::None, "held", held_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 30, None);
    let path = run.path("b", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

/// The type of a hypothesis stands under the fields and the hypotheses
/// before it (`lang.md` 2.6), and is read there, not under the hypothesis
/// itself. Here it calls `g`, a function held at `ghost`, which is closed, so
/// the call is a term (rule 6 of `lang.md` 1.3). Read one binder too deep,
/// the callee would be the field `f`, a function the program holds and does
/// not know, whose call stands in code only.
#[test]
fn the_type_of_a_hypothesis_is_read_under_the_binders_before_it() {
    // Eq = type (T: Type, left: T) { Reflexivity: Self(left, left) };
    // Coder = type { coder(f: function (y: u64) -> u64); };
    // first = function (T: Type, k: u64) -> Type { T };
    // function (o: Coder, x: u64, g: ghost function (y: u64) -> u64) -> u64 {
    //     match o { coder(f), h: Eq(first(Coder, g(x)), o, coder(f)) => x }
    // }
    let mut s = Setup::new();
    let sort = s.b.sort();
    let param = s.b.erased("T", sort);
    let under_t = s.b.var(0);
    let left = s.b.written(Written::None, "left", under_t);
    let under_left = s.b.var(1);
    let right = s.b.written(Written::None, "right", under_left);
    let eq = s.b.declare_type("Equal", &[param, left], &[right]);
    let same = s.b.var(0);
    s.b.declare_ctor(eq, "Reflexivity", &[], &[same]);
    s.b.signature
        .builtins_mut()
        .set(Known::PreludeEqual, Found::Type(eq));

    let coder = s.b.declare_type("Coder", &[], &[]);
    let coder_ty = s.b.type_con(coder);
    let y = s.b.written(Written::None, "y", s.num);
    let code_ty = s.b.pi(&[y], s.num);
    let field = s.b.written(Written::None, "f", code_ty);
    let coder_of = s.b.declare_ctor(coder, "coder", &[field], &[]);

    let sort = s.b.sort();
    let t = s.b.written(Written::None, "T", sort);
    let k = s.b.written(Written::None, "k", s.num);
    let result = s.b.sort();
    let ty = s.b.pi(&[t, k], result);
    let kept = s.b.var(1);
    let body = s.b.lam(&[t, k], kept);
    let first = s.b.define("first", ty, body);

    let o = s.b.written(Written::None, "o", coder_ty);
    let x = s.b.written(Written::None, "x", s.num);
    let g = s.b.erased("g", code_ty);
    // The type of `h` stands under `o`, `x`, `g` and `f`.
    let callee = var(&mut s.b, 1, 2);
    let given = var(&mut s.b, 2, 3);
    let called = app_at(&mut s.b, 4, callee, &[given]);
    let of = call(&mut s.b, first, &[coder_ty, called]);
    let taken = var(&mut s.b, 3, 5);
    let f = var(&mut s.b, 0, 6);
    let head = s.b.ctor(coder_of);
    let made = s.b.app(head, &[f]);
    let eq_head = s.b.type_con(eq);
    let equation = s.b.app(eq_head, &[of, taken, made]);
    let h = s.b.erased("h", equation);
    // The body stands under `h` too: `x` is index 3.
    let body = var(&mut s.b, 3, 7);
    let scrutinee = var(&mut s.b, 2, 8);
    let cases = [Case {
        ctor: Some(coder_of),
        names: &["f"],
        body,
    }];
    let term = match_at(&mut s.b, 9, scrutinee, Some(coder), s.num, &cases, None);
    let term = s.b.with_hypotheses(term, 0, &[h]);
    let body = s.b.lam(&[o, x, g], term);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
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
    let w = s.b.written(Written::None, "w", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let w = s.b.written(Written::None, "w", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let x = s.b.written(Written::Ghost, "x", s.heap);
    let i = s.b.written(Written::None, "i", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
    // one => { gone = drain_one(x, spin(i)); match gone {} }
    let lost = neutral_branch(&mut s, 1);
    // two(n) => i, one binder deeper.
    let kept = var(&mut s.b, 2, 20);
    let motive = s.num;
    let body = two_branches(&mut s, 0, lost, kept, motive);
    let body = s.b.lam(&[x, i, d], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let i = s.b.written(Written::None, "i", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let z = s.b.written(Written::None, "z", s.empty_ty);
    let e = s.b.written(Written::Ghost, "e", s.two_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let i = s.b.written(Written::None, "i", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let z = s.b.written(Written::None, "z", s.empty_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    run.info
        .erased
        .resize(lemma.index() as usize + 1, Kind::Runs);
    if let Some(slot) = run.info.erased.get_mut(lemma.index() as usize) {
        *slot = Kind::Erased;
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
    let opt = s.b.written(Written::None, "o", s.opt_ty);
    let z = s.b.written(Written::None, "z", s.empty_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
/// control stops (`lang.md` 2.6), so the owned path of a binding that such a
/// branch uses twice is refused at the second use, as it is for a parameter.
#[test]
fn a_binding_a_neutral_branch_uses_twice_is_refused_at_the_second_use() {
    // y = box_up(h); match d { one => { gone = drain(y.heap, y.heap, spin(i));
    // match gone {} }, two(n) => keep(y.heap) }
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let i = s.b.written(Written::None, "i", s.num);
    let inner = drained_twice(&mut s, 2, 0, 1);
    let taken = s.b.var(2);
    let value = call(&mut s.b, s.box_up, &[taken]);
    let ty = s.box_ty;
    let body = let_at(&mut s.b, 50, "y", ty, value, inner);
    let body = s.b.lam(&[h, d, i], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 61, None);
    let path = run.path("y", &["heap"]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(60), "first use")]);
    // The `gone` of the neutral block is the first `Let`: an `Empty`, of
    // class `ghost`, whose value may not end and so runs (`lang.md` 2.8). `y` is
    // the second, a `Box`.
    assert_eq!(run.let_mark(0), Some(Mark::One));
    assert_eq!(run.let_mark(1), Some(Mark::One));
}

/// A parameter at `linear` that a neutral branch uses twice is refused at the
/// second use, as on any path (`lang.md` 1.1).
#[test]
fn a_parameter_a_neutral_branch_uses_twice_is_refused_at_the_second_use() {
    let mut s = Setup::new();
    let y = s.b.written(Written::None, "y", s.box_ty);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let i = s.b.written(Written::None, "i", s.num);
    let body = drained_twice(&mut s, 1, 2, 0);
    let body = s.b.lam(&[y, d, i], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 61, None);
    let path = run.path("y", &["heap"]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(60), "first use")]);
}

/// In a neutral block an owned binding nothing reads is excused, as a
/// parameter is (`lang.md` 2.6), and its value still runs where it is
/// written: two of them that take the same `w` use it twice.
#[test]
fn owned_bindings_nothing_reads_in_a_neutral_block_still_run_their_values() {
    let mut s = Setup::new();
    let w = s.b.written(Written::None, "w", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let z = s.b.written(Written::None, "z", s.empty_ty);
    // one => { a = keep(w); b = keep(w); match z {} }
    let taken = var(&mut s.b, 3, 62);
    let inner_value = call(&mut s.b, s.keep, &[taken]);
    let ty = s.heap;
    let inner = neutral_block(&mut s, "b", ty, inner_value, 2);
    let taken = var(&mut s.b, 2, 61);
    let outer_value = call(&mut s.b, s.keep, &[taken]);
    let lost = let_at(&mut s.b, 63, "a", ty, outer_value, inner);
    // two(n) => keep(w), one binder deeper.
    let held = s.b.var(3);
    let kept = call(&mut s.b, s.keep, &[held]);
    let motive = s.heap;
    let body = two_branches(&mut s, 1, lost, kept, motive);
    let body = s.b.lam(&[w, d, z], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 62, None);
    let path = run.path("w", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(error.error.related, vec![(Origin(61), "first use")]);
    // `b` is the first `Let` written, `a` the second, and both are owned.
    assert_eq!(run.let_mark(0), Some(Mark::One));
    assert_eq!(run.let_mark(1), Some(Mark::One));
}

// ---- lambdas and local functions ---------------------------------------------

/// What LUS4004 shows: the variable, and the function that captures it when
/// the source wrote one.
fn captured(run: &mut Run, error: &UsageError, name: &str, by: Option<u32>) {
    assert_eq!(shows(error, "variable"), &run.path(name, &[]));
    let related: Vec<(Origin, &str)> = by
        .map(|at| (Origin(at), "the function that captures it"))
        .into_iter()
        .collect();
    assert_eq!(error.error.related, related);
    assert_eq!(error.error.notes.len(), 1);
}

/// `function (h: Heap, x: u64) { run_many(function (y) { h }, x) }`: the
/// lambda mentions `h` at runtime, and a function value holds nothing
/// (`lang.md` 2.5). The capture is the one error: it is not counted again as
/// `h` used many times.
#[test]
fn a_lambda_that_mentions_an_owned_name_outside_it_is_refused() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    let captured_h = var(&mut s.b, 2, 2);
    let y = s.b.written(Written::None, "y", s.num);
    let lambda = s.b.lam(&[y], captured_h);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.run_many, &[lambda, count]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    captured(&mut run, error, "h", None);
}

/// A copyable name is a runtime variable too: `x` has bits, and the lambda
/// would have to hold them.
#[test]
fn a_lambda_that_mentions_a_copyable_name_outside_it_is_refused() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    // f = function (y) { plus(x, y) }; keep(h)
    let y = s.b.written(Written::None, "y", s.num);
    let first = var(&mut s.b, 1, 2);
    let second = var(&mut s.b, 0, 3);
    let sum = call(&mut s.b, s.plus, &[first, second]);
    let lambda = lam_at(&mut s.b, 50, &[y], sum);
    let y = s.b.written(Written::None, "y", s.num);
    let fty = s.b.pi(&[y], s.num);
    let kept = var(&mut s.b, 2, 4);
    let rest = call(&mut s.b, s.keep, &[kept]);
    let body = let_at(&mut s.b, 5, "f", fty, lambda, rest);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    captured(&mut run, error, "x", Some(50));
}

/// Passed where it runs once, a lambda still holds nothing: the rule is on
/// the lambda, not on how often it is called.
#[test]
fn a_lambda_passed_where_it_runs_once_still_captures_nothing() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    let captured_h = var(&mut s.b, 2, 2);
    let y = s.b.written(Written::None, "y", s.num);
    let lambda = s.b.lam(&[y], captured_h);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.run_one, &[lambda, count]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::CapturesARuntimeVariable, 2, None);
}

/// A lambda may mention a variable outside it in an erased position: a `ghost`
/// capture costs nothing (`lang.md` 2.5).
#[test]
fn a_lambda_may_mention_a_name_outside_it_where_it_is_erased() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    // f = function (y) { ignore_num(x, y) }; f(x)
    let y = s.b.written(Written::None, "y", s.num);
    let ghost = var(&mut s.b, 1, 2);
    let read = var(&mut s.b, 0, 3);
    let inner = call(&mut s.b, s.ignore_num, &[ghost, read]);
    let lambda = s.b.lam(&[y], inner);
    let y = s.b.written(Written::None, "y", s.num);
    let fty = s.b.pi(&[y], s.num);
    let f = var(&mut s.b, 0, 4);
    let given = var(&mut s.b, 1, 5);
    let rest = s.b.app(f, &[given]);
    let body = let_at(&mut s.b, 6, "f", fty, lambda, rest);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// A lambda inside a lambda that mentions a name outside both is one mistake,
/// reported once, where the inner one mentions it.
#[test]
fn a_capture_through_two_lambdas_is_reported_once() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    // run_many(function (a) { run_many(function (c) { h }, a) }, x)
    let captured_h = var(&mut s.b, 3, 2);
    let c = s.b.written(Written::None, "c", s.num);
    let inner = s.b.lam(&[c], captured_h);
    let a_here = var(&mut s.b, 0, 3);
    let inner_call = call(&mut s.b, s.run_many, &[inner, a_here]);
    let a = s.b.written(Written::None, "a", s.num);
    let outer = s.b.lam(&[a], inner_call);
    let count = var(&mut s.b, 0, 4);
    let body = call(&mut s.b, s.run_many, &[outer, count]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::CapturesARuntimeVariable, 2, None);
}

/// A local function holds nothing either, and one that calls itself is
/// refused the same way: the capture is the error, not the count.
#[test]
fn a_local_function_that_mentions_a_name_outside_it_is_refused() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    // rec(y: u64) -> Heap { join(h, rec(y)); }
    let captured_h = var(&mut s.b, 3, 2);
    let itself = var(&mut s.b, 0, 3);
    let argument = var(&mut s.b, 1, 4);
    let again = s.b.app(itself, &[argument]);
    let inner = call(&mut s.b, s.join, &[captured_h, again]);
    let y = s.b.written(Written::None, "y", s.num);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    captured(&mut run, error, "h", Some(40));
}

/// A lambda bound to a name is a value like any other: it is counted once
/// where it is written, and the binding is copyable, as a function type is
/// `free` (`lang.md` 2.5). What it captures is the error.
#[test]
fn a_lambda_bound_to_a_name_is_refused_for_its_capture_alone() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    let y = s.b.written(Written::None, "y", s.num);
    let captured_h = var(&mut s.b, 2, 2);
    let lambda = s.b.lam(&[y], captured_h);
    let y = s.b.written(Written::None, "y", s.num);
    let fty = s.b.pi(&[y], s.heap);
    let f = var(&mut s.b, 0, 3);
    let a = var(&mut s.b, 1, 4);
    let first = s.b.app(f, &[a]);
    let f = var(&mut s.b, 0, 5);
    let a = var(&mut s.b, 1, 6);
    let second = s.b.app(f, &[a]);
    let rest = call(&mut s.b, s.join, &[first, second]);
    let body = let_at(&mut s.b, 7, "f", fty, lambda, rest);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    captured(&mut run, error, "h", None);
    assert_eq!(run.let_mark(0), Some(Mark::Many));
}

/// A lambda inside a local function may call that function: its name is a
/// code address, and a code address is no capture (`lang.md` 2.5).
#[test]
fn a_lambda_may_call_the_local_function_it_stands_in() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    // rec(y: u64) -> Heap { run_many(function (z) { rec(z) }, y) }
    let itself = var(&mut s.b, 1, 2);
    let z_here = var(&mut s.b, 0, 3);
    let again = s.b.app(itself, &[z_here]);
    let z = s.b.written(Written::None, "z", s.num);
    let lambda = s.b.lam(&[z], again);
    let y_here = var(&mut s.b, 1, 4);
    let inner = call(&mut s.b, s.run_many, &[lambda, y_here]);
    let y = s.b.written(Written::None, "y", s.num);
    let function = fix_at(
        &mut s.b,
        40,
        "rec",
        (FixKind::Function, Unfold::Transparent),
        &[y],
        s.heap,
        inner,
    );
    let given = var(&mut s.b, 0, 5);
    let body = s.b.app(function, &[given]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// A `loop` keeps its rule: its body runs where it is written, so it may
/// read a name outside it, and an owned one is then used many times
/// (`lang.md` 2.14).
#[test]
fn a_loop_that_reads_an_owned_name_outside_it_uses_it_many_times() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    // loop go(i = x) { keep(h) }
    let index = s.b.written(Written::None, "i", s.num);
    let captured_h = var(&mut s.b, 3, 2);
    let inner = call(&mut s.b, s.keep, &[captured_h]);
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[index],
        s.heap,
        inner,
    );
    let start = var(&mut s.b, 0, 3);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, None);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

/// A lambda in the body of a loop that mentions an owned name outside the
/// loop is one mistake: the capture, reported once, and not again as a count
/// the loop multiplies by `free` (`lang.md` 2.5, 2.14).
#[test]
fn a_capture_in_the_body_of_a_loop_is_reported_once_and_counted_once() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    // loop go(i = x) { run_many(function (y) { h }, i) }
    // In the lambda: h, x, i, go, y, so `h` is index 4.
    let captured_h = var(&mut s.b, 4, 2);
    let y = s.b.written(Written::None, "y", s.num);
    let lambda = lam_at(&mut s.b, 50, &[y], captured_h);
    let index = var(&mut s.b, 1, 3);
    let inner = call(&mut s.b, s.run_many, &[lambda, index]);
    let state = s.b.written(Written::None, "i", s.num);
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.heap,
        inner,
    );
    let start = var(&mut s.b, 0, 4);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    captured(&mut run, error, "h", Some(50));
}

/// The capture is counted as one use and no more, so a second use of the
/// owned name after the loop is still two uses.
#[test]
fn a_capture_in_the_body_of_a_loop_and_a_use_after_it_are_two_uses() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    // join(loop go(i = x) { run_many(function (y) { h }, i) }, h)
    let captured_h = var(&mut s.b, 4, 2);
    let y = s.b.written(Written::None, "y", s.num);
    let lambda = lam_at(&mut s.b, 50, &[y], captured_h);
    let index = var(&mut s.b, 1, 3);
    let inner = call(&mut s.b, s.run_many, &[lambda, index]);
    let state = s.b.written(Written::None, "i", s.num);
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.heap,
        inner,
    );
    let start = var(&mut s.b, 0, 4);
    let looped = s.b.app(go, &[start]);
    let again = var(&mut s.b, 1, 5);
    let body = call(&mut s.b, s.join, &[looped, again]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let codes: Vec<CheckCode> = errors.iter().map(|found| found.error.code).collect();
    assert_eq!(
        codes,
        vec![CheckCode::CapturesARuntimeVariable, CheckCode::Usage],
        "{errors:#?}"
    );
    let usage = errors
        .iter()
        .find(|found| found.error.code == CheckCode::Usage)
        .unwrap_or_else(|| panic!("no usage error: {errors:#?}"));
    assert_eq!(shows(usage, "count"), &Datum::Text("more than once"));
}

/// A loop inside a lambda runs where the lambda runs, so what its body reads
/// outside the lambda is a capture of the lambda, reported once
/// (`lang.md` 2.5).
#[test]
fn a_capture_through_a_loop_inside_a_lambda_is_reported_once() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    // run_many(function (a) { loop go(i = a) { keep(h) } }, x)
    // In the loop's body: h, x, a, i, go, so `h` is index 4.
    let captured_h = var(&mut s.b, 4, 2);
    let inner = call(&mut s.b, s.keep, &[captured_h]);
    let state = s.b.written(Written::None, "i", s.num);
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.heap,
        inner,
    );
    let start = var(&mut s.b, 0, 3);
    let looped = s.b.app(go, &[start]);
    let a = s.b.written(Written::None, "a", s.num);
    let lambda = lam_at(&mut s.b, 50, &[a], looped);
    let count = var(&mut s.b, 0, 4);
    let body = call(&mut s.b, s.run_many, &[lambda, count]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    captured(&mut run, error, "h", Some(50));
}

/// The state of a loop is a runtime variable like any other: a local function
/// in the loop's body may not mention it (`lang.md` 2.5).
#[test]
fn a_local_function_that_mentions_the_state_of_a_loop_is_refused() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    // loop go(i = x) { g = function (n: u64) -> u64 { i }; g(i) }
    // In `g`: x, i, go, n, g, so `i` is index 3.
    let captured_i = var(&mut s.b, 3, 2);
    let n = s.b.written(Written::None, "n", s.num);
    let function = fix_at(
        &mut s.b,
        60,
        "g",
        (FixKind::Function, Unfold::Transparent),
        &[n],
        s.num,
        captured_i,
    );
    let n = s.b.written(Written::None, "n", s.num);
    let gty = s.b.pi(&[n], s.num);
    // Under the binding: x, i, go, g.
    let g = var(&mut s.b, 0, 3);
    let index = var(&mut s.b, 2, 4);
    let rest = s.b.app(g, &[index]);
    let inner = let_at(&mut s.b, 5, "g", gty, function, rest);
    let state = s.b.written(Written::None, "i", s.num);
    let go = fix_at(
        &mut s.b,
        40,
        "go",
        (FixKind::Loop, Unfold::Transparent),
        &[state],
        s.num,
        inner,
    );
    let start = var(&mut s.b, 0, 6);
    let body = s.b.app(go, &[start]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    captured(&mut run, error, "i", Some(60));
}

/// A variable whose type is a `T: Type` counts as `linear` (`lang.md` 1.3, rule
/// 2), so it is a runtime variable, and a lambda may not mention it.
#[test]
fn a_lambda_that_mentions_a_variable_of_a_type_variable_is_refused() {
    let mut s = Setup::new();
    let sort = s.b.sort();
    let t = s.b.written(Written::None, "T", sort);
    let t_in_x = s.b.var(0);
    let x = s.b.written(Written::None, "x", t_in_x);
    let n = s.b.written(Written::None, "n", s.num);
    // f: function (y: u64) -> T = function (y) { x }; f(n)
    // In the lambda: T, x, n, y, so `x` is index 2.
    let captured_x = var(&mut s.b, 2, 2);
    let y = s.b.written(Written::None, "y", s.num);
    let lambda = lam_at(&mut s.b, 50, &[y], captured_x);
    let y = s.b.written(Written::None, "y", s.num);
    let t_in_result = s.b.var(3);
    let fty = s.b.pi(&[y], t_in_result);
    let f = var(&mut s.b, 0, 3);
    let given = var(&mut s.b, 1, 4);
    let rest = s.b.app(f, &[given]);
    let body = let_at(&mut s.b, 5, "f", fty, lambda, rest);
    let body = s.b.lam(&[t, x, n], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    captured(&mut run, error, "x", Some(50));
}

// ---- a `ghost function` as a value -----------------------------------------------

/// `external proof: function (x: u64) -> Unit;`, a `ghost function`: its result is
/// of class `ghost` (`lang.md` 2.5).
fn zero_function(s: &mut Setup) -> GlobalId {
    let x = s.b.written(Written::None, "x", s.num);
    let ty = s.b.pi(&[x], s.unit_ty);
    s.b.declare("proof", ty)
}

/// It produces no code, so it has no address to hand over as a value at
/// runtime (`lang.md` 2.2).
#[test]
fn a_zero_function_used_as_a_value_at_runtime_has_no_address() {
    let mut s = Setup::new();
    let proof = zero_function(&mut s);
    let x = s.b.written(Written::None, "x", s.num);
    let value = global_at(&mut s.b, proof, 2);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.run_many, &[value, count]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(
        error,
        CheckCode::ErasedDefinitionAtRuntime,
        2,
        Some(ErasedKind::ErasedDefinition),
    );
    assert_eq!(shows(error, "definition"), &Datum::Global(proof));
    assert_eq!(error.error.notes.len(), 1);
}

/// A call of it is nothing, and runtime code may make it when its sizes
/// allow, which is the declaration's check (`lang.md` 2.2).
#[test]
fn a_zero_function_called_at_runtime_is_no_value() {
    let mut s = Setup::new();
    let proof = zero_function(&mut s);
    let x = s.b.written(Written::None, "x", s.num);
    let head = global_at(&mut s.b, proof, 2);
    let given = var(&mut s.b, 0, 3);
    let body = s.b.app(head, &[given]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// In an erased position it is allowed as a value.
#[test]
fn a_zero_function_as_a_value_in_an_erased_position_is_allowed() {
    let mut s = Setup::new();
    let proof = zero_function(&mut s);
    let x = s.b.written(Written::None, "x", s.num);
    let value = global_at(&mut s.b, proof, 2);
    let given = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.ignore_num, &[value, given]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// A definition that may not end runs whatever its type says (`lang.md` 1.2,
/// 2.8), so it has code and an address, and is a value at runtime.
#[test]
fn a_zero_function_that_may_not_end_is_a_value_at_runtime() {
    let mut s = Setup::new();
    let proof = zero_function(&mut s);
    let x = s.b.written(Written::None, "x", s.num);
    let value = global_at(&mut s.b, proof, 2);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.run_many, &[value, count]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let at = proof.index() as usize;
    run.info.may_not_end = (0..=at).map(|index| index == at).collect();
    assert_eq!(run.errors(body), Vec::new());
}

// ---- a value with no tag -------------------------------------------------------

/// `Tag = type { a; b; }` and `V = type (t: Tag) { va(x: Heap): V(a);
/// vb(y: Heap): V(b); }`: an owned type with no size, since its fields have
/// none and the results of its constructors do not unify (`lang.md` 3.3).
struct Tagged {
    tag_ty: TermId,
    a: CtorId,
    v: TypeConId,
    va: CtorId,
    vb: CtorId,
}

fn tagged(s: &mut Setup) -> Tagged {
    let tag = s.b.declare_type("Tag", &[], &[]);
    let tag_ty = s.b.type_con(tag);
    let a = s.b.declare_ctor(tag, "a", &[], &[]);
    let b = s.b.declare_ctor(tag, "b", &[], &[]);
    let index = s.b.written(Written::Ghost, "t", tag_ty);
    let v = s.b.declare_type("V", &[], &[index]);
    let x = s.b.written(Written::None, "x", s.heap);
    let at_a = s.b.ctor(a);
    let va = s.b.declare_ctor(v, "va", &[x], &[at_a]);
    let y = s.b.written(Written::None, "y", s.heap);
    let at_b = s.b.ctor(b);
    let vb = s.b.declare_ctor(v, "vb", &[y], &[at_b]);
    Tagged {
        tag_ty,
        a,
        v,
        va,
        vb,
    }
}

/// `function (t: ghost Tag, v: V(t)) { match v { va(x) { keep(x) } vb(y) {
/// keep(y) } } }`: `v` is owned and runs, but its type has no size, so there
/// is no tag to tell `va` from `vb` (`lang.md` 1.3 rule 5). The value is not
/// erased, so this is no reason for the definition to be.
#[test]
fn a_runtime_match_on_an_owned_value_with_no_tag_is_refused() {
    let mut s = Setup::new();
    let tagged = tagged(&mut s);
    let t = s.b.written(Written::Ghost, "t", tagged.tag_ty);
    let former = s.b.type_con(tagged.v);
    let t_here = s.b.var(0);
    let v_ty = s.b.app(former, &[t_here]);
    let v = s.b.written(Written::None, "v", v_ty);
    let scrutinee = var(&mut s.b, 0, 3);
    let x_here = var(&mut s.b, 0, 4);
    let left = call(&mut s.b, s.keep, &[x_here]);
    let y_here = var(&mut s.b, 0, 5);
    let right = call(&mut s.b, s.keep, &[y_here]);
    let body = match_at(
        &mut s.b,
        35,
        scrutinee,
        Some(tagged.v),
        s.heap,
        &[
            Case {
                ctor: Some(tagged.va),
                names: &["x"],
                body: left,
            },
            Case {
                ctor: Some(tagged.vb),
                names: &["y"],
                body: right,
            },
        ],
        None,
    );
    let body = s.b.lam(&[t, v], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::RuntimeMatchOnErased, 35, None);
    let path = run.path("v", &[]);
    assert_eq!(shows(error, "value"), &path);
    assert_eq!(shows(error, "class"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "type"), &Datum::TypeCon(tagged.v));
    assert_eq!(error.error.notes.len(), 1);
}

/// Where its index leaves one constructor, the same value is taken apart with
/// nothing to look at, and that is allowed (`lang.md` 1.3 rule 5).
#[test]
fn a_runtime_match_on_an_owned_value_with_no_tag_and_one_constructor_is_allowed() {
    let mut s = Setup::new();
    let tagged = tagged(&mut s);
    let former = s.b.type_con(tagged.v);
    let at_a = s.b.ctor(tagged.a);
    let v_ty = s.b.app(former, &[at_a]);
    let v = s.b.written(Written::None, "v", v_ty);
    let scrutinee = var(&mut s.b, 0, 3);
    let x_here = var(&mut s.b, 0, 4);
    let left = call(&mut s.b, s.keep, &[x_here]);
    let body = match_at(
        &mut s.b,
        35,
        scrutinee,
        Some(tagged.v),
        s.heap,
        &[Case {
            ctor: Some(tagged.va),
            names: &["x"],
            body: left,
        }],
        None,
    );
    let body = s.b.lam(&[v], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// A type with a size has a tag: `Opt`'s two constructors have the same
/// result type, so a runtime `match` on it with both is a test.
#[test]
fn a_runtime_match_on_an_owned_value_with_a_tag_is_allowed() {
    let mut s = Setup::new();
    let o = s.b.written(Written::None, "o", s.opt_ty);
    let h = s.b.written(Written::None, "h", s.heap);
    // match o { none { keep(h) } some(value) { join(value, h) } }
    let scrutinee = var(&mut s.b, 1, 3);
    let h_here = var(&mut s.b, 0, 4);
    let none_body = call(&mut s.b, s.keep, &[h_here]);
    let value = var(&mut s.b, 0, 5);
    let h_here = var(&mut s.b, 1, 6);
    let some_body = call(&mut s.b, s.join, &[value, h_here]);
    let body = match_at(
        &mut s.b,
        35,
        scrutinee,
        Some(s.opt),
        s.heap,
        &[
            Case {
                ctor: Some(s.none),
                names: &[],
                body: none_body,
            },
            Case {
                ctor: Some(s.some),
                names: &["value"],
                body: some_body,
            },
        ],
        None,
    );
    let body = s.b.lam(&[o, h], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

// ---- tuples ------------------------------------------------------------------

#[test]
fn a_tuple_counts_each_field_at_its_own_class() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let x = s.b.written(Written::None, "x", s.num);
    let first = s.b.written(Written::None, "a", s.heap);
    let second = s.b.written(Written::None, "b", s.num);
    let ty = s.b.tuple_ty(&[first, second]);
    let taken = var(&mut s.b, 1, 2);
    let count = var(&mut s.b, 0, 3);
    let body = s.b.tuple(ty, &[taken, count]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// `(T = X, value = h)` at the type `(T: Type, value: T)`: the field
/// `value` has the class of the `X` the tuple gives it (`lang.md` 1.3,
/// rule 2), so `h` is used once at `X = Heap` and not at all at `X = Unit`.
#[test]
fn a_tuple_field_counts_at_the_class_the_earlier_fields_give_it() {
    let tupled = |pick: fn(&Setup) -> TermId| {
        let mut s = Setup::new();
        let ty = s.heap_at(10);
        let h = s.b.written(Written::None, "h", ty);
        let sort = s.b.sort();
        let t = s.b.written(Written::None, "T", sort);
        let t_in_value = s.b.var(0);
        let value = s.b.written(Written::None, "value", t_in_value);
        let tuple_ty = s.b.tuple_ty(&[t, value]);
        let given = pick(&s);
        let taken = var(&mut s.b, 0, 2);
        let body = s.b.tuple(tuple_ty, &[given, taken]);
        let body = s.b.lam(&[h], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        run.errors(body)
    };
    assert_eq!(tupled(|s| s.heap), Vec::new());
    let errors = tupled(|s| s.unit_ty);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
}

/// The tuple a function ends in is its result, which leaves the function
/// (`lang.md` 1.2): `function (v: linear u64, x: u64) -> (out: u64, two: u64) {
/// y: u64 = x; (out = v, two = y) }` uses `v` once, as `-> u64 { v }` does.
#[test]
fn a_field_of_the_result_tuple_counts_once_whatever_its_class() {
    let mut s = Setup::new();
    let v = s.b.written(Written::Once, "v", s.num);
    let x = s.b.written(Written::None, "x", s.num);
    let out = s.b.written(Written::None, "out", s.num);
    let two = s.b.written(Written::None, "two", s.num);
    let ty = s.b.tuple_ty(&[out, two]);
    let given = var(&mut s.b, 2, 2);
    let copied = var(&mut s.b, 0, 3);
    let tuple = s.b.tuple(ty, &[given, copied]);
    let value = var(&mut s.b, 0, 4);
    let body = let_at(&mut s.b, 5, "y", s.num, value, tuple);
    let body = s.b.lam(&[v, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// A value built inside the result holds its fields at their classes
/// (`lang.md` 1.2): in `function (v: linear u64) -> (pair: (a: u64)) { (pair =
/// (a = v)) }` the field `a` copies `v`.
#[test]
fn a_tuple_inside_the_result_counts_its_fields_at_their_classes() {
    let mut s = Setup::new();
    let v = s.b.written(Written::Once, "v", s.num);
    let a = s.b.written(Written::None, "a", s.num);
    let inner_ty = s.b.tuple_ty(&[a]);
    let pair = s.b.written(Written::None, "pair", inner_ty);
    let outer_ty = s.b.tuple_ty(&[pair]);
    let given = var(&mut s.b, 0, 2);
    let inner = s.b.tuple(inner_ty, &[given]);
    let body = s.b.tuple(outer_ty, &[inner]);
    let body = s.b.lam(&[v], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, None);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

#[test]
fn an_owned_name_in_an_erased_field_of_a_tuple_is_not_used() {
    let mut s = Setup::new();
    let ty = s.heap_at(10);
    let h = s.b.written(Written::None, "h", ty);
    let x = s.b.written(Written::None, "x", s.num);
    let first = s.b.written(Written::Ghost, "a", s.heap);
    let second = s.b.written(Written::None, "b", s.num);
    let tuple_ty = s.b.tuple_ty(&[first, second]);
    let taken = var(&mut s.b, 1, 2);
    let count = var(&mut s.b, 0, 3);
    let body = s.b.tuple(tuple_ty, &[taken, count]);
    let body = s.b.lam(&[h, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
}

// ---- the erased kinds --------------------------------------------------------

#[test]
fn a_runtime_match_on_an_erased_value_of_two_constructors_is_the_first_kind() {
    let mut s = Setup::new();
    let d = s.b.written(Written::Ghost, "d", s.two_ty);
    let x = s.b.written(Written::None, "x", s.num);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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

/// A tuple type has one constructor, so a runtime `match` on an erased tuple
/// is allowed: it binds the fields as ghosts, whatever their class, and reads
/// nothing (rule 5 of `lang.md` 1.3). A runtime use of a field is then the
/// use of a ghost at runtime.
#[test]
fn a_runtime_match_on_an_erased_tuple_binds_its_fields_as_ghosts() {
    let matched = |use_field: bool| {
        let mut s = Setup::new();
        let first = s.b.written(Written::None, "a", s.heap);
        let second = s.b.written(Written::None, "b", s.num);
        let held_ty = s.b.tuple_ty(&[first, second]);
        let held = s.b.written(Written::Ghost, "t", held_ty);
        let x = s.b.written(Written::None, "x", s.num);
        let scrutinee = var(&mut s.b, 1, 2);
        // The branch stands under both fields: `b` is index 0 and `x` index 2.
        let body = match use_field {
            true => var(&mut s.b, 0, 4),
            false => var(&mut s.b, 2, 3),
        };
        let body = match_at(
            &mut s.b,
            30,
            scrutinee,
            None,
            s.num,
            &[Case {
                ctor: None,
                names: &["a", "b"],
                body,
            }],
            None,
        );
        let body = s.b.lam(&[held, x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        let errors = run.errors(body);
        let path = run.path("b", &[]);
        (errors, path)
    };
    let (errors, _) = matched(false);
    assert_eq!(errors, Vec::new());
    let (errors, path) = matched(true);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 4, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "path"), &path);
}

#[test]
fn a_runtime_match_on_an_erased_subsingleton_is_allowed() {
    let mut s = Setup::new();
    let d = s.b.written(Written::Ghost, "d", s.unit_ty);
    let x = s.b.written(Written::None, "x", s.num);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// A runtime `match` on a runtime value is a use of it, whatever its
/// constructors (`lang.md` 2.6): rule 5 of `lang.md` 1.3 is about an erased
/// value only. `Tok = linear type { tok; }` has one constructor and no runtime
/// field, and `match t { .tok { x } }` uses `t` once.
#[test]
fn a_runtime_match_on_an_owned_value_of_one_empty_constructor_uses_it() {
    let matched = |twice: bool| {
        let mut s = Setup::new();
        let tok = s.b.declare_type_of("Tok", &[], &[], Some(Class::One));
        let tok_ty = s.b.type_con(tok);
        let tok_of = s.b.declare_ctor(tok, "tok", &[], &[]);
        let t = s.b.written(Written::None, "t", tok_ty);
        let x = s.b.written(Written::None, "x", s.num);
        let scrutinee = var(&mut s.b, 1, 2);
        let inner_body = var(&mut s.b, 0, 3);
        let body = match twice {
            true => {
                let inner = var(&mut s.b, 1, 4);
                match_at(
                    &mut s.b,
                    31,
                    inner,
                    Some(tok),
                    s.num,
                    &[Case {
                        ctor: Some(tok_of),
                        names: &[],
                        body: inner_body,
                    }],
                    None,
                )
            }
            false => inner_body,
        };
        let body = match_at(
            &mut s.b,
            30,
            scrutinee,
            Some(tok),
            s.num,
            &[Case {
                ctor: Some(tok_of),
                names: &[],
                body,
            }],
            None,
        );
        let body = s.b.lam(&[t, x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        let errors = run.errors(body);
        let path = run.path("t", &[]);
        (errors, path)
    };
    let (errors, _) = matched(false);
    assert_eq!(errors, Vec::new());
    let (errors, path) = matched(true);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 4, None);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

/// `function (y: ghost Box, x: u64) -> u64 { match y { box(heap, tag) => x } }`:
/// one constructor fits, so the `match` binds `heap` and `tag` as ghosts
/// though a `Heap` is of class `linear` and a `u64` of class `free` (rule 5 of
/// `lang.md` 1.3). An owned field bound as a ghost owes nothing, and a
/// runtime use of `tag` is the use of a ghost at runtime.
#[test]
fn a_runtime_match_on_an_erased_record_binds_its_fields_as_ghosts() {
    let matched = |use_field: bool| {
        let mut s = Setup::new();
        let y = s.b.written(Written::Ghost, "y", s.box_ty);
        let x = s.b.written(Written::None, "x", s.num);
        let scrutinee = var(&mut s.b, 1, 2);
        // The branch stands under both fields: `tag` is index 0 and `x`
        // index 2.
        let body = match use_field {
            true => var(&mut s.b, 0, 4),
            false => var(&mut s.b, 2, 3),
        };
        let body = match_at(
            &mut s.b,
            30,
            scrutinee,
            Some(s.boxed),
            s.num,
            &[Case {
                ctor: Some(s.box_of),
                names: &["heap", "tag"],
                body,
            }],
            None,
        );
        let body = s.b.lam(&[y, x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        let errors = run.errors(body);
        let path = run.path("tag", &[]);
        (errors, path)
    };
    let (errors, _) = matched(false);
    assert_eq!(errors, Vec::new());
    let (errors, path) = matched(true);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 4, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "path"), &path);
}

/// A catch-all stands for at least two constructors (`lang.md` 2.6), so a
/// runtime `match` on an erased value with one is outside rule 5 of
/// `lang.md` 1.3.
#[test]
fn a_runtime_match_on_an_erased_value_with_a_catch_all_is_the_first_kind() {
    let mut s = Setup::new();
    let d = s.b.written(Written::Ghost, "d", s.two_ty);
    let x = s.b.written(Written::None, "x", s.num);
    let scrutinee = var(&mut s.b, 1, 2);
    let left = var(&mut s.b, 0, 3);
    let rest = var(&mut s.b, 0, 4);
    let body = match_at(
        &mut s.b,
        30,
        scrutinee,
        Some(s.two),
        s.num,
        &[Case {
            ctor: Some(s.one_of),
            names: &[],
            body: left,
        }],
        Some(rest),
    );
    let body = s.b.lam(&[d, x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(
        only(&errors),
        CheckCode::RuntimeMatchOnErased,
        30,
        Some(ErasedKind::MatchOnErased),
    );
}

#[test]
fn a_runtime_mention_of_an_erased_definition_is_the_second_kind() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    let head = global_at(&mut s.b, s.lemma, 2);
    let count = var(&mut s.b, 0, 3);
    let body = s.b.app(head, &[count]);
    let body = s.b.lam(&[x], body);
    let lemma = s.lemma;
    let region = Region::new();
    let mut run = Run::of(&region, s);
    run.info
        .erased
        .resize(lemma.index() as usize + 1, Kind::Runs);
    if let Some(slot) = run.info.erased.get_mut(lemma.index() as usize) {
        *slot = Kind::Erased;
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
    let shadow = s.b.written(Written::Ghost, "h", s.heap);
    let taken = var(&mut s.b, 0, 2);
    let body = call(&mut s.b, s.keep, &[taken]);
    let body = s.b.lam(&[shadow], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let state = s.b.written(Written::None, "i", s.num);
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
    let x = s.b.written(Written::None, "x", s.num);
    let first = s.b.var(0);
    let spun = unbounded_loop(&mut s, 40, first);
    let count = var(&mut s.b, 0, 3);
    let body = call(&mut s.b, s.ignore_num, &[spun, count]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(
        only(&errors),
        CheckCode::MayNotEndInErasedPosition,
        40,
        None,
    );
}

/// `gone: Empty = drain_one(h, n)`: `Empty` is of class `ghost`, so the binding
/// is erased and its value counts nothing, unless the value may not end,
/// which runs where it is written whatever its class (`lang.md` 2.8). Then
/// the `h` it takes is used.
#[test]
fn a_binding_of_class_zero_runs_its_value_only_when_it_may_not_end() {
    let drained = |spins: bool| {
        let mut s = Setup::new();
        let ty = s.heap_at(10);
        let h = s.b.written(Written::None, "h", ty);
        let x = s.b.written(Written::None, "x", s.num);
        let first = s.b.var(0);
        let fuel = match spins {
            true => unbounded_loop(&mut s, 40, first),
            false => first,
        };
        let taken = var(&mut s.b, 1, 2);
        let value = call(&mut s.b, s.drain_one, &[taken, fuel]);
        // The rest of the block stands under the binding, so `x` is index 1.
        let rest = var(&mut s.b, 1, 3);
        let ty = s.empty_ty;
        let body = let_at(&mut s.b, 50, "gone", ty, value, rest);
        let body = s.b.lam(&[h, x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        let errors = run.errors(body);
        (errors, run.let_mark(0))
    };
    let (errors, mark) = drained(true);
    assert_eq!(errors, Vec::new());
    assert_eq!(mark, Some(Mark::One));
    let (errors, mark) = drained(false);
    refused(only(&errors), CheckCode::Usage, 10, None);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
    assert_eq!(mark, Some(Mark::Erased));
}

/// A binding written `ghost` whose value may not end runs (`lang.md` 2.8), and
/// the owned value it returns is dropped, which is refused at the binding
/// (`lang.md` 2.7): `lost: ghost Heap = { n: u64 = spin(x); keep(h) }; x`. The
/// same binding at a copyable type drops nothing.
#[test]
fn a_binding_written_zero_whose_value_may_not_end_drops_an_owned_value() {
    let lost = |owned: bool| {
        let mut s = Setup::new();
        let h = s.b.written(Written::None, "h", s.heap);
        let x = s.b.written(Written::None, "x", s.num);
        let first = s.b.var(0);
        let spun = unbounded_loop(&mut s, 40, first);
        // Under `n`, `x` is index 1 and `h` index 2.
        let taken = var(&mut s.b, 2, 2);
        let value = match owned {
            true => call(&mut s.b, s.keep, &[taken]),
            false => call(&mut s.b, s.spend, &[taken]),
        };
        let value = let_at(&mut s.b, 41, "n", s.num, spun, value);
        let rest = var(&mut s.b, 1, 3);
        let name = s.b.name("lost");
        let ty = match owned {
            true => s.heap,
            false => s.num,
        };
        let id = s.b.store.add_let(LetData {
            name,
            ty,
            written: Written::Ghost,
            value,
            body: rest,
        });
        let body = s.b.add_at(Term::Let(id), Origin(50));
        let body = s.b.lam(&[h, x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        let errors = run.errors(body);
        let path = run.path("lost", &[]);
        // `n` is the first `Let` written and `lost` the second.
        (errors, path, run.let_mark(1))
    };
    let (errors, path, mark) = lost(true);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 50, None);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
    assert_eq!(mark, Some(Mark::One));
    let (errors, _, mark) = lost(false);
    assert_eq!(errors, Vec::new());
    assert_eq!(mark, Some(Mark::One));
}

// ---- loops -------------------------------------------------------------------

#[test]
fn the_state_of_a_loop_of_counters_comes_out_copyable() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
    // loop go(i = x) { match d { one => i, two(n) => go(plus(i, i)) } }
    let index = s.b.written(Written::None, "i", s.num);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.loop_marks(fix), vec![Mark::Many]);
}

#[test]
fn a_loop_that_threads_an_owned_value_comes_out_owned() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
    // loop go(s = h) { match d { one => s, two(n) => go(keep(s)) } }
    let state = s.b.written(Written::None, "s", s.heap);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.loop_marks(fix), vec![Mark::One]);
}

#[test]
fn a_loop_that_drops_an_owned_state_on_an_exit_names_the_exit() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let x = s.b.written(Written::None, "x", s.num);
    // loop go(s = h) { match d { one => x, two(n) => go(s) } }
    let state = s.b.written(Written::None, "s", s.heap);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
/// first values. `held` is what is written on the type of `h`.
fn serve(s: &mut Setup, world: u32, held: u32) -> TermId {
    serve_written(s, world, held, Written::None)
}

/// The same, with `h` written as the test says.
fn serve_written(s: &mut Setup, world: u32, held: u32, written: Written) -> TermId {
    let first = s.b.written(Written::None, "w", s.heap);
    let second = s.b.written(written, "h", s.heap);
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
fn a_state_that_is_only_passed_on_is_counted_at_the_class_of_its_type() {
    let mut s = Setup::new();
    let w = s.b.written(Written::None, "w", s.heap);
    let h = s.b.written(Written::None, "h", s.heap);
    let body = serve(&mut s, 1, 0);
    let body = s.b.lam(&[w, h], body);
    let fix = Builder::fix_id(0);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    assert_eq!(errors, Vec::new());
    // Both states are `Heap`s, so both are `linear`: each first value is used
    // once, and each state is passed on once on the way around
    // (`lang.md` 2.14).
    assert_eq!(run.loop_marks(fix), vec![Mark::One, Mark::One]);
}

#[test]
fn an_owned_first_value_used_before_the_loop_is_used_twice() {
    let mut s = Setup::new();
    let w = s.b.written(Written::None, "w", s.heap);
    let h = s.b.written(Written::None, "h", s.heap);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    // `h` is used by `keep` and again as the first value of the owned state
    // `h` of the loop.
    let error = only(&errors);
    let path = run.path("h", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(run.loop_marks(fix), vec![Mark::One, Mark::One]);
}

/// `loop go(i: T = x) { go(i) }` under `function (T: c Type, x: T)`: the
/// state has the class the sort of `T` says (`lang.md` 1.3, rule 2), and
/// bare `Type` counts as `linear`.
#[test]
fn a_state_whose_type_is_a_variable_has_the_class_of_its_sort() {
    let state_of = |class: SortClass| {
        let mut s = Setup::new();
        let sort = s.b.sort_of(class);
        let t = s.b.written(Written::None, "T", sort);
        let t_in_x = s.b.var(0);
        let x = s.b.written(Written::None, "x", t_in_x);
        // The state stands under [T, x]: `T` is index 1.
        let t_in_i = s.b.var(1);
        let state = s.b.written(Written::None, "i", t_in_i);
        let itself = s.b.var(0);
        let carried = s.b.var(1);
        let again = s.b.app(itself, &[carried]);
        let t_in_result = s.b.var(2);
        let go = fix_at(
            &mut s.b,
            40,
            "go",
            (FixKind::Loop, Unfold::Opaque),
            &[state],
            t_in_result,
            again,
        );
        let start = var(&mut s.b, 0, 5);
        let body = s.b.app(go, &[start]);
        let body = s.b.lam(&[t, x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        let errors = run.errors(body);
        (errors, run.loop_marks(Builder::fix_id(0)))
    };
    assert_eq!(state_of(SortClass::Any), (Vec::new(), vec![Mark::One]));
    assert_eq!(state_of(SortClass::One), (Vec::new(), vec![Mark::One]));
    assert_eq!(state_of(SortClass::Many), (Vec::new(), vec![Mark::Many]));
}

#[test]
fn a_literal_counts_nothing() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    let seven = s.b.u64_lit(7);
    let count = var(&mut s.b, 0, 2);
    let body = call(&mut s.b, s.plus, &[seven, count]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// A state written `ghost` counts nothing, and neither does its first value: an
/// owned `h` given to it is not used (`lang.md` 1.2).
#[test]
fn a_state_written_zero_counts_nothing_of_its_first_value() {
    let mut s = Setup::new();
    let w = s.b.written(Written::None, "w", s.heap);
    let ty = s.heap_at(10);
    let h = s.b.written(Written::None, "h", ty);
    let body = serve_written(&mut s, 1, 0, Written::Ghost);
    let body = s.b.lam(&[w, h], body);
    let fix = Builder::fix_id(0);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    refused(only(&errors), CheckCode::Usage, 10, None);
    let path = run.path("h", &[]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(only(&errors), "count"), &Datum::Text("0 times"));
    assert_eq!(run.loop_marks(fix), vec![Mark::One, Mark::Erased]);
}

/// The result type of a loop is an erased position, read once for what may
/// not end, and what it finds reaches a reader once.
#[test]
fn a_loop_reports_what_may_not_end_in_its_result_once() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
    // The result type of the loop holds an `unbounded` loop of its own.
    let first = s.b.var(1);
    let spun = unbounded_loop(&mut s, 41, first);
    let head = s.b.global(s.wrap);
    let result = s.b.app(head, &[spun]);
    let index = s.b.written(Written::None, "i", s.num);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let h = s.b.written(Written::None, "h", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
    // y = loop go(s = h) { match d { one => s, two(n) => go(s) } }; join(y, h)
    let state = s.b.written(Written::None, "s", s.heap);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
/// stays `linear` with the error of that path. The body runs many times and
/// uses `h`, which is an error of its own, and both are reported.
#[test]
fn an_owned_state_dropped_on_the_way_around_keeps_its_error_beside_the_one_on_its_value() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let state = s.b.written(Written::None, "s", s.heap);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
/// `s` is a `Heap`, read on the way out only, so it is refused on the way
/// around. Its first value `y` is used once, and so is the `h` in the value
/// of `y`. `spare` is used in the body of the loop, which runs many times.
#[test]
fn an_owned_state_whose_first_value_is_a_binding_uses_the_binding_once() {
    let mut s = Setup::new();
    let h = s.b.written(Written::None, "h", s.heap);
    let spare = s.b.written(Written::None, "spare", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
    let state = s.b.written(Written::None, "s", s.heap);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    assert_eq!(errors.len(), 2, "{errors:#?}");
    let state_path = run.path("s", &[]);
    let spare_path = run.path("spare", &[]);
    let of = |path: &Datum| {
        errors
            .iter()
            .find(|error| shows(error, "path") == path)
            .unwrap_or_else(|| panic!("no error on {path:?}: {errors:#?}"))
    };
    refused(of(&state_path), CheckCode::Usage, 22, None);
    assert_eq!(shows(of(&state_path), "count"), &Datum::Text("0 times"));
    // One branch uses `spare` and the other does not, which is the error of
    // `lang.md` 1.1 whatever else the loop does.
    assert_eq!(of(&spare_path).error.code, CheckCode::Usage);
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
    let first = s.b.written(Written::None, "a", ty);
    let second = s.b.written(Written::None, "b", ty);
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
/// `a`. Both are `u64`s, so both are `free` and neither has to be used on
/// every path (`lang.md` 1.1).
#[test]
fn two_copyable_states_that_pass_values_to_each_other_are_both_many() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    let start = s.b.written(Written::None, "start", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.loop_marks(fix), vec![Mark::Many, Mark::Many]);
}

/// The same loop with `x` written `linear`: `b` is a `u64`, of class `free`, so its
/// first value `x` stands where it may be copied and is used more than once
/// (`lang.md` 1.2). The states themselves stay `free`.
#[test]
fn a_value_written_one_given_to_a_copyable_state_is_used_more_than_once() {
    let mut s = Setup::new();
    let x = s.b.written(Written::Once, "x", s.num);
    let start = s.b.written(Written::None, "start", s.num);
    let d = s.b.written(Written::None, "d", s.two_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    let path = run.path("x", &[]);
    assert_eq!(shows(error, "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::One));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(run.loop_marks(fix), vec![Mark::Many, Mark::Many]);
}

/// `a` is read on the way out only and gets `b` on the way around, and `b`
/// is used once on every path. Both are `Heap`s, so `a` is refused on the
/// way around, and `start`, which the body gives on every way around, is
/// used more than once: the body of a loop runs many times.
#[test]
fn owned_states_are_refused_where_they_are_not_used() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.heap);
    let start = s.b.written(Written::None, "start", s.heap);
    let d = s.b.written(Written::None, "d", s.two_ty);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    assert_eq!(errors.len(), 2, "{errors:#?}");
    let a_path = run.path("a", &[]);
    let start_path = run.path("start", &[]);
    let of = |path: &Datum| {
        errors
            .iter()
            .find(|error| shows(error, "path") == path)
            .unwrap_or_else(|| panic!("no error on {path:?}: {errors:#?}"))
    };
    refused(of(&a_path), CheckCode::Usage, 22, None);
    assert_eq!(shows(of(&a_path), "count"), &Datum::Text("0 times"));
    assert_eq!(
        shows(of(&start_path), "count"),
        &Datum::Text("more than once")
    );
    assert_eq!(run.loop_marks(fix), vec![Mark::One, Mark::One]);
}

/// `loop go(i, j) { go(i, j) }`, applied to `firsts`.
fn two_state_loop(s: &mut Setup, firsts: &[TermId]) -> TermId {
    let first = s.b.written(Written::None, "i", s.num);
    let second = s.b.written(Written::None, "j", s.num);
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
    let x = s.b.written(Written::None, "x", s.num);
    let one = s.b.var(0);
    let two = s.b.var(0);
    let three = s.b.var(0);
    let body = two_state_loop(&mut s, &[one, two, three]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body),
        Err(CoreError::Arity)
    );
}

#[test]
fn a_loop_applied_to_too_few_first_values_is_an_arity_error() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    let one = s.b.var(0);
    let body = two_state_loop(&mut s, &[one]);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body),
        Err(CoreError::Arity)
    );
}

#[test]
fn a_call_of_the_name_of_a_loop_with_too_many_arguments_is_an_arity_error() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    // loop go(i) { go(i, i) }
    let state = s.b.written(Written::None, "i", s.num);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
        let x = s.b.written(Written::None, "x", s.num);
        let mut body = s.b.var(0);
        let value = s.b.var(0);
        for _ in 0..MAX_DEPTH.saturating_add(20) {
            body = let_at(&mut s.b, 0, "step", s.num, value, body);
        }
        let body = s.b.lam(&[x], body);
        let region = Region::new();
        let mut run = Run::of(&region, s);
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body).err()
    });
    assert_eq!(answer, Some(CoreError::TooDeep));
}

#[test]
fn a_projection_on_something_that_is_no_path_is_an_error_and_not_a_crash() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    let head = s.b.ctor(s.box_of);
    let taken = s.b.var(0);
    let count = s.b.var(0);
    let _ = taken;
    let built = s.b.app(head, &[count, count]);
    let body = proj_at(&mut s.b, 2, built, 1, "tag");
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(
        check_body(&mut run.cx, &mut run.levels, &mut run.info, body),
        Err(CoreError::Malformed)
    );
}

#[test]
fn a_let_id_the_pass_never_met_has_no_class() {
    let mut s = Setup::new();
    let x = s.b.written(Written::None, "x", s.num);
    let body = s.b.var(0);
    let body = s.b.lam(&[x], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
    assert_eq!(run.let_mark(0), None);
    assert_eq!(run.info.let_marks, Vec::<Mark>::new());
}

/// An empty `match` is a refutation: it looks at nothing, so rule 5 of
/// `lang.md` 1.3 lets it stand on an erased value of any type. This is `nth`
/// of the prelude, which refutes an erased `NaturalLess(index, zero)`.
#[test]
fn a_runtime_match_with_no_branch_on_an_erased_value_is_allowed() {
    let mut s = Setup::new();
    let d = s.b.written(Written::Ghost, "d", s.two_ty);
    let scrutinee = var(&mut s.b, 0, 2);
    let body = match_at(&mut s.b, 30, scrutinee, Some(s.two), s.num, &[], None);
    let body = s.b.lam(&[d], body);
    let region = Region::new();
    let mut run = Run::of(&region, s);
    assert_eq!(run.errors(body), Vec::new());
}

/// `Rec = type { mk(free tag: u64, spec: u64); };`, a record with one runtime
/// field and one erased one, and a binder `free r: Rec` over it.
fn record_with_an_erased_field(s: &mut Setup) -> Binder {
    let num = s.num;
    let tag = s.b.written(Written::None, "tag", num);
    let num = s.num;
    let spec = s.b.written(Written::Ghost, "spec", num);
    let id = s.b.declare_type("Rec", &[], &[]);
    s.b.declare_ctor(id, "mk", &[tag, spec], &[]);
    let ty = s.b.add_at(Term::own_type_con(id), Origin(10));
    s.b.written(Written::None, "r", ty)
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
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
    let region = Region::new();
    let mut run = Run::of(&region, s);
    let errors = run.errors(body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 20, Some(ErasedKind::ErasedPath));
    let path = run.path("r", &["spec"]);
    assert_eq!(shows(only(&errors), "path"), &path);
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Erased));
    assert_eq!(shows(error, "count"), &Datum::Text("once"));
}

// ---- cells of locals ---------------------------------------------------------

/// The memory fixture of `lus_core::testing`, with `Unit`, the type of a
/// write.
fn cells() -> Memory {
    let mut m = Memory::new();
    // `Unit` is declared `free type`, as the prelude declares it: a write is the
    // value of a binding of it, which runs.
    let unit = m.b.declare_type_of("Unit", &[], &[], Some(Class::Many));
    let _ = m.b.declare_ctor(unit, "unit", &[], &[]);
    m.b.signature
        .builtins_mut()
        .set(Known::PreludeUnit, Found::Type(unit));
    m
}

/// What the pass refuses in one body of the memory fixture.
fn cell_errors(mut m: Memory, body: TermId) -> Vec<UsageError> {
    let mut levels = m.b.level_graph();
    let region = Region::new();
    let mut cx = m.b.take_cx(&region);
    let mut info = CheckInfo::default();
    match check_body(&mut cx, &mut levels, &mut info, body) {
        Ok(errors) => errors,
        Err(error) => panic!("the core said: {error}"),
    }
}

#[test]
fn the_term_written_in_a_const_counts_nothing() {
    let mut m = cells();
    // function (h: Heap) { const h, computed to h }
    let h = m.b.binder(Mark::Many, "h", m.heap_ty);
    let written = var(&mut m.b, 0, 11);
    let value = var(&mut m.b, 0, 12);
    let body = m.b.const_of(written, value);
    let body = m.b.lam(&[h], body);
    assert_eq!(cell_errors(m, body), Vec::new());
}

#[test]
fn an_element_repeated_is_used_many_times() {
    let mut m = cells();
    // function (h: Heap) { [h; 2] }
    let h = m.b.binder(Mark::Many, "h", m.heap_ty);
    let item = var(&mut m.b, 0, 12);
    let two = m.b.nat_lit(2);
    let body = m.b.repeat(m.heap_ty, item, two);
    let body = m.b.lam(&[h], body);
    let errors = cell_errors(m, body);
    let error = only(&errors);
    assert_eq!(error.error.code, CheckCode::Usage);
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
}

#[test]
fn a_list_uses_each_element_once() {
    let mut m = cells();
    // function (h: Heap, g: Heap) { [h, g] }
    let h = m.b.binder(Mark::Many, "h", m.heap_ty);
    let g = m.b.binder(Mark::Many, "g", m.heap_ty);
    let first = var(&mut m.b, 1, 12);
    let second = var(&mut m.b, 0, 13);
    let body = m.b.list(m.heap_ty, &[first, second]);
    let body = m.b.lam(&[h, g], body);
    assert_eq!(cell_errors(m, body), Vec::new());
}

// ---- the fourth class ----------------------------------------------------------

/// What the pass refuses in a definition of the type `ty` whose body is
/// `body`, and the tables it wrote. The builder keeps its names.
fn defined(t: &mut Tokens, ty: TermId, body: TermId) -> (Vec<UsageError>, CheckInfo) {
    let id = t.b.define("subject", ty, body);
    let mut levels = t.b.level_graph();
    let region = Region::new();
    let mut cx = t.b.take_cx(&region);
    let mut info = CheckInfo::default();
    match check_global(&mut cx, &mut levels, &mut info, id) {
        Ok(errors) => (errors, info),
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The path of a variable of the fixture of tokens, as an error shows it.
fn token_path(t: &mut Tokens, base: &str, fields: &[&str]) -> Datum {
    let base = t.b.name(base);
    let fields: Vec<Name> = fields.iter().map(|text| t.b.name(text)).collect();
    Datum::Path(base, fields)
}

/// A binder of the type `Heap` written at a place of its own.
fn heap_binder(t: &mut Tokens, name: &str, origin: u32) -> Binder {
    let Some(Term::Global(id, ..)) = t.b.store.term(t.heap_ty) else {
        panic!("the fixture holds `Heap` as a global");
    };
    let ty = global_at(&mut t.b, id, origin);
    t.b.written(Written::None, name, ty)
}

#[test]
fn a_token_used_once_is_what_its_binder_asks_for() {
    // function (heap: Heap) -> u64 { spend(heap) }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let ty = t.b.pi(&[heap], t.u64_ty);
    let taken = var(&mut t.b, 0, 2);
    let body = t.call(t.spend, &[taken]);
    let body = t.b.lam(&[heap], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

#[test]
fn a_token_used_twice_is_refused_at_the_second_use() {
    // function (heap: Heap) -> Heap { join(heap, heap) }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let ty = t.b.pi(&[heap], t.heap_ty);
    let first = var(&mut t.b, 0, 2);
    let second = var(&mut t.b, 0, 3);
    let body = t.call(t.join, &[first, second]);
    let body = t.b.lam(&[heap], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 3, None);
    assert_eq!(shows(error, "path"), &token_path(&mut t, "heap", &[]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Tracked));
    assert_eq!(shows(error, "count"), &Datum::Text("more than once"));
    assert_eq!(error.error.related, vec![(Origin(2), "first use")]);
}

#[test]
fn a_token_dropped_is_refused_at_its_binder() {
    // function (heap: Heap, x: u64) -> u64 { x }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[heap, x], t.u64_ty);
    let body = var(&mut t.b, 0, 2);
    let body = t.b.lam(&[heap, x], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 1, None);
    assert_eq!(shows(error, "path"), &token_path(&mut t, "heap", &[]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Tracked));
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

#[test]
fn branches_that_disagree_on_a_token_are_refused() {
    // function (heap: Heap, made: Option(u64)) -> u64 {
    //     match made { .None { spend(heap) } .Some(value) { value } }
    // }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let option = t.option_of(t.u64_ty);
    let made = t.b.written(Written::None, "made", option);
    let ty = t.b.pi(&[heap, made], t.u64_ty);
    let taken = var(&mut t.b, 1, 2);
    let spent = t.call(t.spend, &[taken]);
    let kept = var(&mut t.b, 0, 3);
    let kept = t.b.add_at(Term::Const(kept, kept), Origin(4));
    let scrutinee = var(&mut t.b, 0, 5);
    let motive = t.u64_ty;
    let cases = [
        Case {
            ctor: Some(t.none),
            names: &[],
            body: spent,
        },
        Case {
            ctor: Some(t.some),
            names: &["value"],
            body: kept,
        },
    ];
    let body = match_at(&mut t.b, 6, scrutinee, Some(t.option), motive, &cases, None);
    let body = t.b.lam(&[heap, made], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    // The error stands at the branch that does not use the token.
    refused(error, CheckCode::Usage, 4, None);
    assert_eq!(shows(error, "path"), &token_path(&mut t, "heap", &[]));
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

/// A function that gives a token gives it in a tracked position: the type of
/// the definition says where its result stands.
#[test]
fn a_token_given_back_is_used_once() {
    // function (heap: Heap) -> Heap { heap }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let ty = t.b.pi(&[heap], t.heap_ty);
    let body = var(&mut t.b, 0, 2);
    let body = t.b.lam(&[heap], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

/// A token has no bytes, so it does not stand where a value has to exist
/// (rule 1 of `lang.md` 1.3): a thread held `tracked` is no argument for a
/// binder that holds a thread in the program.
#[test]
fn a_token_where_a_value_has_to_exist_is_refused() {
    // extern stop: function (thread: Thread) -> u64;
    // function (thread: tracked Thread) -> u64 { stop(thread) }
    let mut t = Tokens::new();
    let binder = t.b.written(Written::None, "thread", t.thread_ty);
    let stop_ty = t.b.pi(&[binder], t.u64_ty);
    let stop = t.b.declare("stop", stop_ty);
    let thread = t.b.tracked("thread", t.thread_ty);
    let ty = t.b.pi(&[thread], t.u64_ty);
    let taken = var(&mut t.b, 0, 2);
    let body = t.call(stop, &[taken]);
    let body = t.b.lam(&[thread], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "path"), &token_path(&mut t, "thread", &[]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Tracked));
    assert_eq!(error.error.notes.len(), 1);
}

/// The other way round is a use like any other: a value in the program given
/// to a binder held `tracked` is used once, and leaves the program.
#[test]
fn a_value_in_the_program_given_to_a_tracked_binder_is_used_once() {
    // extern park: function (thread: tracked Thread) -> u64;
    // function (thread: Thread) -> u64 { park(thread) }
    let mut t = Tokens::new();
    let binder = t.b.tracked("thread", t.thread_ty);
    let park_ty = t.b.pi(&[binder], t.u64_ty);
    let park = t.b.declare("park", park_ty);
    let thread = t.b.written(Written::None, "thread", t.thread_ty);
    let ty = t.b.pi(&[thread], t.u64_ty);
    let taken = var(&mut t.b, 0, 2);
    let body = t.call(park, &[taken]);
    let body = t.b.lam(&[thread], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

/// A tracked position counts (`lang.md` 1.1): a variable held at `ghost` stays
/// at 0, so it is no token for a binder that takes one.
#[test]
fn an_erased_variable_in_a_tracked_position_is_refused() {
    // function (heap: ghost Heap) -> u64 { spend(heap) }
    let mut t = Tokens::new();
    let heap = t.b.written(Written::Ghost, "heap", t.heap_ty);
    let ty = t.b.pi(&[heap], t.u64_ty);
    let taken = var(&mut t.b, 0, 2);
    let body = t.call(t.spend, &[taken]);
    let body = t.b.lam(&[heap], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Erased));
    assert_eq!(shows(error, "count"), &Datum::Text("once"));
}

/// `match subject { .Entry(at, access) { body } }` on the variable at index
/// `subject`, with the body under the two fields.
fn take_entry(t: &mut Tokens, subject: u32, origin: u32, body: TermId) -> TermId {
    let scrutinee = var(&mut t.b, subject, origin + 1);
    let motive = t.u64_ty;
    let cases = [Case {
        ctor: Some(t.entry_of),
        names: &["at", "access"],
        body,
    }];
    match_at(
        &mut t.b,
        origin,
        scrutinee,
        Some(t.entry),
        motive,
        &cases,
        None,
    )
}

/// The row `linear` of the table of `lang.md` 2.4: a value in the program holds
/// its bytes at `free` and its token as a token.
#[test]
fn a_value_in_the_program_holds_its_token_as_a_token() {
    // function (entry: Entry) -> u64 {
    //     match entry { .Entry(at, access) { n = spend(access); plus(at, plus(at, n)) } }
    // }
    let mut t = Tokens::new();
    let entry = t.b.written(Written::None, "entry", t.entry_ty);
    let ty = t.b.pi(&[entry], t.u64_ty);
    let access = var(&mut t.b, 0, 2);
    let spent = t.call(t.spend, &[access]);
    // Under [entry, at, access, n].
    let at = var(&mut t.b, 2, 3);
    let n = var(&mut t.b, 0, 5);
    let inner = t.call(t.plus, &[at, n]);
    let at = var(&mut t.b, 2, 4);
    let sum = t.call(t.plus, &[at, inner]);
    let num = t.u64_ty;
    let sum = let_at(&mut t.b, 6, "n", num, spent, sum);
    let body = take_entry(&mut t, 0, 10, sum);
    let body = t.b.lam(&[entry], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

#[test]
fn a_token_taken_out_of_a_value_and_dropped_is_refused() {
    // function (entry: Entry) -> u64 { match entry { .Entry(at, access) { at } } }
    let mut t = Tokens::new();
    let entry = t.b.written(Written::None, "entry", t.entry_ty);
    let ty = t.b.pi(&[entry], t.u64_ty);
    let at = var(&mut t.b, 1, 3);
    let body = take_entry(&mut t, 0, 10, at);
    let body = t.b.lam(&[entry], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 10, None);
    assert_eq!(shows(error, "path"), &token_path(&mut t, "access", &[]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Tracked));
    assert_eq!(shows(error, "count"), &Datum::Text("0 times"));
}

/// The row `tracked` of the table: nothing of a value held `tracked` is in
/// the program. Its `free` field is only mentioned, and its token is a token.
#[test]
fn a_value_held_tracked_holds_its_bytes_at_zero_and_its_token_tracked() {
    // function (entry: tracked Entry) -> u64 {
    //     match entry { .Entry(at, access) { spend(access) } }
    // }
    let mut t = Tokens::new();
    let entry = t.b.tracked("entry", t.entry_ty);
    let ty = t.b.pi(&[entry], t.u64_ty);
    let access = var(&mut t.b, 0, 2);
    let spent = t.call(t.spend, &[access]);
    let body = take_entry(&mut t, 0, 10, spent);
    let body = t.b.lam(&[entry], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());

    // The same, reading `at` where it runs: n = spend(access); plus(at, n).
    let mut t = Tokens::new();
    let entry = t.b.tracked("entry", t.entry_ty);
    let ty = t.b.pi(&[entry], t.u64_ty);
    let access = var(&mut t.b, 0, 2);
    let spent = t.call(t.spend, &[access]);
    let at = var(&mut t.b, 2, 3);
    let n = var(&mut t.b, 0, 5);
    let sum = t.call(t.plus, &[at, n]);
    let num = t.u64_ty;
    let sum = let_at(&mut t.b, 6, "n", num, spent, sum);
    let body = take_entry(&mut t, 0, 10, sum);
    let body = t.b.lam(&[entry], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 3, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "path"), &token_path(&mut t, "at", &[]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Erased));
}

/// The same row by a path: `entry.access` of a value held `tracked` is a
/// token, and `entry.at` is erased.
#[test]
fn a_path_into_a_value_held_tracked_follows_the_table() {
    // function (entry: tracked Entry) -> u64 { spend(entry.access) }
    let mut t = Tokens::new();
    let entry = t.b.tracked("entry", t.entry_ty);
    let entry = Binder {
        ty: {
            let Some(Term::TypeCon(id, ..)) = t.b.store.term(t.entry_ty) else {
                panic!("the fixture holds `Entry` as a former");
            };
            t.b.add_at(Term::own_type_con(id), Origin(1))
        },
        ..entry
    };
    let ty = t.b.pi(&[entry], t.u64_ty);
    let base = var(&mut t.b, 0, 2);
    let access = proj_at(&mut t.b, 3, base, 1, "access");
    let body = t.call(t.spend, &[access]);
    let body = t.b.lam(&[entry], body);
    let (errors, _) = defined(&mut t, ty, body);
    // The token is used once, and the bytes weigh nothing.
    assert_eq!(errors, Vec::new());

    // function (entry: tracked Entry) -> u64 { entry.at }
    let mut t = Tokens::new();
    let entry = t.b.tracked("entry", t.entry_ty);
    let ty = t.b.pi(&[entry], t.u64_ty);
    let base = var(&mut t.b, 0, 2);
    let body = proj_at(&mut t.b, 3, base, 0, "at");
    let body = lam_at(&mut t.b, 4, &[entry], body);
    let (errors, _) = defined(&mut t, ty, body);
    let paths: Vec<&Datum> = errors.iter().map(|error| shows(error, "path")).collect();
    // `at` is read where it runs, and the token is left behind.
    assert_eq!(
        paths,
        vec![
            &token_path(&mut t, "entry", &["at"]),
            &token_path(&mut t, "entry", &["access"])
        ]
    );
}

/// A value held at `ghost` holds every field at `ghost`: the last row of the table.
#[test]
fn an_erased_value_holds_its_token_at_zero() {
    // function (entry: ghost Entry, x: u64) -> u64 { match entry { .Entry(at, access) { x } } }
    let mut t = Tokens::new();
    let entry = t.b.written(Written::Ghost, "entry", t.entry_ty);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[entry, x], t.u64_ty);
    let kept = var(&mut t.b, 2, 2);
    let body = take_entry(&mut t, 1, 10, kept);
    let body = t.b.lam(&[entry, x], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

/// `external fold: tracked function (nodes: tracked List(Heap)) -> Heap;` and
/// the body `match nodes { .Nil { spare } .Prepend(head, tail) { cons } }` over
/// the binders `[nodes, spare]`.
fn take_list(t: &mut Tokens, cons: TermId) -> TermId {
    let spare = var(&mut t.b, 0, 30);
    let scrutinee = var(&mut t.b, 1, 31);
    let motive = t.heap_ty;
    let cases = [
        Case {
            ctor: Some(t.nil),
            names: &[],
            body: spare,
        },
        Case {
            ctor: Some(t.cons),
            names: &["head", "tail"],
            body: cons,
        },
    ];
    match_at(&mut t.b, 32, scrutinee, Some(t.list), motive, &cases, None)
}

/// The binders `[nodes: <written> List(Heap), spare: Heap]`, the extern
/// `fold`, and the type of a function over them that gives a `Heap`.
fn list_taker(t: &mut Tokens, written: Written, kind: PiClass) -> (GlobalId, [Binder; 2], TermId) {
    let tokens = t.list_of(t.heap_ty);
    let nodes = t.b.tracked("nodes", tokens);
    let fold_ty = t.b.tracked_pi(&[nodes], t.heap_ty);
    let fold = t.b.declare("fold", fold_ty);
    let tokens = t.list_of(t.heap_ty);
    let nodes = t.b.written(written, "nodes", tokens);
    let spare = t.b.written(Written::None, "spare", t.heap_ty);
    let ty = t.b.pi_of(&[nodes, spare], t.heap_ty, kind);
    (fold, [nodes, spare], ty)
}

/// A `ghost type` held `tracked` holds its fields as the table says: the head of
/// a list of tokens is a token, and so is its tail, which holds the others.
#[test]
fn a_list_of_tokens_held_tracked_holds_its_head_and_its_tail() {
    // tracked function (nodes: tracked List(Heap), spare: Heap) -> Heap {
    //     match nodes { .Nil { spare } .Prepend(head, tail) { join(join(head, spare), fold(tail)) } }
    // }
    let mut t = Tokens::new();
    let (fold, binders, ty) = list_taker(&mut t, Written::Tracked, PiClass::Tracked);
    // Under [nodes, spare, head, tail].
    let head = var(&mut t.b, 1, 2);
    let spare = var(&mut t.b, 2, 3);
    let joined = t.call(t.join, &[head, spare]);
    let tail = var(&mut t.b, 0, 4);
    let folded = t.call(fold, &[tail]);
    let cons = t.call(t.join, &[joined, folded]);
    let body = take_list(&mut t, cons);
    let body = t.b.lam(&binders, body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

#[test]
fn the_tail_of_a_list_of_tokens_held_tracked_is_not_dropped() {
    // The same, with `.Prepend(head, tail) { join(head, spare) }`.
    let mut t = Tokens::new();
    let (_, binders, ty) = list_taker(&mut t, Written::Tracked, PiClass::Tracked);
    let head = var(&mut t.b, 1, 2);
    let spare = var(&mut t.b, 2, 3);
    let cons = t.call(t.join, &[head, spare]);
    let body = take_list(&mut t, cons);
    let body = t.b.lam(&binders, body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 32, None);
    assert_eq!(shows(error, "path"), &token_path(&mut t, "tail", &[]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Tracked));
}

/// With nothing written, a `ghost type` is held at `ghost`, and every field of it is
/// erased: the head is no token.
#[test]
fn a_list_of_tokens_with_no_mark_is_specification_data() {
    // tracked function (nodes: List(Heap), spare: Heap) -> Heap {
    //     match nodes { .Nil { spare } .Prepend(head, tail) { join(head, spare) } }
    // }
    let mut t = Tokens::new();
    let (_, binders, ty) = list_taker(&mut t, Written::None, PiClass::Tracked);
    let head = var(&mut t.b, 1, 2);
    let spare = var(&mut t.b, 2, 3);
    let cons = t.call(t.join, &[head, spare]);
    let body = take_list(&mut t, cons);
    let body = t.b.lam(&binders, body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "path"), &token_path(&mut t, "head", &[]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Erased));
}

/// Rule 5 of `lang.md` 1.3: a value held `tracked` has no tag, so a function
/// that runs takes it apart only where one constructor fits. A tracked
/// function admits any `match`: the two tests above.
#[test]
fn a_match_on_a_value_held_tracked_with_two_constructors_is_refused_where_it_runs() {
    let mut t = Tokens::new();
    let (fold, binders, ty) = list_taker(&mut t, Written::Tracked, PiClass::Computed);
    let head = var(&mut t.b, 1, 2);
    let spare = var(&mut t.b, 2, 3);
    let joined = t.call(t.join, &[head, spare]);
    let tail = var(&mut t.b, 0, 4);
    let folded = t.call(fold, &[tail]);
    let cons = t.call(t.join, &[joined, folded]);
    let body = take_list(&mut t, cons);
    let body = t.b.lam(&binders, body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::RuntimeMatchOnErased, 32, None);
    assert_eq!(shows(error, "value"), &token_path(&mut t, "nodes", &[]));
    assert_eq!(shows(error, "class"), &Datum::Mark(Mark::Tracked));
    assert_eq!(shows(error, "type"), &Datum::TypeCon(t.list));
}

/// One constructor fitting binds its fields and is the one use of the value
/// (rule 5 of `lang.md` 1.3), in a function that runs too.
#[test]
fn a_match_on_a_token_with_one_constructor_is_the_one_use_of_it() {
    // function (holds: Holds) -> u64 { match holds { .Holds(access, fact) { spend(access) } } }
    let mut t = Tokens::new();
    let holds = t.b.written(Written::None, "holds", t.holds_ty);
    let ty = t.b.pi(&[holds], t.u64_ty);
    let access = var(&mut t.b, 1, 2);
    let spent = t.call(t.spend, &[access]);
    let scrutinee = var(&mut t.b, 0, 3);
    let motive = t.u64_ty;
    let cases = [Case {
        ctor: Some(t.holds_of),
        names: &["access", "fact"],
        body: spent,
    }];
    let body = match_at(&mut t.b, 4, scrutinee, Some(t.holds), motive, &cases, None);
    let body = t.b.lam(&[holds], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

/// A tracked function holds a binder declared `free` at `ghost` (`lang.md` 1.2): it
/// is only mentioned, and nothing asks for a use of it.
#[test]
fn a_tracked_function_only_mentions_what_is_declared_many() {
    // tracked function (heap: Heap, at: u64) -> Heap { renew(heap, plus(at, at)) }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let at = t.b.written(Written::None, "at", t.u64_ty);
    let ty = t.b.tracked_pi(&[heap, at], t.heap_ty);
    let taken = var(&mut t.b, 1, 2);
    let left = var(&mut t.b, 0, 3);
    let right = var(&mut t.b, 0, 4);
    let sum = t.call(t.plus, &[left, right]);
    let body = t.call(t.renew, &[taken, sum]);
    let body = t.b.lam(&[heap, at], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

/// A call of a tracked function from a function that runs: the binder
/// declared `free` is held at `ghost` there too, so an erased variable fills it.
#[test]
fn an_argument_for_a_many_binder_of_a_tracked_function_is_erased() {
    // function (heap: Heap, at: ghost u64) -> Heap { renew(heap, at) }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let at = t.b.written(Written::Ghost, "at", t.u64_ty);
    let ty = t.b.pi(&[heap, at], t.heap_ty);
    let taken = var(&mut t.b, 1, 2);
    let mentioned = var(&mut t.b, 0, 3);
    let body = t.call(t.renew, &[taken, mentioned]);
    let body = t.b.lam(&[heap, at], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

/// Building a value follows the table of `lang.md` 2.4: a field of class `free`
/// of a value built in a tracked position is only mentioned, and in a value
/// built where it runs it has to exist.
#[test]
fn an_argument_of_a_constructor_is_counted_where_the_value_is_built() {
    // extern keep: function (entry: tracked Entry) -> u64;
    // function (heap: Heap, at: ghost u64) -> u64 { keep(.Entry(at, heap)) }
    let mut t = Tokens::new();
    let binder = t.b.tracked("entry", t.entry_ty);
    let keep_ty = t.b.pi(&[binder], t.u64_ty);
    let keep = t.b.declare("keep", keep_ty);
    let heap = heap_binder(&mut t, "heap", 1);
    let at = t.b.written(Written::Ghost, "at", t.u64_ty);
    let ty = t.b.pi(&[heap, at], t.u64_ty);
    let mentioned = var(&mut t.b, 0, 2);
    let taken = var(&mut t.b, 1, 3);
    let head = t.b.ctor(t.entry_of);
    let built = t.b.app(head, &[mentioned, taken]);
    let body = t.call(keep, &[built]);
    let body = t.b.lam(&[heap, at], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());

    // function (heap: Heap, at: ghost u64) -> Entry { .Entry(at, heap) }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let at = t.b.written(Written::Ghost, "at", t.u64_ty);
    let ty = t.b.pi(&[heap, at], t.entry_ty);
    let mentioned = var(&mut t.b, 0, 2);
    let taken = var(&mut t.b, 1, 3);
    let head = t.b.ctor(t.entry_of);
    let body = t.b.app(head, &[mentioned, taken]);
    let body = t.b.lam(&[heap, at], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 2, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "path"), &token_path(&mut t, "at", &[]));
}

/// A binding held `tracked` owns its value out of the program
/// (`lang.md` 2.7), and the pass writes the class it found for it.
#[test]
fn a_binding_held_tracked_is_built_in_a_tracked_position() {
    // extern keep: function (entry: tracked Entry) -> u64;
    // function (heap: Heap, at: ghost u64) -> u64 {
    //     entry: tracked Entry = .Entry(at, heap);
    //     keep(entry)
    // }
    let mut t = Tokens::new();
    let binder = t.b.tracked("entry", t.entry_ty);
    let keep_ty = t.b.pi(&[binder], t.u64_ty);
    let keep = t.b.declare("keep", keep_ty);
    let heap = heap_binder(&mut t, "heap", 1);
    let at = t.b.written(Written::Ghost, "at", t.u64_ty);
    let ty = t.b.pi(&[heap, at], t.u64_ty);
    let mentioned = var(&mut t.b, 0, 2);
    let taken = var(&mut t.b, 1, 3);
    let head = t.b.ctor(t.entry_of);
    let built = t.b.app(head, &[mentioned, taken]);
    let bound = var(&mut t.b, 0, 4);
    let rest = t.call(keep, &[bound]);
    let entry_ty = t.entry_ty;
    let body =
        t.b.let_written(Written::Tracked, "entry", entry_ty, built, rest);
    let body = t.b.lam(&[heap, at], body);
    let (errors, info) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
    assert_eq!(info.let_marks, vec![Mark::Tracked]);
}

/// A binding of a token is held `tracked` by its type, and one that nothing
/// uses is the usage error at the binding (`lang.md` 1.2).
#[test]
fn a_binding_of_a_token_that_nothing_uses_is_refused() {
    // function (heap: Heap, x: u64) -> u64 { other = renew(heap, x); x }
    let mut t = Tokens::new();
    let heap = heap_binder(&mut t, "heap", 1);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[heap, x], t.u64_ty);
    let taken = var(&mut t.b, 1, 2);
    let at = var(&mut t.b, 0, 3);
    let value = t.call(t.renew, &[taken, at]);
    let rest = var(&mut t.b, 1, 4);
    let heap_ty = t.heap_ty;
    let body = let_at(&mut t.b, 5, "other", heap_ty, value, rest);
    let body = t.b.lam(&[heap, x], body);
    let (errors, info) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 5, None);
    assert_eq!(shows(error, "path"), &token_path(&mut t, "other", &[]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Tracked));
    assert_eq!(info.let_marks, vec![Mark::Tracked]);
}

/// A lambda captures erased variables only: a token of the enclosing scope
/// is LUS4004 (`lang.md` 2.5).
#[test]
fn a_lambda_that_captures_a_token_is_refused() {
    // extern each: function (f: function (y: u64) -> u64, x: u64) -> u64;
    // function (heap: Heap, x: u64) -> u64 { each(function (y) { spend(heap) }, x) }
    let mut t = Tokens::new();
    let y = t.b.written(Written::None, "y", t.u64_ty);
    let lambda_ty = t.b.pi(&[y], t.u64_ty);
    let f = t.b.written(Written::None, "f", lambda_ty);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let each_ty = t.b.pi(&[f, x], t.u64_ty);
    let each = t.b.declare("each", each_ty);
    let heap = heap_binder(&mut t, "heap", 1);
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[heap, x], t.u64_ty);
    // Under [heap, x, y].
    let captured = var(&mut t.b, 2, 2);
    let spent = t.call(t.spend, &[captured]);
    let y = t.b.written(Written::None, "y", t.u64_ty);
    let lambda = lam_at(&mut t.b, 3, &[y], spent);
    let arg = var(&mut t.b, 0, 4);
    let body = t.call(each, &[lambda, arg]);
    let body = t.b.lam(&[heap, x], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::CapturesARuntimeVariable, 2, None);
    assert_eq!(shows(error, "variable"), &token_path(&mut t, "heap", &[]));
}

/// A lemma generic in `T` is erased, and a call of it counts nothing
/// (`lang.md` 1.2): the token given for `a: T` is only mentioned.
#[test]
fn a_call_of_a_lemma_generic_in_its_type_counts_nothing() {
    // extern same: function (T: Type, a: T) -> Fact;
    // function (heap: Heap) -> u64 { fact = same(Heap, heap); spend(heap) }
    let mut t = Tokens::new();
    let sort = t.b.sort();
    let param = t.b.erased("T", sort);
    let t_var = t.b.var(0);
    let a = t.b.written(Written::None, "a", t_var);
    let same_ty = t.b.pi(&[param, a], t.fact_ty);
    let same = t.b.declare("same", same_ty);
    let heap = heap_binder(&mut t, "heap", 1);
    let ty = t.b.pi(&[heap], t.u64_ty);
    let mentioned = var(&mut t.b, 0, 2);
    let heap_ty = t.heap_ty;
    let value = t.call(same, &[heap_ty, mentioned]);
    let taken = var(&mut t.b, 1, 3);
    let rest = t.call(t.spend, &[taken]);
    let fact_ty = t.fact_ty;
    let body = let_at(&mut t.b, 4, "fact", fact_ty, value, rest);
    let body = t.b.lam(&[heap], body);
    let (errors, info) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
    assert_eq!(info.let_marks, vec![Mark::Erased]);
}

/// A function that runs and gives a result of class `ghost` gives it in an
/// erased position (`lang.md` 1.1, 1.2): the fact a binding holds at `ghost` is
/// only mentioned there, and the token it was made from is used once.
#[test]
fn a_result_of_class_zero_of_a_function_that_runs_is_only_mentioned() {
    // extern seal: tracked function (heap: Heap) -> Fact;
    // function (heap: Heap) -> Fact { pinned = seal(heap); pinned }
    let mut t = Tokens::new();
    let given = t.b.written(Written::None, "heap", t.heap_ty);
    let seal_ty = t.b.tracked_pi(&[given], t.fact_ty);
    let seal = t.b.declare("seal", seal_ty);
    // It takes a token, so it is an action, and the binding holds a new
    // value (rule 6 of `lang.md` 1.3).
    if let Err(error) = t.b.signature.set_action(seal) {
        panic!("the core said: {error}");
    }
    let heap = heap_binder(&mut t, "heap", 1);
    let ty = t.b.pi(&[heap], t.fact_ty);
    let taken = var(&mut t.b, 0, 2);
    let value = t.call(seal, &[taken]);
    let pinned = var(&mut t.b, 0, 3);
    let fact_ty = t.fact_ty;
    let body = let_at(&mut t.b, 4, "pinned", fact_ty, value, pinned);
    let body = t.b.lam(&[heap], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

/// The same result through a `match` of one branch: each branch gives the
/// result, so each is an erased position.
#[test]
fn a_result_of_class_zero_given_by_a_branch_is_only_mentioned() {
    // function (holds: Holds) -> Fact { match holds { .Holds(access, fact) { spend(access); fact } } }
    let mut t = Tokens::new();
    let holds = t.b.written(Written::None, "holds", t.holds_ty);
    let ty = t.b.pi(&[holds], t.fact_ty);
    let access = var(&mut t.b, 1, 2);
    let spent = t.call(t.spend, &[access]);
    let fact = var(&mut t.b, 1, 3);
    let u64_ty = t.u64_ty;
    let body = let_at(&mut t.b, 5, "spent", u64_ty, spent, fact);
    let scrutinee = var(&mut t.b, 0, 6);
    let motive = t.fact_ty;
    let cases = [Case {
        ctor: Some(t.holds_of),
        names: &["access", "fact"],
        body,
    }];
    let body = match_at(&mut t.b, 7, scrutinee, Some(t.holds), motive, &cases, None);
    let body = t.b.lam(&[holds], body);
    let (errors, _) = defined(&mut t, ty, body);
    assert_eq!(errors, Vec::new());
}

/// The result of a tracked function is held as a value held `tracked` is
/// (`lang.md` 1.2): its field declared `free` is held at `ghost`, and a function
/// that runs may not give it as a value.
#[test]
fn a_many_field_of_the_result_of_a_tracked_function_is_held_at_zero() {
    // extern tf: tracked function (k: u64) -> (n: u64);
    // function (k: u64) -> u64 { got = tf(k); got.n }
    let mut t = Tokens::new();
    let k = t.b.written(Written::None, "k", t.u64_ty);
    let n = t.b.written(Written::None, "n", t.u64_ty);
    let gives = t.b.tuple_ty(&[n]);
    let tf_ty = t.b.tracked_pi(&[k], gives);
    let tf = t.b.declare("tf", tf_ty);
    let k = t.b.written(Written::None, "k", t.u64_ty);
    let ty = t.b.pi(&[k], t.u64_ty);
    let given = var(&mut t.b, 0, 2);
    let value = t.call(tf, &[given]);
    let got = var(&mut t.b, 0, 3);
    let field = proj_at(&mut t.b, 4, got, 0, "n");
    let n = t.b.written(Written::None, "n", t.u64_ty);
    let gives = t.b.tuple_ty(&[n]);
    let body = let_at(&mut t.b, 5, "got", gives, value, field);
    let body = t.b.lam(&[k], body);
    let (errors, _) = defined(&mut t, ty, body);
    let error = only(&errors);
    refused(error, CheckCode::Usage, 4, Some(ErasedKind::ErasedPath));
    assert_eq!(shows(error, "path"), &token_path(&mut t, "got", &["n"]));
    assert_eq!(shows(error, "mark"), &Datum::Mark(Mark::Erased));
}
