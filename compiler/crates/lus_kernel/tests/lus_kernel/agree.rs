//! The kernel against the checker, on the core terms the checker's own tests
//! are written with, rebuilt here with the same builder and the same prelude.
//!
//! For each term: a type the checker infers converts with the one the kernel
//! infers; two values the checker's conversion calls equal, the kernel does;
//! a term the checker refuses, the kernel refuses (with any reason); and a
//! program a pass of the checker refuses, the kernel refuses. The two share
//! no code, so they agree by accident only when both are right.
//!
//! Types are compared only on terms that are well formed. The checker's
//! `type_of` infers: it reads the declared type of a `let` and the branches of
//! a `match`, which the elaborator checked when it wrote them, so it gives a
//! type to some terms no elaborator writes. Each such term here is one the
//! kernel has to refuse, for the rule it breaks; where a source form of it
//! exists, a fixture of `tests/check/fail` or `tests/elab/fail` shows the
//! checker refusing that form. Every answer where the two differ is a
//! finding, and any finding fails the test.

use lus_core::check::typing::{Locals, type_of as core_type_of};
use lus_core::conv::{Conv, ConvAt, ConvMode, NoSolving, convert};
use lus_core::eval::{Cx, eval as core_eval};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::{Arm, Builder, Prelude};
use lus_core::value::{Env as CoreEnv, Value as CoreValue};
use lus_kernel::conv::conv;
use lus_kernel::eval::{eval, whnf};
use lus_kernel::typing::{Context, Local, type_of};
use lus_kernel::value::{Env, Value};
use lus_kernel::{Kernel, Refusal, Why};
use lus_term::check::CheckInfo;
use lus_term::error::CoreError;
use lus_term::ids::{Class, CtorId, GlobalId, Lvl, Mark, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::{FixKind, PiClass, SOME_VALUE, SortClass, Term, Unfold, Written};

// ---- the two checkers side by side -------------------------------------------

/// The prelude moved into a context, a scope both checkers read, and the
/// findings so far.
struct Run<'r> {
    p: Prelude,
    cx: Cx<'r>,
    levels: LevelGraph,
    locals: Locals<'r>,
    /// The type and the mark of each binder in scope, the outermost first.
    scope: Vec<(TermId, Mark)>,
}

/// The answers of the checker the kernel reads here: the table of erased
/// definitions and the one of what may not end, over every global. Every
/// entry is `false`, but the one of the prelude's `natural_sum`, which returns a
/// `Natural`, of class `ghost` (`lang.md` 4.3), and is erased (1.2). A test changes
/// the entries of its own definitions.
fn answers(cx: &Cx, add: GlobalId) -> CheckInfo {
    let count = cx.signature().global_count() as usize;
    let mut info = CheckInfo {
        erased: vec![lus_term::check::Kind::Runs; count],
        may_not_end: vec![false; count],
        ..CheckInfo::default()
    };
    if let Some(entry) = info.erased.get_mut(add.index() as usize) {
        *entry = lus_term::check::Kind::Erased;
    }
    info
}

/// The kernel's context for the scope.
fn context(kernel: &mut Kernel, scope: &[(TermId, Mark)]) -> Result<Context, Refusal> {
    let mut cx = Context::new();
    for (ty, _) in scope {
        let ty = eval(kernel, cx.env(), *ty)?;
        cx = cx.push(Local {
            ty,
            definition: None,
        });
    }
    Ok(cx)
}

/// An environment of `depth` variables, for the kernel.
fn vars(depth: u32) -> Env {
    (0..depth).fold(Env::new(), |env, level| env.push(Value::var(Lvl(level))))
}

/// The same, for the checker.
fn core_vars<'r>(region: &'r Region, depth: u32) -> CoreEnv<'r> {
    (0..depth).fold(CoreEnv::empty(), |env, level| {
        env.push(region, CoreValue::var(Lvl(level)))
    })
}

impl<'r> Run<'r> {
    fn of(region: &'r Region, mut p: Prelude) -> Run<'r> {
        let levels = p.b.level_graph();
        let cx = p.b.take_cx(region);
        Run {
            p,
            cx,
            levels,
            locals: Locals::new(region),
            scope: Vec::new(),
        }
    }

    /// Brings a binder into scope in both checkers.
    fn bind(&mut self, ty: TermId, mark: Mark) {
        let env = *self.locals.env();
        let value = core_eval(&self.cx, &env, ty).unwrap_or_else(|error| panic!("{error}"));
        self.locals.push_bound(value);
        self.scope.push((ty, mark));
    }

    /// A variable of the scope, by its level.
    fn at(&mut self, level: u32) -> TermId {
        let ix = self.scope.len() as u32 - 1 - level;
        self.cx
            .store_mut()
            .add(Term::Var(lus_term::ids::Ix(ix)), Origin::CHECKER)
    }

    /// Where the two disagree on the type of `term`, if they do.
    fn typed(&mut self, term: TermId) -> Option<String> {
        let core = core_type_of(&mut self.cx, &mut self.levels, &mut self.locals, term);
        let depth = self.locals.depth();
        let core = match core {
            Ok(value) => Ok(quote(&mut self.cx, depth, &value, QuoteMode::Folded)
                .unwrap_or_else(|error| panic!("the checker cannot quote: {error}"))),
            Err(error) => Err(error),
        };
        let info = answers(&self.cx, self.p.add);
        let mut kernel = Kernel::new(self.cx.store(), self.cx.signature(), &info);
        let kcx = match context(&mut kernel, &self.scope) {
            Ok(kcx) => kcx,
            Err(refusal) => return Some(format!("the kernel refuses the scope: {refusal:?}")),
        };
        let found = type_of(&mut kernel, &kcx, term);
        match (core, found) {
            (Ok(core), Ok(found)) => {
                let same = eval(&mut kernel, kcx.env(), core)
                    .and_then(|core| conv(&mut kernel, depth, &found, &core));
                match same {
                    Ok(true) => None,
                    other => Some(format!(
                        "the checker types it, the kernel says the types differ ({other:?})"
                    )),
                }
            }
            (Err(_), Err(_)) => None,
            (Ok(_), Err(refusal)) => Some(format!(
                "the checker types it, the kernel refuses with {:?}",
                refusal.why
            )),
            (Err(error), Ok(_)) => Some(format!(
                "the checker refuses with {error:?}, the kernel types it"
            )),
        }
    }

    /// What is wrong with the kernel's answer on `term`, a term that breaks
    /// a rule, if anything is: the kernel has to refuse it, for that rule.
    /// The checker's answer is not asked; its `type_of` checks no rule.
    fn refuses(&mut self, term: TermId, why: Why) -> Option<String> {
        let info = answers(&self.cx, self.p.add);
        let mut kernel = Kernel::new(self.cx.store(), self.cx.signature(), &info);
        let kcx = match context(&mut kernel, &self.scope) {
            Ok(kcx) => kcx,
            Err(refusal) => return Some(format!("the kernel refuses the scope: {refusal:?}")),
        };
        match type_of(&mut kernel, &kcx, term) {
            Ok(_) => Some(format!("the kernel types it, where it breaks {why:?}")),
            Err(refusal) if refusal.why == why => None,
            Err(refusal) => Some(format!(
                "the kernel refuses with {:?}, where it breaks {why:?}",
                refusal.why
            )),
        }
    }

    /// Where the two disagree on whether two terms under `depth` variables
    /// are the same value, if they do. Only the checker's yes binds the
    /// kernel; a no of the checker that the kernel calls yes is a finding too.
    fn same(&mut self, depth: u32, left: TermId, right: TermId) -> Option<String> {
        let env = core_vars(self.cx.region(), depth);
        let values = core_eval(&self.cx, &env, left)
            .and_then(|l| Ok((l, core_eval(&self.cx, &env, right)?)));
        let core = match values {
            Ok((l, r)) => {
                let at = ConvAt {
                    depth: Lvl(depth),
                    mode: ConvMode::Full,
                    origin: Origin::CHECKER,
                };
                convert(&mut self.cx, &mut self.levels, at, &l, &r, &mut NoSolving)
            }
            Err(error) => Err(error),
        };
        let info = answers(&self.cx, self.p.add);
        let mut kernel = Kernel::new(self.cx.store(), self.cx.signature(), &info);
        let env = vars(depth);
        let found = eval(&mut kernel, &env, left).and_then(|l| {
            let r = eval(&mut kernel, &env, right)?;
            conv(&mut kernel, Lvl(depth), &l, &r)
        });
        match (core, found) {
            (Ok(Conv::Equal), Ok(true)) => None,
            (Ok(Conv::Equal), other) => Some(format!("the checker: equal, the kernel: {other:?}")),
            (Ok(Conv::Different { .. }), Ok(true)) => {
                Some("the checker: different, the kernel: equal".to_string())
            }
            _ => None,
        }
    }

    /// Where the two disagree on what a closed term computes to: the value the
    /// checker gives, written back as a term, converts in the kernel with the
    /// kernel's own value. A term the checker cannot compute, the kernel
    /// refuses.
    fn computes(&mut self, term: TermId) -> Option<String> {
        let core = core_eval(&self.cx, &CoreEnv::empty(), term).and_then(|value| {
            let forced = lus_core::eval::force(&self.cx, value)?;
            quote(&mut self.cx, Lvl(0), &forced, QuoteMode::Unfolded)
        });
        let info = answers(&self.cx, self.p.add);
        let mut kernel = Kernel::new(self.cx.store(), self.cx.signature(), &info);
        let found =
            eval(&mut kernel, &Env::new(), term).and_then(|value| whnf(&mut kernel, &value));
        match (core, found) {
            (Ok(core), Ok(found)) => {
                let same = eval(&mut kernel, &Env::new(), core)
                    .and_then(|core| conv(&mut kernel, Lvl(0), &found, &core));
                match same {
                    Ok(true) => None,
                    other => Some(format!("the values differ ({other:?})")),
                }
            }
            (Err(_), Err(_)) => None,
            (Ok(_), Err(refusal)) => Some(format!(
                "the checker computes it, the kernel refuses with {:?}",
                refusal.why
            )),
            (Err(error), Ok(_)) => Some(format!(
                "the checker refuses with {error:?}, the kernel computes it"
            )),
        }
    }
}

/// The findings of all the cases, each with the name of its case.
struct Findings(Vec<(String, String)>);

impl Findings {
    fn note(&mut self, case: &str, found: Option<String>) {
        if let Some(found) = found {
            self.0.push((case.to_string(), found));
        }
    }
}

// ---- the fixtures of the checker's tests ------------------------------------------

/// `Vect(A: Type)` indexed by a `Natural`, with `vnil` and `vcons`.
struct Vect {
    type_con: TypeConId,
    vnil: CtorId,
    vcons: CtorId,
}

fn declare_vect(p: &mut Prelude) -> Vect {
    let nat_ty = p.nat_ty;
    let sort = p.b.sort();
    let a_param = p.b.erased("A", sort);
    let n_index = p.b.binder(Mark::Many, "n", nat_ty);
    let type_con = p.b.declare_type("Vect", &[a_param], &[n_index]);
    let zero = p.b.ctor(p.zero);
    let vnil = p.b.declare_ctor(type_con, "vnil", &[], &[zero]);
    let k = p.b.binder(Mark::Many, "k", nat_ty);
    let a_in_head = p.b.var(1);
    let head = p.b.binder(Mark::Many, "head", a_in_head);
    let vect = p.b.type_con(type_con);
    let a_in_tail = p.b.var(2);
    let k_in_tail = p.b.var(1);
    let tail_ty = p.b.app(vect, &[a_in_tail, k_in_tail]);
    let tail = p.b.binder(Mark::Many, "tail", tail_ty);
    let succ = p.b.ctor(p.succ);
    let k_in_result = p.b.var(2);
    let index = p.b.app(succ, &[k_in_result]);
    let vcons =
        p.b.declare_ctor(type_con, "vcons", &[k, head, tail], &[index]);
    Vect {
        type_con,
        vnil,
        vcons,
    }
}

/// `tuple (free count: Natural, data: Vect(Natural, count))`, with `data` held as `mark`
/// says.
fn vector_tuple(p: &mut Prelude, vect: &Vect, mark: Mark) -> TermId {
    let nat_ty = p.nat_ty;
    let len = p.b.binder(Mark::Many, "count", nat_ty);
    let head = p.b.type_con(vect.type_con);
    let nat = p.b.type_con(p.nat);
    let len_in_ty = p.b.var(0);
    let data_ty = p.b.app(head, &[nat, len_in_ty]);
    let data = p.b.binder(mark, "data", data_ty);
    p.b.tuple_ty(&[len, data])
}

/// `FixedInteger` and its keys, by which a literal of `u64` is typed, and `Text`
/// and `Pointer`, known by name.
fn literals(p: &mut Prelude) {
    p.b.integers();
    let sort = p.b.sort();
    let str_type = p.b.declare("Text", sort);
    // extern Pointer: function (T: Type) -> free Type;
    let sort = p.b.sort();
    let t = p.b.erased("T", sort);
    let many = p.b.sort_of(SortClass::Many);
    let ref_ty = p.b.pi(&[t], many);
    let ref_type = p.b.declare("Pointer", ref_ty);
    p.b.signature
        .builtins_mut()
        .set(Known::EffectsText, Found::Global(str_type));
    p.b.signature
        .builtins_mut()
        .set(Known::MemoryPointer, Found::Global(ref_type));
}

// ---- typing -----------------------------------------------------------------------

fn typing(findings: &mut Findings) {
    // A variable, a global, type formers and constructors.
    {
        let mut p = Prelude::new(true);
        let vect = declare_vect(&mut p);
        let nat_ty = p.nat_ty;
        let add = p.b.global(p.add);
        let nat = p.b.type_con(p.nat);
        let former = p.b.type_con(vect.type_con);
        let vnil = p.b.ctor(vect.vnil);
        let vcons = p.b.ctor(vect.vcons);
        let zero = p.b.ctor(p.zero);
        let succ = p.b.ctor(p.succ);
        let region = Region::new();
        let mut run = Run::of(&region, p);
        findings.note("a_global", run.typed(add));
        findings.note("a_type_former_with_nothing", run.typed(nat));
        findings.note("a_type_former_with_an_index", run.typed(former));
        findings.note("a_constructor_with_parameters", run.typed(vnil));
        findings.note("a_constructor_with_fields", run.typed(vcons));
        findings.note("a_constructor_with_nothing", run.typed(zero));
        findings.note("a_constructor_of_one_field", run.typed(succ));
        run.bind(nat_ty, Mark::Many);
        let n = run.at(0);
        findings.note("a_variable", run.typed(n));
        let bad = run
            .cx
            .store_mut()
            .add(Term::Var(lus_term::ids::Ix(5)), Origin::CHECKER);
        findings.note("a_variable_out_of_scope", run.typed(bad));
        let lost = run
            .cx
            .store_mut()
            .add(Term::own_ctor(CtorId::new(99)), Origin::CHECKER);
        findings.note("a_constructor_the_signature_lacks", run.typed(lost));
    }
    // An index that repeats a parameter.
    {
        let mut p = Prelude::new(true);
        let sort = p.b.sort();
        let a_param = p.b.erased("A", sort);
        let a_ty = p.b.var(0);
        let a_value = p.b.erased("a", a_ty);
        let a_ty_again = p.b.var(1);
        let b_index = p.b.binder(Mark::Many, "b", a_ty_again);
        let eq = p.b.declare_type("Equal", &[a_param, a_value], &[b_index]);
        let a_in_result = p.b.var(0);
        let refl = p.b.declare_ctor(eq, "refl", &[], &[a_in_result]);
        let term = p.b.ctor(refl);
        let region = Region::new();
        let mut run = Run::of(&region, p);
        findings.note("an_index_that_repeats_a_parameter", run.typed(term));
    }
    // Calls.
    {
        let mut p = Prelude::new(true);
        let vect = declare_vect(&mut p);
        let sort = p.b.sort();
        let a = p.b.erased("A", sort);
        let nat_ty = p.nat_ty;
        let n = p.b.binder(Mark::Many, "n", nat_ty);
        let a_in_value = p.b.var(1);
        let value = p.b.binder(Mark::Many, "value", a_in_value);
        let head = p.b.type_con(vect.type_con);
        let a_in_result = p.b.var(2);
        let n_in_result = p.b.var(1);
        let applied = p.b.app(head, &[a_in_result, n_in_result]);
        let ty = p.b.pi(&[a, n, value], applied);
        let replicate = p.b.declare("replicate", ty);
        let nat = p.b.type_con(p.nat);
        let three = p.b.nat_lit(3);
        let zero = p.b.ctor(p.zero);
        let call = p.call(replicate, &[nat, three, zero]);
        let one = p.b.nat_lit(1);
        let zero_again = p.b.ctor(p.zero);
        let not_a_function = p.b.app(zero_again, &[one]);
        let one = p.b.nat_lit(1);
        let short = p.call(p.add, &[one]);
        let two = p.b.nat_lit(2);
        let five = p.b.nat_lit(5);
        let full = p.call(p.add, &[two, five]);
        let region = Region::new();
        let mut run = Run::of(&region, p);
        findings.note("a_call_whose_result_mentions_an_argument", run.typed(call));
        findings.note("a_call_of_no_function", run.typed(not_a_function));
        findings.note("a_call_with_too_few_arguments", run.typed(short));
        findings.note("a_call_of_add", run.typed(full));
    }
    // Lambdas, lets, tuples and projections.
    {
        let mut p = Prelude::new(true);
        let vect = declare_vect(&mut p);
        let nat_ty = p.nat_ty;
        let a = p.b.binder(Mark::Many, "a", nat_ty);
        let b = p.b.binder(Mark::Many, "b", nat_ty);
        let body = p.b.var(0);
        let lam = p.b.lam(&[a, b], body);
        // `linear` before `Natural`, of class `ghost`, is a mark the type cannot have
        // (`lang.md` 1.2): from source, LUS2018 in
        // `elab/fail/a_mark_the_type_cannot_have`.
        let a = p.b.binder(Mark::Many, "a", nat_ty);
        let b = p.b.binder(Mark::One, "b", nat_ty);
        let body = p.b.var(0);
        let once = p.b.lam(&[a, b], body);

        // A lambda that runs chooses no type (`lang.md` 2.15): the element
        // is `Natural`, and the length is the parameter the result mentions.
        let n = p.b.binder(Mark::Many, "n", nat_ty);
        let head = p.b.type_con(vect.type_con);
        let nat = p.b.type_con(p.nat);
        let n_in_ty = p.b.var(0);
        let vect_ty = p.b.app(head, &[nat, n_in_ty]);
        let items = p.b.binder(Mark::Many, "items", vect_ty);
        let body = p.b.var(0);
        let dependent = p.b.lam(&[n, items], body);

        // `n = 0; items: Vect(Natural, n) = vnil(Natural); items`, and the same with
        // `n = 3`, where the value of `items` has another type than the one
        // declared (`lang.md` 2.2): from source, LUS2001 in
        // `elab/fail/mismatch_in_a_declared_binding`.
        let [lets, mismatched] = [p.b.ctor(p.zero), p.b.nat_lit(3)].map(|n_value| {
            let head = p.b.type_con(vect.type_con);
            let nat = p.b.type_con(p.nat);
            let n_in_ty = p.b.var(0);
            let items_ty = p.b.app(head, &[nat, n_in_ty]);
            let vnil = p.b.ctor(vect.vnil);
            let nat_again = p.b.type_con(p.nat);
            let empty = p.b.app(vnil, &[nat_again]);
            let use_items = p.b.var(0);
            let inner = p.b.let_in("items", items_ty, empty, use_items);
            p.b.let_in("n", nat_ty, n_value, inner)
        });

        // The same tuple with `linear` before `data`, whose type is of class `ghost`
        // (`lang.md` 1.2): from source, LUS2018 in
        // `elab/fail/a_mark_the_type_cannot_have`.
        let [(tuple_ty, tuple), (once_ty, once_tuple)] = [Mark::Many, Mark::One].map(|mark| {
            let ty = vector_tuple(&mut p, &vect, mark);
            let zero = p.b.ctor(p.zero);
            let vnil = p.b.ctor(vect.vnil);
            let nat = p.b.type_con(p.nat);
            let empty = p.b.app(vnil, &[nat]);
            (ty, p.b.tuple(ty, &[zero, empty]))
        });

        let pair = p.b.type_con(p.pair);
        let nat = p.b.type_con(p.nat);
        let sort = p.b.sort();
        let pair_ty = p.b.app(pair, &[nat, sort]);
        let three = p.b.nat_lit(3);
        let first = p.b.name("first");
        let of_number = p.b.add(Term::Proj(three, 0, first));

        let region = Region::new();
        let mut run = Run::of(&region, p);
        findings.note("a_lambda", run.typed(lam));
        findings.note(
            "a_lambda_whose_result_mentions_its_parameters",
            run.typed(dependent),
        );
        findings.note("a_let_in_its_body", run.typed(lets));
        findings.note("a_tuple", run.typed(tuple));
        findings.note("a_tuple_type", run.typed(tuple_ty));
        findings.note(
            "a_lambda_that_holds_a_nat_once",
            run.refuses(once, Why::Class),
        );
        findings.note(
            "a_let_whose_value_has_another_type",
            run.refuses(mismatched, Why::Mismatch),
        );
        findings.note(
            "a_tuple_that_holds_a_vector_once",
            run.refuses(once_tuple, Why::Class),
        );
        findings.note(
            "a_tuple_type_that_holds_a_vector_once",
            run.refuses(once_ty, Why::Class),
        );
        findings.note("a_projection_of_a_number", run.typed(of_number));

        run.bind(tuple_ty, Mark::Many);
        let base = run.at(0);
        let len = run.p.b.name("count");
        let data = run.p.b.name("data");
        let first = run
            .cx
            .store_mut()
            .add(Term::Proj(base, 0, len), Origin::CHECKER);
        let second = run
            .cx
            .store_mut()
            .add(Term::Proj(base, 1, data), Origin::CHECKER);
        let past = run
            .cx
            .store_mut()
            .add(Term::Proj(base, 7, data), Origin::CHECKER);
        findings.note("the_first_field_of_a_tuple", run.typed(first));
        findings.note("a_field_whose_type_mentions_the_first", run.typed(second));
        findings.note("a_field_past_the_last", run.typed(past));

        run.bind(pair_ty, Mark::Many);
        let base = run.at(1);
        let first_name = run.p.b.name("first");
        let second_name = run.p.b.name("second");
        let first = run
            .cx
            .store_mut()
            .add(Term::Proj(base, 0, first_name), Origin::CHECKER);
        let second = run
            .cx
            .store_mut()
            .add(Term::Proj(base, 1, second_name), Origin::CHECKER);
        findings.note("the_first_field_of_a_record", run.typed(first));
        findings.note("the_second_field_of_a_record", run.typed(second));
    }
    // Local functions, sorts, function types.
    {
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;
        let a = p.b.binder(Mark::Many, "a", nat_ty);
        let b = p.b.binder(Mark::Many, "b", nat_ty);
        let body = p.b.var(1);
        let fix = p.b.fix("again", &[a, b], nat_ty, body, Unfold::Transparent);
        let one = p.b.nat_lit(1);
        let two = p.b.nat_lit(2);
        let call = p.b.app(fix, &[one, two]);
        let body = p.b.nat_lit(1);
        let lam = p.b.lam(&[], body);
        let called = p.b.app(lam, &[]);
        let now = p.b.fix("now", &[], nat_ty, body, Unfold::Transparent);
        let sort = p.b.sort();
        let x = p.b.binder(Mark::Many, "x", nat_ty);
        let pi = p.b.pi(&[x], nat_ty);
        let meta = p.b.meta(0);
        let region = Region::new();
        let mut run = Run::of(&region, p);
        findings.note("a_local_function", run.typed(fix));
        findings.note("a_call_of_a_local_function", run.typed(call));
        findings.note("a_lambda_of_no_parameter", run.typed(lam));
        findings.note("a_call_of_no_argument", run.typed(called));
        findings.note("a_local_function_of_no_binder", run.typed(now));
        findings.note("a_sort", run.typed(sort));
        findings.note("a_function_type", run.typed(pi));
        findings.note("a_metavariable", run.typed(meta));
    }
    // Literals, with and without the types known by name.
    {
        let mut p = Prelude::new(true);
        literals(&mut p);
        let three = p.b.nat_lit(3);
        let word = p.b.u64_lit(7);
        let text = p.b.str_lit("hello");
        let region = Region::new();
        let mut run = Run::of(&region, p);
        findings.note("a_nat_literal", run.typed(three));
        findings.note("a_u64_literal", run.typed(word));
        findings.note("a_str_literal", run.typed(text));
    }
    {
        let mut p = Prelude::new(false);
        let three = p.b.nat_lit(3);
        let word = p.b.u64_lit(7);
        let text = p.b.str_lit("hello");
        let region = Region::new();
        let mut run = Run::of(&region, p);
        findings.note("a_nat_literal_with_no_nat", run.typed(three));
        findings.note("a_u64_literal_with_no_u64", run.typed(word));
        findings.note("a_str_literal_with_no_str", run.typed(text));
    }
}

// ---- `match` and index unification ------------------------------------------------

fn matching(findings: &mut Findings) {
    // `match n { zero => zero, successor(k) => k }` under [T, n, v: Vect(T, n)].
    {
        let mut p = Prelude::new(true);
        let vect = declare_vect(&mut p);
        let nat_ty = p.nat_ty;
        let sort = p.b.sort();
        let head = p.b.type_con(vect.type_con);
        let t_in_ty = p.b.var(1);
        let n_in_ty = p.b.var(0);
        let v_ty = p.b.app(head, &[t_in_ty, n_in_ty]);
        let scrutinee = p.b.var(1);
        let zero_body = p.b.ctor(p.zero);
        let succ_body = p.b.var(0);
        let on_n = p.b.match_on(
            scrutinee,
            p.nat,
            nat_ty,
            &[(p.zero, zero_body), (p.succ, succ_body)],
        );
        // The same with the `successor` branch left out.
        let scrutinee = p.b.var(1);
        let zero_body = p.b.ctor(p.zero);
        let missing =
            p.b.match_on(scrutinee, p.nat, nat_ty, &[(p.zero, zero_body)]);
        // The same in the wrong order.
        let scrutinee = p.b.var(1);
        let zero_body = p.b.ctor(p.zero);
        let succ_body = p.b.var(0);
        let swapped = p.b.match_on(
            scrutinee,
            p.nat,
            nat_ty,
            &[(p.succ, succ_body), (p.zero, zero_body)],
        );
        // `match v { vnil => zero, vcons(k, head, tail) => k }`: both fit an
        // index that is a variable.
        let scrutinee = p.b.var(0);
        let vnil_body = p.b.ctor(p.zero);
        let vcons_body = p.b.var(2);
        let on_v = p.b.match_on(
            scrutinee,
            vect.type_con,
            nat_ty,
            &[(vect.vnil, vnil_body), (vect.vcons, vcons_body)],
        );
        let region = Region::new();
        let mut run = Run::of(&region, p);
        run.bind(sort, Mark::Erased);
        run.bind(nat_ty, Mark::Many);
        run.bind(v_ty, Mark::Many);
        findings.note("a_match_on_a_number", run.typed(on_n));
        // The branches of a `match` are exactly the constructors that fit,
        // in the order of the type (`lang.md` 2.6). From source, a
        // constructor with no branch is LUS2014 in
        // `elab/fail/a_constructor_with_no_branch`; branches out of order
        // have no source form, since the elaborator writes them in that
        // order.
        let (zero, succ) = (run.p.zero, run.p.succ);
        findings.note(
            "a_match_that_misses_a_constructor",
            run.refuses(missing, Why::Coverage(succ)),
        );
        findings.note(
            "a_match_out_of_order",
            run.refuses(swapped, Why::Coverage(zero)),
        );
        findings.note("a_match_on_a_vector_of_any_length", run.typed(on_v));
    }
    // A vector of length `successor(m)`: `vnil` does not fit, `vcons` does and
    // teaches `k = m`.
    {
        let mut p = Prelude::new(true);
        let vect = declare_vect(&mut p);
        let nat_ty = p.nat_ty;
        let head = p.b.type_con(vect.type_con);
        let nat = p.b.type_con(p.nat);
        let succ = p.b.ctor(p.succ);
        let m = p.b.var(0);
        let succ_m = p.b.app(succ, &[m]);
        let v_ty = p.b.app(head, &[nat, succ_m]);
        // Under [m, v]; the motive is `Natural`.
        let scrutinee = p.b.var(0);
        let vcons_body = p.b.var(2);
        let only_cons = p.b.match_on(
            scrutinee,
            vect.type_con,
            nat_ty,
            &[(vect.vcons, vcons_body)],
        );
        let scrutinee = p.b.var(0);
        let vnil_body = p.b.ctor(p.zero);
        let vcons_body = p.b.var(2);
        let with_nil = p.b.match_on(
            scrutinee,
            vect.type_con,
            nat_ty,
            &[(vect.vnil, vnil_body), (vect.vcons, vcons_body)],
        );
        // Inside the `vcons` branch, `tail: Vect(Natural, k)` has the type
        // `Vect(Natural, m)` once `k = m` is known: its identity at that type.
        let scrutinee = p.b.var(0);
        let head2 = p.b.type_con(vect.type_con);
        let nat2 = p.b.type_con(p.nat);
        // The motive stands under [m, v, it]: `m` is index 2.
        let m_in_motive = p.b.var(2);
        let motive = p.b.app(head2, &[nat2, m_in_motive]);
        let tail = p.b.var(0);
        let refined =
            p.b.match_on(scrutinee, vect.type_con, motive, &[(vect.vcons, tail)]);
        let v_here = crate::fixture::shift(&mut p.b, v_ty, 1);
        let only_cons = crate::fixture::traced(&mut p.b, only_cons, v_here);
        let with_nil = crate::fixture::traced(&mut p.b, with_nil, v_here);
        let refined = crate::fixture::traced(&mut p.b, refined, v_here);
        let region = Region::new();
        let mut run = Run::of(&region, p);
        run.bind(nat_ty, Mark::Many);
        run.bind(v_ty, Mark::Many);
        findings.note("a_match_where_one_constructor_fits", run.typed(only_cons));
        // A branch for a constructor the indices rule out (`lang.md` 2.6):
        // from source, LUS2003 in `elab/fail/a_branch_that_indices_rule_out`.
        findings.note(
            "a_match_with_a_branch_that_cannot_fit",
            run.refuses(with_nil, Why::Coverage(vect.vnil)),
        );
        findings.note(
            "a_branch_that_reads_what_unification_taught",
            run.typed(refined),
        );
    }
    // A tuple match that binds every field, and a catch-all.
    {
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;
        let x = p.b.binder(Mark::Many, "x", nat_ty);
        let y = p.b.binder(Mark::Many, "y", nat_ty);
        let pair_ty = p.b.tuple_ty(&[x, y]);
        let scrutinee = p.b.var(0);
        let body = p.b.var(1);
        let arms = [Arm {
            ctor: None,
            names: &["x", "y"],
            body,
        }];
        let on_tuple = p.b.match_full(scrutinee, None, "it", nat_ty, &arms, None);
        let scrutinee = p.b.var(0);
        let arms = [Arm {
            ctor: None,
            names: &["x"],
            body,
        }];
        let too_few = p.b.match_full(scrutinee, None, "it", nat_ty, &arms, None);
        let three = p.b.nat_lit(3);
        let zero_body = p.b.ctor(p.zero);
        let other = p.b.nat_lit(9);
        let arms = [Arm {
            ctor: Some(p.zero),
            names: &[],
            body: zero_body,
        }];
        let catch_all =
            p.b.match_full(three, Some(p.nat), "it", nat_ty, &arms, Some(other));
        let region = Region::new();
        let mut run = Run::of(&region, p);
        run.bind(pair_ty, Mark::Many);
        findings.note("a_match_on_a_tuple", run.typed(on_tuple));
        // A tuple branch binds every field (`lang.md` 2.6, 2.13). From
        // source, a pattern that takes fewer fields by position is LUS2008
        // in `elab/fail/too_few_fields_for_a_tuple_pattern`.
        findings.note(
            "a_tuple_branch_that_names_too_few",
            run.refuses(too_few, Why::Malformed),
        );
        findings.note("a_match_with_a_catch_all", run.typed(catch_all));
    }
    // The hypothesis of a branch is read before the branch refines the
    // scrutinee (`lang.md` 2.6): under [f, x], `b = f(x); y = b;
    // match b { zero with (g) => 0, succ(k) with (h) => k }`, where `g` and
    // `h` say `Equal(Natural, e, zero)` and `Equal(Natural, e, successor(k))` with `e` the value
    // `f(x)`, the name `b` or the name `y`. Each is the value `b` had, so
    // both checkers type all three. With `e` the constructor the branch
    // reads, the hypothesis says nothing of `b`, and both refuse it.
    for (case, left_of) in [
        ("a_hypothesis_on_the_value_a_binding_had", 0),
        ("a_hypothesis_that_names_the_binding", 1),
        ("a_hypothesis_that_names_a_binding_that_read_it", 2),
        ("a_hypothesis_on_the_constructor_the_branch_reads", 3),
    ] {
        let mut p = Prelude::new(true);
        let sort = p.b.sort();
        let t_param = p.b.erased("T", sort);
        let t_var = p.b.var(0);
        let left_param = p.b.erased("left", t_var);
        let t_again = p.b.var(1);
        let right_index = p.b.erased("right", t_again);
        let eq =
            p.b.declare_type("Equal", &[t_param, left_param], &[right_index]);
        let left_in_result = p.b.var(0);
        p.b.declare_ctor(eq, "refl", &[], &[left_in_result]);
        p.b.signature
            .builtins_mut()
            .set(Known::PreludeEqual, Found::Type(eq));
        let nat_ty = p.nat_ty;
        let a = p.b.binder(Mark::Many, "a", nat_ty);
        let fun_ty = p.b.pi(&[a], nat_ty);
        // Under [f, x, b, y, k], the side the hypothesis names.
        let left = match left_of {
            0 => {
                let f = p.b.var(4);
                let x = p.b.var(3);
                p.b.app(f, &[x])
            }
            1 => p.b.var(2),
            2 => p.b.var(1),
            _ => {
                let k = p.b.var(0);
                p.successor(k)
            }
        };
        let k = p.b.var(0);
        let succ_k = p.successor(k);
        let eq_head = p.b.type_con(eq);
        let h_ty = p.b.app(eq_head, &[nat_ty, left, succ_k]);
        let h = p.b.erased("h", h_ty);
        // Under [f, x, b, y]: `b` is index 1.
        let scrutinee = p.b.var(1);
        let zero_body = p.b.ctor(p.zero);
        // Under [f, x, b, y, k, h]: `k` is index 1.
        let succ_body = p.b.var(1);
        let on_b = p.b.match_on(
            scrutinee,
            p.nat,
            nat_ty,
            &[(p.zero, zero_body), (p.succ, succ_body)],
        );
        let on_b = p.b.with_hypotheses(on_b, 1, &[h]);
        // The branch `zero` owes `Equal(Natural, e, zero)`, under [f, x, b, y].
        let left_zero = match left_of {
            0 => {
                let f = p.b.var(3);
                let x = p.b.var(2);
                p.b.app(f, &[x])
            }
            1 => p.b.var(1),
            2 => p.b.var(0),
            _ => p.b.ctor(p.zero),
        };
        let zero = p.b.ctor(p.zero);
        let eq_head = p.b.type_con(eq);
        let g_ty = p.b.app(eq_head, &[nat_ty, left_zero, zero]);
        let g = p.b.erased("g", g_ty);
        let on_b = p.b.with_hypotheses(on_b, 0, &[g]);
        // Under [f, x, b]: `b` is index 0.
        let b_again = p.b.var(0);
        let with_y = p.b.let_in("y", nat_ty, b_again, on_b);
        let f = p.b.var(1);
        let x = p.b.var(0);
        let call = p.b.app(f, &[x]);
        let term = p.b.let_in("b", nat_ty, call, with_y);
        let region = Region::new();
        let mut run = Run::of(&region, p);
        run.bind(fun_ty, Mark::Many);
        run.bind(nat_ty, Mark::Many);
        // The constructor the branch reads says nothing of `b`: the core
        // refuses it as it enters the branch (its test
        // `a_solved_branch_owes_exactly_the_eq_of_its_constructor`), and
        // the kernel has to refuse it too.
        if left_of == 3 {
            findings.note(case, run.refuses(term, Why::Mismatch));
            continue;
        }
        let core = core_type_of(&mut run.cx, &mut run.levels, &mut run.locals, term);
        findings.note(
            case,
            core.err()
                .map(|error| format!("the checker refuses with {error:?}")),
        );
        findings.note(case, run.typed(term));
    }
}

// ---- evaluation --------------------------------------------------------------------

fn evaluation(findings: &mut Findings) {
    let mut p = Prelude::new(false);
    let nat_ty = p.nat_ty;
    let x = p.b.binder(Mark::Many, "x", nat_ty);
    let body = p.b.var(0);
    let identity = p.b.lam(&[x], body);
    let two = p.unary(2);
    let identity_of_two = p.b.app(identity, &[two]);
    let zero = p.b.ctor(p.zero);
    let x = p.b.binder(Mark::Many, "x", nat_ty);
    let constant = p.b.lam(&[x], zero);
    let five = p.unary(5);
    let constant_of_five = p.b.app(constant, &[five]);
    let one = p.unary(1);
    let used = p.b.var(0);
    let lets = p.b.let_in("x", nat_ty, one, used);
    let three = p.unary(3);
    let four = p.unary(4);
    let sum = p.call(p.add, &[three, four]);
    let seven = p.unary(7);
    let two = p.unary(2);
    let zero_body = p.b.ctor(p.zero);
    let succ_body = p.b.var(0);
    let predecessor = p.b.match_on(
        two,
        p.nat,
        nat_ty,
        &[(p.zero, zero_body), (p.succ, succ_body)],
    );
    let zero = p.b.ctor(p.zero);
    let one_body = p.unary(1);
    let arms = [Arm {
        ctor: Some(p.succ),
        names: &["k"],
        body: one_body,
    }];
    let other = p.unary(9);
    let catch_all =
        p.b.match_full(zero, Some(p.nat), "it", nat_ty, &arms, Some(other));
    let zero = p.b.ctor(p.zero);
    let body = p.unary(1);
    let arms = [Arm {
        ctor: Some(p.succ),
        names: &["k"],
        body,
    }];
    let no_branch = p.b.match_full(zero, Some(p.nat), "it", nat_ty, &arms, None);
    let pair = p.b.ctor(p.pair_of);
    let nat = p.b.type_con(p.nat);
    let nat_again = p.b.type_con(p.nat);
    let a = p.unary(1);
    let b = p.unary(2);
    let record = p.b.app(pair, &[nat, nat_again, a, b]);
    let second = p.b.name("second");
    let field = p.b.add(Term::Proj(record, 1, second));
    let region = Region::new();
    let mut run = Run::of(&region, p);
    findings.note("the_identity_applied", run.computes(identity_of_two));
    findings.note(
        "a_constant_function_applied",
        run.computes(constant_of_five),
    );
    findings.note("a_let", run.computes(lets));
    findings.note("add_on_unary_numbers", run.computes(sum));
    findings.note("add_is_seven", run.same(0, sum, seven));
    findings.note("a_match_on_a_constructor", run.computes(predecessor));
    findings.note("a_catch_all_taken", run.computes(catch_all));
    findings.note(
        "a_match_with_no_branch_for_its_constructor",
        run.computes(no_branch),
    );
    findings.note("a_field_of_a_record_value", run.computes(field));
}

// ---- conversion --------------------------------------------------------------------

fn conversion(findings: &mut Findings) {
    let mut p = Prelude::new(true);
    literals(&mut p);
    let nat_ty = p.nat_ty;
    // Two lambdas that differ only in their names.
    let x = p.b.binder(Mark::Many, "x", nat_ty);
    let body = p.b.var(0);
    let named_x = p.b.lam(&[x], body);
    let y = p.b.binder(Mark::Many, "y", nat_ty);
    let body = p.b.var(0);
    let other = p.b.lam(&[y], body);
    // A function against its eta expansion, under one variable `f`.
    let f = p.b.var(0);
    let x = p.b.binder(Mark::Many, "x", nat_ty);
    let f_inside = p.b.var(1);
    let x_inside = p.b.var(0);
    let applied = p.b.app(f_inside, &[x_inside]);
    let expanded = p.b.lam(&[x], applied);
    // A binder that differs in its mark.
    let x = p.b.binder(Mark::One, "x", nat_ty);
    let body = p.b.var(0);
    let owned = p.b.lam(&[x], body);
    // `natural_sum(0, n)` and `n` (the rule computes on the left only).
    let zero = p.b.nat_lit(0);
    let n = p.b.var(0);
    let left = p.call(p.add, &[zero, n]);
    let n = p.b.var(0);
    let zero = p.b.nat_lit(0);
    let right = p.call(p.add, &[n, zero]);
    let bare = p.b.var(0);
    // A closed number and the constructors it stands for.
    let three = p.b.nat_lit(3);
    let unary = p.unary(3);
    let four = p.b.nat_lit(4);
    // `natural_sum(2, 3)` and `5`, in binary.
    let two = p.b.nat_lit(2);
    let three_again = p.b.nat_lit(3);
    let sum = p.call(p.add, &[two, three_again]);
    let five = p.b.nat_lit(5);
    // Two calls with convertible arguments.
    let n1 = p.b.var(0);
    let one = p.b.nat_lit(1);
    let first_call = p.call(p.add, &[n1, one]);
    let n2 = p.b.var(0);
    let succ = p.b.ctor(p.succ);
    let zero_ctor = p.b.ctor(p.zero);
    let one_unary = p.b.app(succ, &[zero_ctor]);
    let second_call = p.call(p.add, &[n2, one_unary]);
    // Two tuple types that differ only in their names, and in a mark.
    let a = p.b.binder(Mark::Many, "a", nat_ty);
    let tuple_a = p.b.tuple_ty(&[a]);
    let b = p.b.binder(Mark::Many, "b", nat_ty);
    let tuple_b = p.b.tuple_ty(&[b]);
    let c = p.b.binder(Mark::One, "c", nat_ty);
    let tuple_c = p.b.tuple_ty(&[c]);
    // Two u64 literals.
    let seven = p.b.u64_lit(7);
    let seven_again = p.b.u64_lit(7);
    let eight = p.b.u64_lit(8);
    let region = Region::new();
    let mut run = Run::of(&region, p);
    findings.note(
        "two_lambdas_that_differ_in_names",
        run.same(0, named_x, other),
    );
    findings.note("a_function_and_its_eta_expansion", run.same(1, f, expanded));
    findings.note(
        "a_binder_that_differs_in_its_mark",
        run.same(0, named_x, owned),
    );
    findings.note("add_of_zero_on_the_left", run.same(1, left, bare));
    findings.note("add_of_zero_on_the_right", run.same(1, right, bare));
    findings.note(
        "a_closed_number_and_its_constructors",
        run.same(0, three, unary),
    );
    findings.note("two_different_numbers", run.same(0, three, four));
    findings.note("a_sum_in_binary", run.same(0, sum, five));
    findings.note(
        "two_calls_with_convertible_arguments",
        run.same(1, first_call, second_call),
    );
    findings.note(
        "two_tuple_types_that_differ_in_names",
        run.same(0, tuple_a, tuple_b),
    );
    findings.note(
        "two_tuple_types_that_differ_in_a_mark",
        run.same(0, tuple_a, tuple_c),
    );
    findings.note("two_equal_words", run.same(0, seven, seven_again));
    findings.note("two_different_words", run.same(0, seven, eight));
}

// ---- the passes over whole programs -----------------------------------------------

/// A program the checker's pass refuses, and the kernel with the answers the
/// checker gave: it must refuse too. `globals` are checked in order.
fn refused_by_both(
    findings: &mut Findings,
    case: &str,
    cx: &Cx,
    info: &CheckInfo,
    globals: &[GlobalId],
    core_refuses: bool,
    names: &Builder,
) {
    // `self` is the name of the value of a some-type (`lang.md` 2.3).
    let some_value = |name| names.text(name) == SOME_VALUE;
    // The definition named `main` is `main` (`lang.md` 4.2).
    let mains: Vec<GlobalId> = globals
        .iter()
        .copied()
        .filter(|id| {
            let decl = cx.signature().global(*id);
            decl.is_some_and(|decl| names.text(decl.name) == "main")
        })
        .collect();
    let kernel = lus_kernel::check_program(
        cx.store(),
        cx.signature(),
        info,
        globals,
        &some_value,
        &mains,
    );
    match (core_refuses, kernel) {
        (true, Err(_)) | (false, Ok(())) => {}
        (true, Ok(())) => {
            findings.note(case, Some("the checker refuses, the kernel accepts".into()))
        }
        (false, Err(refusals)) => findings.note(
            case,
            Some(format!(
                "the checker accepts, the kernel refuses with {:?}",
                refusals[0].why
            )),
        ),
    }
}

/// The runtime data of the programs below: `u64`, `FixedInteger(.Unsigned, .Bits64)`
/// as `fixed_integers.lus` defines it, and
/// `plus: function (a: u64, b: u64) -> u64`, which uses each argument once.
/// A `Natural` is of class `ghost` (`lang.md` 4.3) and is no runtime data.
struct Words {
    word: GlobalId,
    plus: GlobalId,
}

fn words(p: &mut Prelude) -> Words {
    let word = p.b.integers();
    let word_ty = p.b.global(word);
    let a = p.b.binder(Mark::Many, "a", word_ty);
    let b = p.b.binder(Mark::Many, "b", word_ty);
    let plus_ty = p.b.pi(&[a, b], word_ty);
    let plus = p.b.declare_global(
        "plus",
        plus_ty,
        None,
        Unfold::Transparent,
        GlobalKind::Extern,
    );
    Words { word, plus }
}

/// `function (m x: u64) -> u64 { body }` as the global `f`, with the body
/// written by `body` under [x].
fn one_function(
    mark: Mark,
    body: impl FnOnce(&mut Prelude, &Words) -> TermId,
) -> (Prelude, GlobalId, Vec<GlobalId>) {
    let mut p = Prelude::new(true);
    let words = words(&mut p);
    let word_ty = p.b.global(words.word);
    let x = p.b.binder(mark, "x", word_ty);
    let ty = p.b.pi(&[x], word_ty);
    let inner = body(&mut p, &words);
    let value = p.b.lam(&[x], inner);
    let f = p.b.define("f", ty, value);
    // A binder declared `linear` makes `f` an action (`lang.md` 1.3, rule 6).
    if mark == Mark::One {
        p.b.signature
            .set_action(f)
            .unwrap_or_else(|_| panic!("the signature does not hold `f`"));
    }
    let globals = vec![p.add, f];
    (p, f, globals)
}

/// `Coin = tracked type { Coin }` and `join: function (a: Coin, b: Coin)
/// -> Coin`, an external that takes two tokens and so is an action by its type
/// (rule 6 of `lang.md` 1.3).
fn coins(p: &mut Prelude) -> (TypeConId, GlobalId) {
    let coin = p.b.declare_type_of("Coin", &[], &[], Some(Class::Tracked));
    p.b.declare_ctor(coin, "Coin", &[], &[]);
    let coin_ty = p.b.type_con(coin);
    let a = p.b.written(Written::None, "a", coin_ty);
    let b = p.b.written(Written::None, "b", coin_ty);
    let ty = p.b.pi(&[a, b], coin_ty);
    let join =
        p.b.declare_global("join", ty, None, Unfold::Transparent, GlobalKind::Extern);
    (coin, join)
}

/// [`answers`], with the actions the checker finds over `globals` written to
/// the signature.
fn acting(cx: &mut Cx, add: GlobalId, globals: &[GlobalId]) -> CheckInfo {
    let info = answers(cx, add);
    for id in globals {
        lus_core::check::action::fill_actions(cx, &[*id]).unwrap_or_else(|error| panic!("{error}"));
    }
    info
}

/// The checker's usage pass over the bodies of `globals` that run, each
/// under its declared type, which says at which class its result is held:
/// true when it refuses one. An erased body is not counted at runtime
/// (`lang.md` 1.2).
fn usage_refuses(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    globals: &[GlobalId],
) -> bool {
    use lus_core::check::usage::check_global;
    let mut refuses = false;
    for id in globals {
        if info.erased.get(id.index() as usize) == Some(&lus_term::check::Kind::Erased) {
            continue;
        }
        let errors = check_global(cx, levels, info, *id).unwrap_or_else(|error| panic!("{error}"));
        refuses |= !errors.is_empty();
    }
    refuses
}

fn passes(findings: &mut Findings) {
    // Usage: an owned parameter used twice, once, and not at all.
    let cases: [(&str, Mark, u32); 4] = [
        ("an_owned_name_used_twice", Mark::One, 2),
        ("an_owned_name_used_once", Mark::One, 1),
        ("an_owned_name_never_used", Mark::One, 0),
        ("a_copyable_name_used_twice", Mark::Many, 2),
    ];
    for (case, mark, uses) in cases {
        let (mut p, _, globals) = one_function(mark, |p, words| match uses {
            0 => p.b.u64_lit(0),
            1 => p.b.var(0),
            _ => {
                let a = p.b.var(0);
                let b = p.b.var(0);
                p.call(words.plus, &[a, b])
            }
        });
        let add = p.add;
        let mut levels = p.b.level_graph();
        let region = Region::new();
        let mut cx = p.b.take_cx(&region);
        let mut info = answers(&cx, add);
        let core_refuses = usage_refuses(&mut cx, &mut levels, &mut info, &globals);
        refused_by_both(findings, case, &cx, &info, &globals, core_refuses, &p.b);
    }

    // Usage of what is erased: a runtime `match` on a ghost boolean, which
    // has two constructors, against the same on a runtime one.
    for (case, erased) in [
        ("a_runtime_match_on_an_erased_boolean", true),
        ("a_runtime_match_on_a_copyable_boolean", false),
    ] {
        let mut p = Prelude::new(true);
        let words = words(&mut p);
        let boolean = p.b.declare_type_of("Bool", &[], &[], Some(Class::Many));
        let yes = p.b.declare_ctor(boolean, "yes", &[], &[]);
        let no = p.b.declare_ctor(boolean, "no", &[], &[]);
        let mark = if erased { Mark::Erased } else { Mark::Many };
        let bool_ty = p.b.type_con(boolean);
        let x = p.b.binder(mark, "x", bool_ty);
        let word_ty = p.b.global(words.word);
        let ty = p.b.pi(&[x], word_ty);
        let scrutinee = p.b.var(0);
        let yes_body = p.b.u64_lit(0);
        let no_body = p.b.u64_lit(1);
        let body = p.b.match_on(
            scrutinee,
            boolean,
            word_ty,
            &[(yes, yes_body), (no, no_body)],
        );
        let value = p.b.lam(&[x], body);
        let f = p.b.define("f", ty, value);
        let globals = [p.add, f];
        let add = p.add;
        let mut levels = p.b.level_graph();
        let region = Region::new();
        let mut cx = p.b.take_cx(&region);
        let mut info = answers(&cx, add);
        let core_refuses = usage_refuses(&mut cx, &mut levels, &mut info, &globals);
        refused_by_both(findings, case, &cx, &info, &globals, core_refuses, &p.b);
    }
    for (case, erased) in [
        ("a_runtime_mention_of_an_erased_definition", true),
        ("a_runtime_mention_of_a_definition_that_runs", false),
    ] {
        // `e = <0> function (y: u64) -> u64 { y };` and `f = function (x:
        // u64) -> u64 { e(x) }`: a `0 function` is erased (`lang.md` 1.2).
        let mut p = Prelude::new(true);
        let words = words(&mut p);
        let word_ty = p.b.global(words.word);
        let y = p.b.binder(Mark::Many, "y", word_ty);
        let class = if erased {
            PiClass::Zero
        } else {
            PiClass::Computed
        };
        let e_ty = p.b.pi_of(&[y], word_ty, class);
        let y_use = p.b.var(0);
        let e_value = p.b.lam(&[y], y_use);
        let e = p.b.define("e", e_ty, e_value);
        let x = p.b.binder(Mark::Many, "x", word_ty);
        let ty = p.b.pi(&[x], word_ty);
        let x_use = p.b.var(0);
        let body = p.call(e, &[x_use]);
        let value = p.b.lam(&[x], body);
        let f = p.b.define("f", ty, value);
        let add = p.add;
        let mut levels = p.b.level_graph();
        let region = Region::new();
        let mut cx = p.b.take_cx(&region);
        let mut info = answers(&cx, add);
        info.erased[e.index() as usize] = match erased {
            true => lus_term::check::Kind::Erased,
            false => lus_term::check::Kind::Runs,
        };
        let core_refuses = usage_refuses(&mut cx, &mut levels, &mut info, &[f]);
        refused_by_both(findings, case, &cx, &info, &[add, e, f], core_refuses, &p.b);
    }

    // Tokens: `Coin = tracked type { Coin }`, `join: function (a: Coin, b:
    // Coin) -> Coin`, and `f = function (c: Coin) -> Coin` that gives `c`
    // once, or joins it with itself. A binder of a type of class `tracked`
    // is used once, and writes no mark (`lang.md` 1.1, 1.2).
    for (case, twice) in [
        ("a_tracked_token_used_twice", true),
        ("a_tracked_token_used_once", false),
    ] {
        let mut p = Prelude::new(true);
        let (coin, join) = coins(&mut p);
        let coin_ty = p.b.type_con(coin);
        let c = p.b.written(Written::None, "c", coin_ty);
        let ty = p.b.pi(&[c], coin_ty);
        let body = match twice {
            true => {
                let (a, b) = (p.b.var(0), p.b.var(0));
                p.call(join, &[a, b])
            }
            false => p.b.var(0),
        };
        let value = p.b.lam(&[c], body);
        let f = p.b.define("f", ty, value);
        let globals = [p.add, join, f];
        let add = p.add;
        let mut levels = p.b.level_graph();
        let region = Region::new();
        let mut cx = p.b.take_cx(&region);
        let mut info = acting(&mut cx, add, &globals);
        let core_refuses = usage_refuses(&mut cx, &mut levels, &mut info, &globals);
        refused_by_both(findings, case, &cx, &info, &globals, core_refuses, &p.b);
    }

    // Actions in a type: `join` takes tokens, so a call of it is no term
    // (rule 6 of `lang.md` 1.3). With `external Holds: function (c: ghost Coin)
    // -> ghost Type`, `same = function (c: ghost Coin) -> ghost Type { Holds(<it>) }`
    // is erased, and a call of `join` there is refused, where `c` itself is
    // a term.
    for (case, calls) in [
        ("a_call_of_an_action_in_a_type", true),
        ("a_variable_in_the_same_type", false),
    ] {
        let mut p = Prelude::new(true);
        let (coin, join) = coins(&mut p);
        let coin_ty = p.b.type_con(coin);
        let c = p.b.binder(Mark::Erased, "c", coin_ty);
        let sort = p.b.sort_of(SortClass::Zero);
        let ty = p.b.pi(&[c], sort);
        let left = match calls {
            true => {
                let (a, b) = (p.b.var(0), p.b.var(0));
                p.call(join, &[a, b])
            }
            false => p.b.var(0),
        };
        let held = p.b.binder(Mark::Erased, "c", coin_ty);
        let sort = p.b.sort_of(SortClass::Zero);
        let holds_ty = p.b.pi(&[held], sort);
        let holds = p.b.declare_global(
            "Holds",
            holds_ty,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );
        let body = p.call(holds, &[left]);
        let value = p.b.lam(&[c], body);
        let same = p.b.define("same", ty, value);
        let globals = [p.add, join, holds, same];
        let add = p.add;
        let region = Region::new();
        let mut cx = p.b.take_cx(&region);
        let mut info = acting(&mut cx, add, &globals);
        for id in [holds, same] {
            if let Some(entry) = info.erased.get_mut(id.index() as usize) {
                *entry = lus_term::check::Kind::Erased;
            }
        }
        let core_refuses =
            lus_core::check::action::call_in_erased(&cx, &Locals::new(&region), value, 0)
                .unwrap_or_else(|error| panic!("{error}"))
                .is_some();
        refused_by_both(findings, case, &cx, &info, &globals, core_refuses, &p.b);
    }

    // Recursion: `f(x) = f(x)` is not structural, `f(x) = match x { zero =>
    // zero, succ(k) => f(k) }` is. `f` returns a `Natural`, so it is erased.
    for (case, structural) in [
        ("a_call_on_the_parameter_itself", false),
        ("a_call_on_a_piece_of_the_parameter", true),
    ] {
        let mut p = Prelude::new(true);
        let nat_ty = p.nat_ty;
        let x = p.b.binder(Mark::Many, "x", nat_ty);
        let ty = p.b.pi(&[x], nat_ty);
        let f =
            p.b.declare_global("f", ty, None, Unfold::Transparent, GlobalKind::Def);
        let body = if structural {
            let scrutinee = p.b.var(0);
            let zero_body = p.b.ctor(p.zero);
            let k = p.b.var(0);
            let call = p.call(f, &[k]);
            p.b.match_on(
                scrutinee,
                p.nat,
                nat_ty,
                &[(p.zero, zero_body), (p.succ, call)],
            )
        } else {
            let x = p.b.var(0);
            p.call(f, &[x])
        };
        let value = p.b.lam(&[x], body);
        let _ = p.b.signature.set_global_body(f, value);
        let levels = p.b.level_graph();
        let region = Region::new();
        let mut cx = p.b.take_cx(&region);
        let mut levels = levels;
        let errors = lus_core::check::recursion::check_globals(&mut cx, &mut levels, &[f])
            .unwrap_or_else(|error| panic!("{error}"));
        let mut info = answers(&cx, p.add);
        info.erased[f.index() as usize] = lus_term::check::Kind::Erased;
        refused_by_both(
            findings,
            case,
            &cx,
            &info,
            &[p.add, f],
            !errors.is_empty(),
            &p.b,
        );
    }

    // Ending: a definition with an unbounded loop, with the table the
    // checker fills and with the table turned over.
    for (case, turned) in [
        ("an_unbounded_loop_in_the_table", false),
        ("an_unbounded_loop_said_to_end", true),
    ] {
        let mut p = Prelude::new(true);
        let words = words(&mut p);
        let word_ty = p.b.global(words.word);
        let i = p.b.binder(Mark::Many, "i", word_ty);
        let itself = p.b.var(0);
        let i_use = p.b.var(1);
        let body = p.b.app(itself, &[i_use]);
        let fix =
            p.b.fix_of_kind("spin", FixKind::Loop, &[i], word_ty, body, Unfold::Opaque);
        let zero = p.b.u64_lit(0);
        let value = p.b.app(fix, &[zero]);
        let g = p.b.define("g", word_ty, value);
        let region = Region::new();
        let cx = p.b.take_cx(&region);
        let mut info = answers(&cx, p.add);
        lus_core::check::ends::fill_may_not_end(&cx, &[p.add], &mut info)
            .unwrap_or_else(|error| panic!("{error}"));
        lus_core::check::ends::fill_may_not_end(&cx, &[g], &mut info)
            .unwrap_or_else(|error| panic!("{error}"));
        let core_says = lus_core::check::ends::global_may_not_end(&info, g);
        if !core_says {
            findings.note(case, Some("the checker says the loop ends".into()));
        }
        if turned {
            info.may_not_end[g.index() as usize] = false;
        }
        refused_by_both(findings, case, &cx, &info, &[p.add, g], turned, &p.b);
    }

    // Positivity: a type left of an arrow in its own field, and as the
    // result.
    for (case, broken) in [
        ("a_type_left_of_an_arrow_in_its_own_field", true),
        ("a_type_as_the_result_of_a_function_in_its_own_field", false),
    ] {
        let mut p = Prelude::new(true);
        let own = p.b.declare_type("Own", &[], &[]);
        let own_ty = p.b.type_con(own);
        let nat_ty = p.nat_ty;
        let (domain, codomain) = if broken {
            (own_ty, nat_ty)
        } else {
            (nat_ty, own_ty)
        };
        let x = p.b.binder(Mark::Many, "x", domain);
        let field_ty = p.b.pi(&[x], codomain);
        let f = p.b.binder(Mark::Many, "f", field_ty);
        let _ = p.b.declare_ctor(own, "own", &[f], &[]);
        let sort = p.b.sort();
        let body = p.b.type_con(own);
        let g = p.b.define("Own", sort, body);
        let region = Region::new();
        let cx = p.b.take_cx(&region);
        let mut info = answers(&cx, p.add);
        info.erased[g.index() as usize] = lus_term::check::Kind::Erased;
        let mut errors = lus_core::check::positivity::check(&cx, &[p.nat], &mut info)
            .unwrap_or_else(|error| panic!("{error}"));
        errors.extend(
            lus_core::check::positivity::check(&cx, &[p.pair], &mut info)
                .unwrap_or_else(|error| panic!("{error}")),
        );
        errors.extend(
            lus_core::check::positivity::check(&cx, &[own], &mut info)
                .unwrap_or_else(|error| panic!("{error}")),
        );
        refused_by_both(
            findings,
            case,
            &cx,
            &info,
            &[p.add, g],
            !errors.is_empty(),
            &p.b,
        );
    }
}

#[test]
fn the_kernel_agrees_with_the_checker_on_its_terms() {
    let mut findings = Findings(Vec::new());
    lus_testkit::with_big_stack(|| {
        typing(&mut findings);
        matching(&mut findings);
        evaluation(&mut findings);
        conversion(&mut findings);
        passes(&mut findings);
    });
    assert!(findings.0.is_empty(), "disagreements: {:#?}", findings.0);
    let _ = CoreError::Malformed;
}
