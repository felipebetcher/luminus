//! Going back to a checkpoint of the context: a definition elaborated from
//! one checkpoint twice gets the same core both times, an error of the first
//! attempt is gone after the rewind, and a definition elaborated after a rewind
//! finds no trace of the one before it.
//!
//! Each test elaborates a whole file first, and then elaborates the value of
//! one of its definitions again by hand, the way the top level does, so that
//! what is compared is the state of the context and nothing else.

use crate::elab_lib;
use lus_core::ids::{Lvl, Mark, Origin, TermId};
use lus_core::integer::IntegerType;
use lus_core::library::Known;
use lus_core::print::PrintOptions;
use lus_core::term::Term;
use lus_core::value::Value;
use lus_core::zonk::zonk;
use lus_diag::diagnostic::Diagnostic;
use lus_elab::ctx::{Ctx, Definition, Position};
use lus_elab::error::Elab;
use lus_elab::items::ItemRef;
use lus_elab::session::Session;
use lus_elab::top::{self, Elaboration};
use lus_elab::{check, infer};
use lus_syntax::ast::{ExprId, Stmt};
use lus_syntax::intern::Symbol;

/// The functions the definitions below call: `id` has an implicit argument,
/// which each call leaves to an unknown, and `first`, an erased callee, a
/// positional one, which a
/// `_` can stand for.
const FUNCTIONS: &str = "\
public id = function (T: Type, x: T) -> T { x };
public first = ghost function (T: Type, n: Natural) -> Natural { n };
";

/// The names of the constructors of `Natural` and `Unit`, which nothing of the
/// source writes, so they are put in the interner before the run.
struct Ctors {
    zero: Symbol,
    succ: Symbol,
    unit: Symbol,
}

/// A session over `main.lus`, with the names of the constructors made.
fn session(text: &str) -> (Session, Ctors) {
    let mut session = elab_lib::session(&[("main.lus", text)]);
    let ctors = Ctors {
        zero: session.interner.intern("zero"),
        succ: session.interner.intern("successor"),
        unit: session.interner.intern("unit"),
    };
    (session, ctors)
}

/// A run over `main.lus`, with `Natural` and `Unit` behind their axioms.
fn elaborated<'s>(session: &'s Session, ctors: &Ctors) -> Elaboration<'s, 'static> {
    let (zero, succ, unit) = (ctors.zero, ctors.succ, ctors.unit);
    top::elaborate_with(session, move |ctx| {
        elab_lib::with_nat(ctx, zero, succ);
        elab_lib::with_unit(ctx, unit);
    })
}

/// One definition of `main.lus`: its item, the statement it is, and its value.
struct Target {
    item: ItemRef,
    statement: u32,
    value: ExprId,
}

/// The definition of that name in `main.lus`.
fn target(session: &Session, name: &str) -> Target {
    let module = session.module_by_name("main").expect("the module main");
    let items = session.items(module);
    let (index, item) = items
        .iter()
        .enumerate()
        .find(|(_, item)| session.interner.get(item.name.sym) == name)
        .expect("the definition");
    let ast = &session.module(module).expect("its tree").ast;
    let statement = ast
        .stmt_list(ast.top)
        .iter()
        .position(|stmt| *stmt == item.definition)
        .expect("the statement");
    let Stmt::Def {
        value: Some(value), ..
    } = *ast.stmt(item.definition)
    else {
        panic!("not a definition with a value");
    };
    Target {
        item: ItemRef {
            module,
            index: u32::try_from(index).expect("an index"),
        },
        statement: u32::try_from(statement).expect("an index"),
        value,
    }
}

/// Starts the definition the way the top level does.
fn begin(ctx: &mut Ctx<'_, '_>, session: &Session, target: &Target) {
    let item = &session.items(target.item.module)[target.item.index as usize];
    ctx.set_module(target.item.module);
    ctx.set_statement(target.statement);
    let name = ctx.name(item.name.sym);
    let loc = ctx.loc_of_span(item.name.span);
    let global = ctx.global_of_item(target.item);
    ctx.begin_definition(Definition {
        item: target.item,
        sym: item.name.sym,
        name,
        loc,
        global,
    });
}

/// The value of the definition, checked against a type when one is given and
/// inferred otherwise, and the end of the definition: the core with every
/// solved unknown written out, as the top level stores it.
fn value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    target: &Target,
    expected: Option<&Value<'r>>,
) -> Elab<'r, TermId> {
    let term = match expected {
        Some(expected) => check(ctx, target.value, expected)?,
        None => infer(ctx, target.value)?.0,
    };
    ctx.end_of_definition()?;
    Ok(zonk(ctx.cx_mut(), Lvl(0), term)?)
}

/// The same, as the core is printed, or the diagnostic of the error.
fn attempt<'r>(
    ctx: &mut Ctx<'_, 'r>,
    target: &Target,
    expected: Option<&Value<'r>>,
) -> Result<Core, Diagnostic> {
    match value(ctx, target, expected) {
        Ok(term) => Ok(Core {
            term,
            text: ctx.print_with(term, &[], PrintOptions::verbose()),
        }),
        Err(error) => {
            let loc = ctx.definition_loc();
            Err(ctx.diagnostic(&error, loc).expect("a diagnostic"))
        }
    }
}

/// What the elaborator gave, or a test that fails saying what was asked for.
fn done<T>(result: Elab<T>, what: &str) -> T {
    match result {
        Ok(value) => value,
        Err(_) => panic!("the elaborator gave no {what}"),
    }
}

/// A core term, by its id and as it is printed.
#[derive(PartialEq, Eq, Debug)]
struct Core {
    term: TermId,
    text: String,
}

/// Everything a definition leaves in the context that the next one could
/// see, as counts and texts that a test compares.
#[derive(PartialEq, Eq, Debug)]
struct Trace {
    terms: u32,
    metas: u32,
    solved: Vec<bool>,
    levels: (u32, u32),
    globals: u32,
    type_cons: u32,
    hole_sites: usize,
    found_holes: usize,
    waiting: usize,
    deferred: usize,
    locals: usize,
    defs: u32,
    definition: Option<String>,
    meta_base: u32,
}

fn trace(ctx: &Ctx<'_, '_>) -> Trace {
    let metas = ctx.cx().metas();
    Trace {
        terms: ctx.cx().store().term_count(),
        metas: metas.count(),
        solved: (0..metas.count())
            .map(|at| metas.is_solved(lus_core::ids::MetaId::new(at)))
            .collect(),
        levels: (ctx.levels().level_count(), ctx.levels().edge_count()),
        globals: ctx.cx().signature().global_count(),
        type_cons: ctx.cx().signature().type_con_count(),
        hole_sites: ctx.hole_sites().len(),
        found_holes: ctx.found_holes().len(),
        waiting: ctx.unifier().postponed(),
        deferred: ctx.deferred_casts(),
        locals: ctx.locals_len(),
        defs: ctx.cx().def_count(),
        definition: ctx.definition().map(|found| ctx.text_of(found.name)),
        meta_base: ctx.meta_base(),
    }
}

/// The type `Natural`, as the elaborator reads it.
fn nat<'r>(ctx: &mut Ctx<'_, 'r>, session: &Session) -> Value<'r> {
    type_named(ctx, session, "Natural")
}

/// The type `Unit`, as the elaborator reads it.
fn unit<'r>(ctx: &mut Ctx<'_, 'r>, session: &Session) -> Value<'r> {
    type_named(ctx, session, "Unit")
}

/// A type of the prelude by its name: the value of the global its item
/// declares.
fn type_named<'r>(ctx: &mut Ctx<'_, 'r>, session: &Session, name: &str) -> Value<'r> {
    let module = session.module_by_name("std.prelude").expect("the prelude");
    let index = session
        .items(module)
        .iter()
        .position(|item| session.interner.get(item.name.sym) == name)
        .expect("the type");
    let item = ItemRef {
        module,
        index: u32::try_from(index).expect("an index"),
    };
    let global = ctx.global_of_item(item).expect("its global");
    let body = ctx
        .cx()
        .signature()
        .global(global)
        .and_then(|decl| decl.body)
        .expect("its body");
    done(ctx.eval(body), "its value")
}

#[test]
fn a_definition_elaborated_twice_from_one_checkpoint_gives_the_same_core() {
    let (session, ctors) = session(&format!(
        "{FUNCTIONS}public two = function (n: Natural) -> Natural {{ id(x = .successor(id(x = .successor(n)))) }};\n"
    ));
    let mut run = elaborated(&session, &ctors);
    assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
    let two = target(&session, "two");
    let ctx = run.ctx_mut();
    begin(ctx, &session, &two);
    let at = trace(ctx);
    let checkpoint = ctx.checkpoint();
    let first = attempt(ctx, &two, None).expect("the first attempt passes");
    let after_first = trace(ctx);
    // The attempt did make unknowns and solve them: there is something to
    // take back.
    assert!(after_first.metas > at.metas, "{after_first:?}");
    ctx.rewind(checkpoint);
    assert_eq!(trace(ctx), at);
    let second = attempt(ctx, &two, None).expect("the second attempt passes");
    // The store was cut back, so even the ids are the ones of the first time.
    assert_eq!(first, second);
    assert_eq!(trace(ctx), after_first);
    assert!(
        first
            .text
            .contains("id(Natural, successor(id(Natural, successor(n))))"),
        "{}",
        first.text
    );
    ctx.end_definition();
}

#[test]
fn an_error_of_the_first_attempt_is_gone_after_the_rewind() {
    let (session, ctors) = session(&format!(
        "{FUNCTIONS}public two: Natural = id(x = .successor(.zero));\n"
    ));
    let mut run = elaborated(&session, &ctors);
    assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
    let two = target(&session, "two");
    let ctx = run.ctx_mut();
    begin(ctx, &session, &two);
    let at = trace(ctx);
    let checkpoint = ctx.checkpoint();
    // Against `Unit` the unknown of `id` is solved with `Unit` and the
    // constructor is not one of it: the first attempt fails.
    let wrong = unit(ctx, &session);
    let failed = attempt(ctx, &two, Some(&wrong)).expect_err("the first attempt fails");
    assert_eq!(failed.code.to_string(), "LUS2024");
    assert_ne!(trace(ctx), at);
    ctx.rewind(checkpoint);
    assert_eq!(trace(ctx), at);
    // Against `Natural` the same value passes, and no unknown the first attempt
    // solved with `Unit` is still solved.
    let right = nat(ctx, &session);
    let passed = attempt(ctx, &two, Some(&right)).expect("the second attempt passes");
    assert!(
        passed.text.contains("id(Natural, successor(zero))"),
        "{}",
        passed.text
    );
    assert!(
        ctx.found_holes().iter().all(|hole| hole.error.is_none()),
        "no hole is left undecided"
    );
    ctx.end_definition();
}

#[test]
fn a_definition_after_a_rewind_finds_no_trace_of_the_one_before() {
    let (session, ctors) = session(&format!(
        "{FUNCTIONS}\
public bad: Natural = first(_, id(x = .zero));
public good: Natural = id(x = .successor(.zero));
"
    ));
    let mut run = elaborated(&session, &ctors);
    // `bad` leaves the `_` of its type argument open: its one error.
    let codes: Vec<String> = run
        .diagnostics()
        .iter()
        .map(|diag| diag.code.to_string())
        .collect();
    assert_eq!(codes.len(), 1, "{codes:?}");
    let bad = target(&session, "bad");
    let good = target(&session, "good");
    let ctx = run.ctx_mut();
    let right = nat(ctx, &session);

    // `good` alone, from a checkpoint taken before any definition began.
    let at = trace(ctx);
    let checkpoint = ctx.checkpoint();
    begin(ctx, &session, &good);
    let alone = attempt(ctx, &good, Some(&right)).expect("good passes");
    ctx.end_definition();
    let after_alone = trace(ctx);
    ctx.rewind(checkpoint);
    assert_eq!(trace(ctx), at);

    // `bad` first, which makes a hole, unknowns, levels and an error, then a
    // rewind, then `good`.
    let checkpoint = ctx.checkpoint();
    begin(ctx, &session, &bad);
    let failed = attempt(ctx, &bad, Some(&right)).expect_err("bad fails");
    assert_eq!(failed.code.to_string(), codes[0]);
    let after_bad = trace(ctx);
    assert!(after_bad.hole_sites > at.hole_sites, "{after_bad:?}");
    assert!(after_bad.metas > at.metas, "{after_bad:?}");
    ctx.end_definition();
    ctx.rewind(checkpoint);
    assert_eq!(trace(ctx), at);
    begin(ctx, &session, &good);
    let after = attempt(ctx, &good, Some(&right)).expect("good passes");
    ctx.end_definition();
    assert_eq!(after, alone);
    assert_eq!(trace(ctx), after_alone);
}

#[test]
fn a_rewind_takes_back_a_global_and_the_type_given_to_an_older_one() {
    let (session, ctors) = session(&format!(
        "{FUNCTIONS}public two: Natural = id(x = .successor(.zero));\n"
    ));
    let mut run = elaborated(&session, &ctors);
    assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
    let two = target(&session, "two");
    let ctx = run.ctx_mut();
    let global = ctx.global_of_item(two.item).expect("the global of two");
    let decl = *ctx
        .cx()
        .signature()
        .global(global)
        .expect("its declaration");
    let checkpoint = ctx.checkpoint();
    // What a definition does to the top level: a global of its own, and a
    // type written out again on one that was there.
    let other = ctx.declare_item(two.item, decl.name, decl.ty, decl.kind);
    assert_eq!(ctx.global_of_item(two.item), Some(other));
    let ty = ctx.cx().store().term_count();
    let ty = ctx.add(
        Term::Integer(IntegerType::U64, u64::from(ty)),
        Origin::CHECKER,
    );
    ctx.cx_mut()
        .signature_mut()
        .set_global_ty(global, ty)
        .expect("a type");
    ctx.rewind(checkpoint);
    assert_eq!(ctx.global_of_item(two.item), Some(global));
    assert_eq!(ctx.item_of_global(other), None);
    assert_eq!(ctx.cx().signature().global(global), Some(&decl));
    assert_eq!(ctx.cx().signature().global(other), None);
}

#[test]
fn a_rewind_puts_back_the_equations_that_waited_and_the_unknowns_they_solved() {
    let (session, ctors) = session(&format!(
        "{FUNCTIONS}public step = function (n: Natural) -> Natural {{ .successor(n) }};\n"
    ));
    let mut run = elaborated(&session, &ctors);
    assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
    let step = target(&session, "step");
    let ctx = run.ctx_mut();
    begin(ctx, &session, &step);
    let global = ctx.global_of_item(step.item).expect("the global of step");
    let origin = Origin::CHECKER;
    let outer = ctx.checkpoint();
    let at_outer = trace(ctx);
    // `?f : function (n: Natural) -> Natural`, and `?f(zero) = successor(zero)`, which is
    // no pattern: the equation waits.
    let ty = done(lus_elab::expr::global_type(ctx, global), "its type");
    let (_, f) = done(ctx.fresh_meta(&ty, origin), "an unknown");
    let Value::Flex(meta, _) = f else {
        panic!("an unknown stands for itself");
    };
    let zero = constructor(ctx, "zero", Vec::new());
    let one = constructor(ctx, "successor", vec![zero]);
    let applied =
        lus_core::eval::apply(ctx.cx(), f, ctx.cx().region().run([zero])).expect("an application");
    assert!(ctx.unify(origin, &applied, &one).is_ok());
    assert_eq!(ctx.unifier().postponed(), 1, "the equation waits");
    let inner = ctx.checkpoint();
    let at_inner = trace(ctx);
    // `?f = step` solves the unknown, which is older than the inner
    // checkpoint, and the end of the definition takes the equation off.
    let term = ctx.add(Term::Global(global), origin);
    let step_value = done(ctx.eval(term), "the value of step");
    assert!(ctx.unify(origin, &f, &step_value).is_ok());
    assert!(ctx.end_of_definition().is_ok());
    assert!(ctx.cx().metas().is_solved(meta));
    assert_eq!(ctx.unifier().postponed(), 0);
    ctx.rewind(inner);
    assert_eq!(trace(ctx), at_inner);
    assert!(!ctx.cx().metas().is_solved(meta));
    assert_eq!(ctx.unifier().postponed(), 1, "the equation waits again");
    ctx.rewind(outer);
    assert_eq!(trace(ctx), at_outer);
    assert_eq!(ctx.unifier().postponed(), 0);
    ctx.end_definition();
}

/// The search for a token keeps what it read under a local, once the type
/// of the local holds no unknown (`lang.md` 4.6). A rewind takes the
/// solution of the unknown back, and what was read with it.
#[test]
fn a_rewind_forgets_what_the_search_read_of_a_token_after_the_checkpoint() {
    let (session, ctors) = session(&format!(
        "{FUNCTIONS}public step = function (n: Natural) -> Natural {{ .successor(n) }};\n"
    ));
    let mut run = elaborated(&session, &ctors);
    assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
    let step = target(&session, "step");
    let ctx = run.ctx_mut();
    begin(ctx, &session, &step);
    let origin = Origin::CHECKER;
    let nat = nat(ctx, &session);
    let unit = unit(ctx, &session);
    let holds = |ctx: &mut Ctx<'_, 'static>, ty: &Value<'static>| {
        done(lus_elab::tokens::holds(ctx, ty), "a search")
    };
    // A token whose type is an unknown answers no request.
    let (_, ty) = done(ctx.fresh_type_meta(origin), "an unknown type");
    ctx.set_position(Position::Runtime);
    let name = ctx.no_name();
    ctx.push_bound(None, name, ty, Some(Mark::Tracked));
    assert!(!holds(ctx, &unit));
    let before = ctx.checkpoint();
    // The unknown is `Unit`: the token is read as one, twice, and the
    // second request reads what the first kept.
    assert!(ctx.unify(origin, &ty, &unit).is_ok());
    assert!(holds(ctx, &unit));
    assert!(holds(ctx, &unit));
    assert!(!holds(ctx, &nat));
    // After the rewind the unknown is `Natural`: a search that still read the
    // token as a `Unit` would not offer it to a request for a `Natural`.
    ctx.rewind(before);
    assert!(!holds(ctx, &unit));
    assert!(ctx.unify(origin, &ty, &nat).is_ok());
    assert!(holds(ctx, &nat));
    assert!(holds(ctx, &nat));
    assert!(!holds(ctx, &unit));
    ctx.end_definition();
}

/// A constructor of `Natural` applied to its fields, as a value.
fn constructor<'r>(ctx: &Ctx<'_, 'r>, name: &str, fields: Vec<Value<'r>>) -> Value<'r> {
    let signature = ctx.cx().signature();
    let nat = signature
        .builtins()
        .type_con(Known::PreludeNat)
        .expect("Natural");
    let ctor = signature
        .type_con(nat)
        .and_then(|decl| {
            decl.ctors.iter().copied().find(|ctor| {
                signature
                    .ctor(*ctor)
                    .is_some_and(|found| ctx.text_of(found.name) == name)
            })
        })
        .expect("the constructor");
    Value::Ctor(ctor, ctx.cx().region().run(fields))
}
