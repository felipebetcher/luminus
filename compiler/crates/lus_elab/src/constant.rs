//! `constant` and keys at the end of a definition (`lang.md` 2.15).
//!
//! A `constant e` is run by the checker once the holes of its definition are
//! decided: the unknown that stood for its value is solved with the value
//! form, or the definition fails with the head that stopped it. An argument
//! given to a key has to be closed, as it is written, and is computed as a
//! `constant` is. And the runtime code of the definition may hold no closed
//! computation that does not say `constant`.

use std::cell::RefCell;
use std::collections::BTreeSet;

use lus_core::check::closed::{self, Table};
use lus_core::class::Class4;
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::strict::{self, Limit, STEP_LIMIT, Scope, Stop, Stuck};
use lus_core::value::Value;
use lus_core::zonk::zonk;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Expr, ExprId, NodeId, Pat, Stmt};
use lus_syntax::intern::Symbol;
use lus_term::children::children;
use lus_term::ids::{GlobalId, Lvl, Mark, Origin, TermId};
use lus_term::integer::IntegerType;
use lus_term::library::Known;
use lus_term::signature::Computed;
use lus_term::signature::GlobalKind;
use lus_term::term::Term;

use crate::ctx::{ConstKind, ConstSite, Ctx, KeySite, LocalKind, SelfFunction};
use crate::error::{Elab, ElabError};
use crate::roles;

/// Runs every `constant` of the definition and solves the unknown that stood for
/// each with its value form. A `constant` stuck only at a key is left as it is
/// written, since the key has a value at each instance and none here; the
/// origins of those are given back, so that the rule of closed computations
/// passes them.
pub fn settle<'r>(ctx: &mut Ctx<'_, 'r>, table: &mut Table) -> Elab<'r, BTreeSet<Origin>> {
    // A literal whose integer type waited is typed first: a `constant` runs
    // the value it gives (`lang.md` 2.3, 2.15).
    crate::literal::settle(ctx)?;
    let mut kept = BTreeSet::new();
    for site in ctx.take_const_sites() {
        let was = ctx.enter_scope(site.scope.clone());
        let outcome = settle_one(ctx, table, &site);
        ctx.enter_scope(was);
        if let Some(origin) = outcome? {
            kept.insert(origin);
        }
    }
    Ok(kept)
}

/// Runs every `constant` and computes every key noted in a local function
/// lifted to a definition, where it ends, so that it holds no unknown when
/// it is made one (`lang.md` 2.15). The closed computations of its body are
/// not asked: they are of no definition the walk at the end reads.
pub fn settle_local<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    let mut table = Table::new();
    for site in ctx.take_const_sites() {
        let was = ctx.enter_scope(site.scope.clone());
        let outcome = settle_one(ctx, &mut table, &site);
        ctx.enter_scope(was);
        outcome?;
    }
    check_keys(ctx)
}

/// A `constant` whose term is closed and holds no unknown, computed where it
/// stands. Its value is the one the end of the definition would give, and
/// what reads the `constant` after it knows it there: a read of a cell of an
/// array it fills takes the cell apart by its value (`lang.md` 2.10, 2.15).
/// Any other waits for the end of the definition. True when it was computed.
pub fn settle_now<'r>(ctx: &mut Ctx<'_, 'r>, site: &ConstSite<'r>) -> Elab<'r, bool> {
    let depth = ctx.depth();
    let term = zonk(ctx.cx_mut(), depth, site.term)?;
    if lus_core::zonk::has_unsolved_meta(ctx.cx(), term).is_some()
        || !strict::variables_named(ctx.cx(), term, depth)?.is_empty()
    {
        return Ok(false);
    }
    let kept = settle_one(ctx, &mut Table::new(), site)?;
    Ok(kept.is_none())
}

/// One `constant`, in its own scope.
fn settle_one<'r>(
    ctx: &mut Ctx<'_, 'r>,
    table: &mut Table,
    site: &ConstSite<'r>,
) -> Elab<'r, Option<Origin>> {
    // A key given inside the term is computed first, so that the term holds
    // its value form where code that runs would receive it (`lang.md` 2.15).
    let inner: Vec<KeySite> = {
        let sites = ctx.take_key_sites();
        let (inner, outer): (Vec<KeySite>, Vec<KeySite>) = sites
            .into_iter()
            .partition(|key| key.node.is_some_and(|node| holds(ctx, site.term, node)));
        for key in outer {
            ctx.note_key(key);
        }
        inner
    };
    for key in &inner {
        let was = ctx.enter_scope(key.scope.clone());
        let outcome = check_key(ctx, table, key);
        ctx.enter_scope(was);
        outcome?;
    }
    let depth = ctx.depth();
    let term = zonk(ctx.cx_mut(), depth, site.term)?;
    let written = site.kind == ConstKind::Written;
    // The fix of a `constant` that adds nothing takes the word off.
    let word = (!site.inner.is_checker()).then(|| {
        let inner = ctx.loc(site.inner);
        Loc::new(
            site.loc.file,
            lus_diag::span::Span::new(site.loc.span.start, inner.span.start),
        )
    });
    // A `constant` that adds nothing is a warning whose fix takes the word
    // off, and the term stands as it would with no word (`lang.md` 2.15).
    let adds_nothing = if !written {
        None
    } else if roles::class_here(ctx, &site.ty)? == Class4::Zero {
        Some("a term of class `ghost` is the checker's already: `constant` adds nothing")
    } else if is_value_form(ctx, term) {
        Some("a value form has nothing to compute: write it without `constant`")
    } else {
        None
    };
    if let Some(why) = adds_nothing {
        ctx.spell(prefix(site.loc, why, word));
        let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
        let value = ctx.eval(term)?;
        ctx.unify(origin, &site.stands_for, &value)?;
        put_as(ctx, site.node, term)?;
        return Ok(None);
    }
    if let ConstKind::Binding(name) = &site.kind {
        // A `T` stands where a `constant T` is expected only when the checker
        // computes it (`lang.md` 2.15).
        if let Some(level) = runtime_variable(ctx, term)? {
            return Err(binding_not_closed(ctx, site.loc, name, level));
        }
        // A form a key takes as it is written, the name of a constant
        // among them, is its own value: the unknown that stood for it is
        // that value for the types that name it.
        if is_key_form(ctx, term)? {
            let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
            let value = ctx.eval(term)?;
            ctx.unify(origin, &site.stands_for, &value)?;
            put_as(ctx, site.node, term)?;
            return Ok(None);
        }
    }
    let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
    match run(ctx, table, term) {
        Ok(value) => {
            let written = form_of(ctx, term, &value, &site.ty)?;
            // The types after the `constant` name its value as they name any
            // array written out: the list of the contents of its cells
            // (`lang.md` 2.10).
            let value = ctx.eval(written)?;
            let value = crate::content::as_named(ctx, &site.ty, value)?;
            ctx.unify(origin, &site.stands_for, &value)?;
            // The core keeps the term and its value form: the value form
            // runs, and the term is what the kernel checks it against.
            let node = ctx.cx().store().origin(site.node).unwrap_or(origin);
            put(ctx, site.node, Term::Const(term, written), node)?;
            Ok(None)
        }
        Err(Stop::Stuck(Stuck::Var(level))) if known_per_instance(ctx, level)? => {
            // A key has a value at each instance and none here: the term
            // stays as it is written, and each instance computes it
            // (`lang.md` 2.15). The unknown is solved with the term's own
            // value for the types that name it.
            let value = ctx.eval(term)?;
            ctx.unify(origin, &site.stands_for, &value)?;
            put_as(ctx, site.node, term)?;
            Ok(Some(site.inner))
        }
        Err(stop) => Err(stopped(ctx, site.loc, stop, subject(&site.kind))),
    }
}

/// True when `node` is a part of `term`, at any depth.
fn holds<'r>(ctx: &Ctx<'_, 'r>, term: TermId, node: TermId) -> bool {
    let store = ctx.cx().store();
    let mut todo = vec![term];
    let mut seen = BTreeSet::new();
    while let Some(at) = todo.pop() {
        if at == node {
            return true;
        }
        if !seen.insert(at) {
            continue;
        }
        let Some(found) = store.term(at) else {
            continue;
        };
        match store.flat_parts(found) {
            Some(parts) => todo.extend(parts),
            None => todo.extend(
                children(store, ctx.cx().signature(), found)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|child| child.term),
            ),
        }
    }
    false
}

/// The value a written `cast` wraps: a `cast` is its value (`lang.md` 3.4),
/// and one that the strict run leaves, stuck on its decided proof, is no
/// part of a value form.
fn cast_value<'r>(ctx: &Ctx<'_, 'r>, form: TermId) -> TermId {
    let store = ctx.cx().store();
    let Some(cast) = ctx.cx().signature().builtins().global(Known::PreludeCast) else {
        return form;
    };
    let mut at = form;
    for _ in 0..lus_term::error::MAX_DEPTH {
        let Some(Term::App(head, args)) = store.term(at) else {
            break;
        };
        match (store.term(head), store.terms(args)) {
            (Some(Term::Global(id, ..)), [_, _, _, _, value, _]) if id == cast => at = *value,
            _ => break,
        }
    }
    at
}

/// The value form of an array is its literal (`lang.md` 2.15): where the
/// type is `Array(T, n)`, the list of elements the checker computed is
/// written `[a, b]`, and each element the same way. Any other form is kept.
fn array_form<'r>(ctx: &mut Ctx<'_, 'r>, form: TermId, ty: &Value<'r>) -> Elab<'r, TermId> {
    let Value::Array(parts) = ctx.force(ty)? else {
        return Ok(form);
    };
    let form = cast_value(ctx, form);
    let elem = parts.0;
    let builtins = ctx.cx().signature().builtins();
    let (Some(nil), Some(cons)) = (
        builtins.ctor(Known::PreludeListNil),
        builtins.ctor(Known::PreludeListPrepend),
    ) else {
        return Ok(form);
    };
    let mut items = Vec::new();
    let mut rest = form;
    loop {
        let store = ctx.cx().store();
        let Some(Term::App(head, args)) = store.term(rest) else {
            return Ok(form);
        };
        match (store.term(head), store.terms(args)) {
            (Some(Term::Ctor(ctor, ..)), [_, item, tail]) if ctor == cons => {
                items.push(*item);
                rest = *tail;
            }
            (Some(Term::Ctor(ctor, ..)), [_]) if ctor == nil => break,
            _ => return Ok(form),
        }
    }
    let mut written = Vec::with_capacity(items.len());
    for item in items {
        written.push(array_form(ctx, item, &elem)?);
    }
    let origin = ctx.cx().store().origin(form).unwrap_or(Origin::CHECKER);
    let elem = ctx.quote(&elem)?;
    let range = ctx.cx_mut().store_mut().add_terms(&written);
    Ok(ctx.add(Term::List(elem, range), origin))
}

/// What an evaluation that is no argument of a key computes, in words.
fn subject(kind: &ConstKind) -> Subject<'_> {
    match kind {
        ConstKind::Written => Subject::Const,
        ConstKind::Call => Subject::Call,
        ConstKind::Binding(name) => Subject::Binding(name),
    }
}

/// What an evaluation computes: a `constant`, a call of a function the checker
/// runs, or the argument of the key of that name.
#[derive(Clone, Copy)]
pub(crate) enum Subject<'a> {
    Const,
    Call,
    Key(&'a str),
    Binding(&'a str),
}

/// Writes a node into the core under an id that is already in the terms that
/// hold it.
fn put<'r>(ctx: &mut Ctx<'_, 'r>, node: TermId, term: Term, origin: Origin) -> Elab<'r, ()> {
    if ctx.overwrite(node, term, origin) {
        Ok(())
    } else {
        Err(ElabError::Core(lus_term::error::CoreError::BadId))
    }
}

/// Writes the node of `term` under an id that stands where it goes.
fn put_as<'r>(ctx: &mut Ctx<'_, 'r>, node: TermId, term: TermId) -> Elab<'r, ()> {
    let store = ctx.cx().store();
    let (Some(found), Some(origin)) = (store.term(term), store.origin(term)) else {
        return Err(ElabError::Core(lus_term::error::CoreError::BadId));
    };
    put(ctx, node, found, origin)
}

/// Runs a term of the scope strictly to its value form (`lang.md` 2.15).
fn run<'r>(ctx: &mut Ctx<'_, 'r>, table: &mut Table, term: TermId) -> Result<Value<'r>, Stop> {
    let depth = ctx.depth();
    let mut types = vec![Value::integer(IntegerType::U64, 0); depth.0 as usize];
    for local in ctx.locals() {
        if local.kind.binds()
            && let Some(slot) = types.get_mut(local.level.0 as usize)
        {
            *slot = local.ty;
        }
    }
    let env = *ctx.env();
    let cell = RefCell::new(std::mem::take(table));
    let outcome = {
        let cx = ctx.cx();
        let may_not_end = |id| cell.borrow_mut().may_not_end(cx, id).unwrap_or(false);
        let scope = Scope {
            env: &env,
            types: &types,
            may_not_end: &may_not_end,
            limit: STEP_LIMIT,
        };
        strict::evaluate(cx, &scope, term)
    };
    *table = cell.into_inner();
    outcome.map(|(value, _)| value)
}

/// A failure of writing back, which can only be the core's.
fn stop_error<'r>(stop: Stop) -> ElabError<'r> {
    match stop {
        Stop::Core(error) => ElabError::Core(error),
        _ => ElabError::Core(lus_term::error::CoreError::TooDeep),
    }
}

/// The error of an evaluation that gave no value form: the head it is stuck
/// at (LUS2029), or the limit (LUS9005). `key` names the key whose argument
/// it was, for an argument given to a key.
fn stopped<'r>(ctx: &Ctx<'_, 'r>, loc: Loc, stop: Stop, key: Subject<'_>) -> ElabError<'r> {
    match stop {
        // An address of the checker's memory, or a token of it, in what
        // leaves: it is allowed in what the checker runs and nowhere else
        // (`lang.md` 2.15).
        Stop::Stuck(Stuck::Memory) => {
            let what = match key {
                Subject::Key(name) => format!("what the key `{name}` is given"),
                Subject::Binding(name) => format!("the value of the constant `{name}`"),
                Subject::Call => "what this call gives".to_string(),
                Subject::Const => "the value of this `constant`".to_string(),
            };
            ElabError::of(Diagnostic::new(
                codes::COMPUTED_VALUE_CANNOT_REACH_RUNTIME,
                loc,
                format!(
                    "{what} holds an address of the checker's memory, or a token of it, which never reaches code that runs"
                ),
            ))
        }
        Stop::Stuck(stuck) => stuck_error(ctx, loc, stuck, key),
        Stop::CutShort(limit) => {
            let what = match key {
                Subject::Key(name) => format!("the argument of the key `{name}`"),
                Subject::Binding(name) => format!("the value of the constant `{name}`"),
                Subject::Call => "this call, which the checker runs,".to_string(),
                Subject::Const => "this `constant`".to_string(),
            };
            // The limit that stopped the run (`lang.md` section 8).
            let limit = match limit {
                Limit::Steps => "10,000,000 steps",
                Limit::Calls => "2,000 calls nested that are not in tail position",
                Limit::Cells => "2^24 cells and elements in the checker's memory",
                Limit::Depth => "a depth of 10,000",
            };
            ElabError::of(
                Diagnostic::new(
                    codes::CONST_EVALUATION_CUT_SHORT,
                    loc,
                    format!("the evaluation of {what} was cut short at the limit of {limit}"),
                )
                .with_data("limit", Data::str(limit)),
            )
        }
        Stop::Core(error) => ElabError::Core(error),
    }
}

/// LUS2018 at a `constant` that adds nothing, whose fix takes `word` off
/// where there is one.
fn prefix(loc: Loc, why: &str, word: Option<Loc>) -> Diagnostic {
    let mut diagnostic = Diagnostic::new(codes::PREFIX_DOES_NOT_FIT, loc, why.to_string())
        .with_data("reason", Data::str(why));
    if let Some(word) = word.filter(|word| word.span.start < word.span.end) {
        diagnostic = diagnostic.with_edit(word, "");
    }
    diagnostic
}

/// True when a term of the scope is a value form as it is written: a
/// literal, a string, a lambda, the name of a top-level definition, or a
/// constructor with nothing given. A `constant` on one adds nothing (`lang.md`
/// 2.15). A variable is none: a `constant` on one is computed, and is stuck
/// when the variable runs.
fn is_value_form<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> bool {
    matches!(
        ctx.cx().store().term(term),
        Some(
            Term::Integer(..)
                | Term::Nat(_)
                | Term::Str(_)
                | Term::Lam(..)
                | Term::Ctor(..)
                | Term::Global(..)
        )
    )
}

/// True when a `constant` may be stuck at the variable at that level: a key, or
/// a `Type` binder, which is a key without the word. Each has a value at
/// every instance and none in the generic body (`lang.md` 2.15).
fn known_per_instance<'r>(ctx: &mut Ctx<'_, 'r>, level: Lvl) -> Elab<'r, bool> {
    let Some(local) = local_at(ctx, level).cloned() else {
        return Ok(false);
    };
    if !matches!(local.kind, LocalKind::Bound) {
        return Ok(false);
    }
    if local.key {
        return Ok(true);
    }
    Ok(matches!(ctx.force(&local.ty)?, Value::Sort(..)))
}

/// The local at a level, when it binds one.
fn local_at<'a, 'r>(ctx: &'a Ctx<'_, 'r>, level: Lvl) -> Option<&'a crate::ctx::Local<'r>> {
    ctx.locals()
        .iter()
        .rev()
        .find(|local| local.level == level && local.kind.binds())
}

/// True when the variable at that level is a runtime variable of the scope:
/// a parameter, a state or a pattern name that is no key, is not written
/// `ghost` and whose type is not of class `ghost` (`lang.md` 2.15).
fn runs<'r>(ctx: &mut Ctx<'_, 'r>, level: Lvl) -> Elab<'r, bool> {
    let Some(local) = local_at(ctx, level).cloned() else {
        return Ok(false);
    };
    if local.key || local.mark == Some(Mark::Erased) {
        return Ok(false);
    }
    if !matches!(local.kind, LocalKind::Bound) {
        return Ok(false);
    }
    Ok(roles::class_here(ctx, &local.ty)? != Class4::Zero)
}

/// The name of the local at a level, as the source wrote it.
fn local_name<'r>(ctx: &Ctx<'_, 'r>, level: Lvl) -> String {
    local_at(ctx, level)
        .map(|local| ctx.text_of(local.name))
        .unwrap_or_else(|| "_".to_string())
}

/// LUS2029: a `constant`, or the argument of a key, stuck at a head, named with
/// what it is.
fn stuck_error<'r>(ctx: &Ctx<'_, 'r>, loc: Loc, stuck: Stuck, key: Subject<'_>) -> ElabError<'r> {
    let (head, what) = describe(ctx, loc, stuck);
    let message = match key {
        Subject::Key(name) => format!(
            "`{name}` is a key, and the checker cannot compute what it is given: it is stuck at `{head}`, {what}"
        ),
        Subject::Call => {
            format!("this call runs in the checker, and it is stuck at `{head}`, {what}")
        }
        Subject::Const => format!("this `constant` is stuck at `{head}`, {what}"),
        Subject::Binding(name) => format!(
            "`{name}` is a constant, and the checker cannot compute its value: it is stuck at `{head}`, {what}"
        ),
    };
    let mut diagnostic = Diagnostic::new(codes::CONST_IS_STUCK, loc, message)
        .with_data("head", Data::str(head))
        .with_data("what", Data::str(what));
    if let Subject::Key(name) = key {
        diagnostic = diagnostic.with_data("key", Data::str(name));
    }
    ElabError::of(diagnostic)
}

/// The head an evaluation stopped at, and what it is, in words.
fn describe<'r>(ctx: &Ctx<'_, 'r>, loc: Loc, stuck: Stuck) -> (String, String) {
    let global = |id: GlobalId| {
        ctx.cx()
            .signature()
            .global(id)
            .map(|decl| ctx.text_of(decl.name))
            .unwrap_or_default()
    };
    match stuck {
        Stuck::Var(level) => describe_local(ctx, loc, level),
        Stuck::Extern(id) => {
            let kind = ctx.cx().signature().global(id).map(|decl| decl.kind);
            let what = if kind == Some(GlobalKind::Extern) {
                "an external with no equation"
            } else if is_self_definition(ctx, id) {
                "the function this `constant` stands in, whose body is not known yet"
            } else {
                "a definition with no body to run: it failed, or it is defined later"
            };
            (global(id), what.to_string())
        }
        Stuck::MayNotEnd(id) => (global(id), "which may not end".to_string()),
        Stuck::AsWritten(id) => (
            global(id),
            "which the checker reads as it is written and does not run".to_string(),
        ),
        Stuck::Unbounded(id) => {
            let name = ctx
                .cx()
                .store()
                .fix_data(id)
                .map(|data| data.name)
                .filter(|name| *name != ctx.no_name())
                .map(|name| ctx.text_of(name));
            match name {
                Some(name) => (name, "an `unbounded` loop, which may not end".to_string()),
                None => {
                    let line = fix_line(ctx, id)
                        .map(|line| format!(" at line {line}"))
                        .unwrap_or_default();
                    (
                        "loop".to_string(),
                        format!("the `unbounded` loop{line}, which may not end"),
                    )
                }
            }
        }
        Stuck::Owes(id) => (global(id), owes(ctx, id).to_string()),
        Stuck::Memory => (
            "_".to_string(),
            "an address of the checker's memory, or a token of it".to_string(),
        ),
        Stuck::Meta(_) => (
            "_".to_string(),
            "a value the checker could not infer".to_string(),
        ),
    }
}

/// What an operation of `fixed_integers.lus` owes that did not hold of the literals
/// it was given, or a function of the checker's memory of its arguments, in
/// words (`lang.md` 2.12, 2.15).
fn owes<'r>(ctx: &Ctx<'_, 'r>, id: GlobalId) -> &'static str {
    use lus_term::integer::Operation;
    match ctx.cx().signature().builtins().computed(id) {
        Some(Computed::Operation(Operation::Add | Operation::Sub | Operation::Mul)) => {
            "whose result does not fit the type of its operands"
        }
        Some(Computed::Operation(Operation::Div | Operation::Rem)) => {
            "whose divisor is zero, or whose quotient does not fit the type of its operands"
        }
        Some(Computed::Operation(Operation::Shl | Operation::Shr)) => {
            "whose count is not below the width"
        }
        Some(Computed::Named(_)) => "whose carry or borrow is not 0 or 1",
        Some(_) => "whose value does not fit the type it is converted to",
        None => "whose arguments do not meet what it owes",
    }
}

/// True when the global is the top-level function whose body is being
/// elaborated: a call of it is a self call.
fn is_self_definition<'r>(ctx: &Ctx<'_, 'r>, id: GlobalId) -> bool {
    ctx.locals().iter().any(|local| {
        matches!(local.kind, LocalKind::SelfFunction(SelfFunction::Definition(global)) if global == id)
    })
}

/// The line of the source a local loop is written on.
fn fix_line<'r>(ctx: &Ctx<'_, 'r>, id: lus_term::ids::FixId) -> Option<u32> {
    let store = ctx.cx().store();
    let term = (0..store.term_count())
        .map(TermId::new)
        .find(|term| store.term(*term) == Some(Term::Fix(id)))?;
    let origin = store.origin(term)?;
    if origin.is_checker() {
        return None;
    }
    let loc = ctx.loc(origin);
    Some(
        ctx.session()
            .sources
            .position(loc.file, loc.span.start)
            .line,
    )
}

/// A variable an evaluation stopped at: a parameter, a loop state, a name a
/// pattern binds, or the function or loop the `constant` stands in.
fn describe_local<'r>(ctx: &Ctx<'_, 'r>, loc: Loc, level: Lvl) -> (String, String) {
    let Some(local) = local_at(ctx, level) else {
        return ("_".to_string(), "a parameter".to_string());
    };
    let named = local.name != ctx.no_name();
    let name = if named {
        ctx.text_of(local.name)
    } else {
        "self".to_string()
    };
    let what = match &local.kind {
        LocalKind::SelfFunction(_) => "the function this `constant` stands in",
        LocalKind::SelfLoop(_) => "the loop this `constant` stands in",
        LocalKind::Defined(_) => "a binding",
        LocalKind::Bound | LocalKind::FromModule(_) => {
            if is_loop_state(ctx, level) {
                "a loop state"
            } else if local.sym.is_some_and(|sym| !is_parameter(ctx, sym, loc)) || !named {
                "a name a pattern binds"
            } else {
                "a parameter"
            }
        }
    };
    (name, what.to_string())
}

/// True when the level is a state of a `loop` in scope: its states stand
/// right under its name, after the fuel when it has one.
fn is_loop_state<'r>(ctx: &Ctx<'_, 'r>, level: Lvl) -> bool {
    ctx.locals().iter().any(|local| {
        let LocalKind::SelfLoop(data) = &local.kind else {
            return false;
        };
        let states = ctx.cx().store().telescope_len(data.state);
        let fuel = u32::from(data.fuel.is_some());
        let end = local.level.0.saturating_sub(fuel);
        let start = end.saturating_sub(states);
        (start..end).contains(&level.0)
    })
}

/// True when the innermost binder of `symmetry` around `loc` in the source is a
/// parameter of a function or a lambda, and not a pattern.
fn is_parameter<'r>(ctx: &Ctx<'_, 'r>, sym: Symbol, loc: Loc) -> bool {
    let Some(ast) = ctx.ast() else {
        return true;
    };
    let at = loc.span.start;
    let contains = |span: lus_diag::span::Span| span.start <= at && at < span.end;
    let mut found = true;
    let mut todo: Vec<NodeId> = ast
        .stmt_list(ast.top)
        .iter()
        .rev()
        .map(|stmt| NodeId::Stmt(*stmt))
        .collect();
    let mut kids = Vec::new();
    while let Some(node) = todo.pop() {
        match node {
            NodeId::Stmt(stmt) => {
                let span = ast.stmt_span(stmt);
                if !contains(span) {
                    // A pattern statement before the place binds its names
                    // for the rest of the block (`lang.md` 2.7).
                    if let Stmt::Let { pat, .. } = *ast.stmt(stmt)
                        && span.end <= at
                        && !matches!(ast.pat(pat), Pat::Name(_))
                        && ast.pattern_binds(pat, sym)
                    {
                        found = false;
                    }
                    continue;
                }
            }
            NodeId::Expr(expr) => {
                if !contains(ast.expr_span(expr)) {
                    continue;
                }
                let parameter = match *ast.expr(expr) {
                    Expr::Function(id) => ast.function(id).is_some_and(|data| {
                        ast.binders(data.params)
                            .iter()
                            .any(|binder| binder.name.sym == sym)
                    }),
                    Expr::Lambda { params, .. } => ast
                        .field_pats(params)
                        .iter()
                        .any(|param| ast.pattern_binds(param.pat, sym)),
                    _ => false,
                };
                if parameter {
                    found = true;
                }
            }
            NodeId::Branch(id) => {
                let Some(branch) = ast.branch(id) else {
                    continue;
                };
                if !contains(ast.expr_span(branch.body)) {
                    continue;
                }
                if ast.pattern_binds(branch.pat, sym) {
                    found = false;
                }
            }
            NodeId::Pat(_) | NodeId::FieldPat(_) => continue,
            NodeId::Binder(_) | NodeId::Arg(_) | NodeId::Ctor(_) | NodeId::State(_) => {}
        }
        ast.children_into(node, &mut kids);
        todo.extend(kids.drain(..).rev());
    }
    found
}

// ---- keys ---------------------------------------------------------------------

/// Every argument given to a key is closed as it is written (LUS2030), and
/// the checker computes it as it computes a `constant` (LUS2029, `lang.md`
/// 2.15).
pub fn check_keys<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    let sites = ctx.take_key_sites();
    if sites.is_empty() {
        return Ok(());
    }
    let mut table = Table::new();
    for site in sites {
        let was = ctx.enter_scope(site.scope.clone());
        let outcome = check_key(ctx, &mut table, &site);
        ctx.enter_scope(was);
        outcome?;
    }
    Ok(())
}

/// One argument given to a key, in the scope of its call.
fn check_key<'r>(ctx: &mut Ctx<'_, 'r>, table: &mut Table, site: &KeySite<'r>) -> Elab<'r, ()> {
    // The value as written: every call glued as it was made, and every
    // binding read through, since a binding is transparent (`lang.md` 2.7).
    // The types read an array in it as the list of its full cells; the key
    // is given the array's values (`lang.md` 2.10, 2.15).
    let value = crate::content::as_written(ctx, &site.ty, site.value)?;
    let written = ctx.quote(&value)?;
    if let Some(level) = runtime_variable(ctx, written)? {
        return Err(not_closed(ctx, site, level));
    }
    // A value form as written has nothing to compute (`lang.md` 2.15).
    if let Some(node) = site.node {
        let term = held_term(ctx, node)?;
        if is_key_form(ctx, term)? {
            return put_as(ctx, node, term);
        }
    }
    let written = repeats_written(ctx, written)?;
    match run(ctx, table, written) {
        Ok(value) => {
            let Some(node) = site.node else {
                return Ok(());
            };
            let term = held_term(ctx, node)?;
            let form = form_of(ctx, term, &value, &site.ty)?;
            let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
            put(ctx, node, Term::Const(term, form), origin)
        }
        Err(Stop::Stuck(Stuck::Var(level))) if known_per_instance(ctx, level)? => {
            // The argument stays as it is written: each instance computes
            // it once its keys have values (`lang.md` 2.15).
            match site.node {
                Some(node) => {
                    let term = held_term(ctx, node)?;
                    put_as(ctx, node, term)
                }
                None => Ok(()),
            }
        }
        Err(stop) => Err(stopped(ctx, site.loc, stop, Subject::Key(&site.name))),
    }
}

/// The value form a `constant` that computed `value` holds: what it computed,
/// written back. A call of a function the checker runs that gives a value
/// holding a lambda whose body runs an action is its own value form: such a
/// body is code that is not run again to write it back, and the call
/// computes to that value wherever it is read (`lang.md` 1.3, 2.15).
fn form_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    value: &Value<'r>,
    ty: &Value<'r>,
) -> Elab<'r, TermId> {
    if calls_a_checker_function(ctx, term) && strict::holds_acting_lambda(ctx.cx(), value, 0)? {
        return Ok(term);
    }
    let depth = ctx.depth();
    let written = strict::write_back(ctx.cx_mut(), depth, value).map_err(stop_error)?;
    array_form(ctx, written, ty)
}

/// Whether a term is a call of a function the checker runs.
fn calls_a_checker_function<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> bool {
    let store = ctx.cx().store();
    let Some(Term::App(head, _)) = store.term(term) else {
        return false;
    };
    matches!(store.term(head), Some(Term::Global(global, ..)) if ctx.cx().signature().runs_in_checker(global))
}

/// The term of an argument a key was given, as the node that holds it says.
fn held_term<'r>(ctx: &mut Ctx<'_, 'r>, node: TermId) -> Elab<'r, TermId> {
    let Some(Term::Const(term, _)) = ctx.cx().store().term(node) else {
        return Err(ElabError::Core(lus_term::error::CoreError::Malformed));
    };
    let depth = ctx.depth();
    Ok(zonk(ctx.cx_mut(), depth, term)?)
}

/// True when a key can be given the term as it is written, with no `constant`
/// around it: a value form, a constructor or a tuple of such, or a key of
/// the definition (`lang.md` 2.15).
fn is_key_form<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, bool> {
    let depth = ctx.depth();
    let mut todo = vec![term];
    while let Some(at) = todo.pop() {
        let Some(node) = ctx.cx().store().term(at) else {
            return Ok(false);
        };
        match node {
            Term::Integer(..)
            | Term::Nat(_)
            | Term::Str(_)
            | Term::Lam(..)
            | Term::Global(..)
            | Term::Ctor(..)
            | Term::TypeCon(..)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Const(..) => {}
            Term::Var(ix) => {
                let Some(level) = Lvl::of_index(depth, ix) else {
                    return Ok(false);
                };
                let Some(local) = local_at(ctx, level).cloned() else {
                    return Ok(false);
                };
                if !local.key {
                    return Ok(false);
                }
            }
            Term::App(head, args) => {
                if !matches!(
                    ctx.cx().store().term(head),
                    Some(Term::Ctor(..) | Term::TypeCon(..))
                ) {
                    return Ok(false);
                }
                todo.extend(ctx.cx().store().terms(args).iter().copied());
            }
            Term::Tuple(_, fields) => todo.extend(ctx.cx().store().terms(fields).iter().copied()),
            // An array literal of value forms is the value form of an array
            // (`lang.md` 2.15). The count of a repeat is erased, and closed
            // as the whole argument is.
            Term::List(_, items) => todo.extend(ctx.cx().store().terms(items).iter().copied()),
            Term::Repeat(_, item, _) => todo.push(item),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The term of a value as it is written for the checker to run: `[e; n]`
/// evaluates to a call of `replicate`, an erased function the checker does
/// not run, and is written back as the repeat it was, at any depth of
/// constructors, tuples and literals (`lang.md` 2.11, 2.15).
fn repeats_written<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, TermId> {
    let Some(replicate) = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeReplicate)
    else {
        return Ok(term);
    };
    let Some(node) = ctx.cx().store().term(term) else {
        return Ok(term);
    };
    let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
    match node {
        Term::App(head, args) => {
            let args = ctx.cx().store().terms(args).to_vec();
            match ctx.cx().store().term(head) {
                Some(Term::Global(id, ..)) if id == replicate => {
                    let [elem, count, item] = args.as_slice() else {
                        return Ok(term);
                    };
                    let item = repeats_written(ctx, *item)?;
                    Ok(ctx.add(Term::Repeat(*elem, item, *count), origin))
                }
                Some(Term::Ctor(..) | Term::TypeCon(..)) => {
                    let mut written = Vec::with_capacity(args.len());
                    for arg in args {
                        written.push(repeats_written(ctx, arg)?);
                    }
                    let range = ctx.cx_mut().store_mut().add_terms(&written);
                    Ok(ctx.add(Term::App(head, range), origin))
                }
                _ => Ok(term),
            }
        }
        Term::Tuple(ty, fields) => {
            let fields = ctx.cx().store().terms(fields).to_vec();
            let mut written = Vec::with_capacity(fields.len());
            for field in fields {
                written.push(repeats_written(ctx, field)?);
            }
            let range = ctx.cx_mut().store_mut().add_terms(&written);
            Ok(ctx.add(Term::Tuple(ty, range), origin))
        }
        _ => Ok(term),
    }
}

/// LUS2030: the value of a binding of type `constant T` mentions a variable of
/// the program (`lang.md` 2.15).
fn binding_not_closed<'r>(ctx: &Ctx<'_, 'r>, loc: Loc, name: &str, level: Lvl) -> ElabError<'r> {
    let variable = local_name(ctx, level);
    ElabError::of(
        Diagnostic::new(
            codes::KEY_NOT_CLOSED,
            loc,
            format!("`{name}` is a constant: give it a closed value; it mentions `{variable}`, which runs"),
        )
        .with_data("key", Data::str(name.to_string()))
        .with_data("variable", Data::str(variable)),
    )
}

/// LUS2030: a key given a term that mentions a runtime variable.
fn not_closed<'r>(ctx: &mut Ctx<'_, 'r>, site: &KeySite<'r>, level: Lvl) -> ElabError<'r> {
    let variable = local_name(ctx, level);
    let instances = instances_of(ctx, &site.ty).unwrap_or_default();
    let name = &site.name;
    let message = match instances.first() {
        Some(first) => format!(
            "`{name}` is a key: give it an instance, `{name} = {first}`; it mentions `{variable}`, which runs"
        ),
        None => {
            format!("`{name}` is a key: give it a constant; it mentions `{variable}`, which runs")
        }
    };
    ElabError::of(
        Diagnostic::new(codes::KEY_NOT_CLOSED, site.loc, message)
            .with_data("key", Data::str(name.clone()))
            .with_data("variable", Data::str(variable))
            .with_data(
                "instances",
                Data::List(instances.into_iter().map(Data::Str).collect()),
            ),
    )
}

/// The first runtime variable a term of the scope mentions, anywhere in it:
/// a variable of class `ghost`, a key and the name of the function or loop it
/// stands in are none, and a binding is read through. The parts of a
/// decided hole are closed on their own. The walk keeps its own list, so a
/// deep term costs no stack.
pub(crate) fn runtime_variable<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, Option<Lvl>> {
    let depth = ctx.depth();
    let mut todo: Vec<(TermId, u32)> = vec![(term, 0)];
    let mut read: BTreeSet<Lvl> = BTreeSet::new();
    while let Some((at, under)) = todo.pop() {
        let Some(node) = ctx.cx().store().term(at) else {
            continue;
        };
        if let Term::Var(ix) = node {
            let Some(outer) = ix.0.checked_sub(under) else {
                continue;
            };
            let Some(level) = depth.0.checked_sub(outer.saturating_add(1)).map(Lvl) else {
                continue;
            };
            if !read.insert(level) {
                continue;
            }
            if let Some(LocalKind::Defined(value)) =
                local_at(ctx, level).map(|local| local.kind.clone())
            {
                let value = ctx.quote(&value)?;
                todo.push((value, 0));
                continue;
            }
            if runs(ctx, level)? {
                return Ok(Some(level));
            }
            continue;
        }
        let inner = parts(ctx, node);
        todo.extend(
            inner
                .into_iter()
                .map(|(part, past)| (part, under.saturating_add(past))),
        );
    }
    Ok(None)
}

/// The parts of a term, each with how many binders of the term stand around
/// it.
fn parts<'r>(ctx: &Ctx<'_, 'r>, node: Term) -> Vec<(TermId, u32)> {
    let store = ctx.cx().store();
    if let Term::MetaIn(meta, _) = node
        && !ctx.cx().metas().is_solved(meta)
    {
        return Vec::new();
    }
    if let Term::App(fun, _) = node {
        // A decided hole is applied to every binder of its scope by
        // construction; what it proves is closed on its own (`lang.md`
        // 3.1). So is what stands for a `constant` or for a call the
        // checker runs: the value the checker computes (`lang.md` 2.15).
        // An unknown nothing solved yet is a proof the checker decides
        // later, and a proof is erased (`lang.md` 3.1).
        let computed = match store.term(fun) {
            Some(Term::Decided(_)) => true,
            Some(Term::Meta(meta)) => {
                ctx.stands_for_a_constant(fun) || !ctx.cx().metas().is_solved(meta)
            }
            _ => false,
        };
        if computed {
            return Vec::new();
        }
    }
    children(store, ctx.cx().signature(), node)
        .unwrap_or_default()
        .into_iter()
        .map(|child| (child.term, child.binders))
        .collect()
}

/// The top-level definitions in scope whose type is the key's type, by the
/// names a program writes them with: the instances a message about a key
/// lists (`lang.md` 4.7). A definition of another module is in scope when it
/// is `public`.
fn instances_of<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Vec<String>> {
    let wanted = ctx.force(ty)?;
    if !matches!(wanted, Value::TypeCon(..)) {
        return Ok(Vec::new());
    }
    let here = ctx.module();
    let depth = ctx.depth();
    let count = ctx.cx().signature().global_count();
    let mut found = Vec::new();
    for index in 0..count {
        let id = GlobalId::new(index);
        let Some(decl) = ctx.cx().signature().global(id).copied() else {
            continue;
        };
        if decl.lacks_body() {
            continue;
        }
        let Some(item) = ctx.item_of_global(id) else {
            continue;
        };
        let visible = item.module == here
            || ctx
                .session()
                .items(item.module)
                .get(item.index as usize)
                .is_some_and(|found| found.is_pub);
        if !visible {
            continue;
        }
        let global_ty = ctx.eval_in(&lus_core::value::Env::empty(), decl.ty)?;
        let at = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let same = {
            let (cx, levels) = ctx.core_mut();
            convert(cx, levels, at, &global_ty, &wanted, &mut NoSolving)?.is_equal()
        };
        if !same {
            continue;
        }
        let name = ctx.text_of(decl.name);
        if item.module == here {
            found.push(name);
        } else {
            let module = ctx.session().short_name(item.module).to_string();
            found.push(format!("{module}.{name}"));
        }
    }
    Ok(found)
}

// ---- closed computations ------------------------------------------------------

/// LUS2028: the closed computations of the runtime code of a definition
/// written without `constant`, each a warning (`lang.md` 2.15). Unfixed,
/// each runs where it stands, as any call does. One that stands inside one
/// already said is not said again.
pub fn closed_computations<'r>(
    ctx: &mut Ctx<'_, 'r>,
    table: &mut Table,
    (term, root): (TermId, ExprId),
    kept: &BTreeSet<Origin>,
) -> Elab<'r, ()> {
    let skip = |origin: Origin| origin.is_checker() || kept.contains(&origin);
    let found = {
        let (cx, levels) = ctx.core_mut();
        closed::closed_computations(cx, levels, table, term, &skip)?
    };
    let mut said: Vec<Loc> = Vec::new();
    for computation in &found {
        let diagnostic = closed_computation(ctx, computation, root);
        let inside = said.iter().any(|outer| {
            outer.file == diagnostic.loc.file
                && outer.span.start <= diagnostic.loc.span.start
                && diagnostic.loc.span.end <= outer.span.end
        });
        if !inside {
            said.push(diagnostic.loc);
            ctx.spell(diagnostic);
        }
    }
    Ok(())
}

/// The warning of one closed computation, pointed at the expression where
/// `constant` goes, with the edit that writes it.
fn closed_computation<'r>(
    ctx: &mut Ctx<'_, 'r>,
    first: &closed::Computation,
    root: ExprId,
) -> Diagnostic {
    // `constant` stands on an expression and never on a statement (`lang.md`
    // 2.15): a closed body that starts with a binding the source writes is
    // pointed at by the value of that binding, where the word goes. A block
    // written as an expression is pointed at whole: it is the largest closed
    // term. A binding the checker made for an operator stands where its value
    // does.
    let mut origin = first.origin;
    let mut at = first.term;
    // A loop is named by the loop, and not by its first start value, which
    // the checker binds before the loop is called (`lang.md` 2.15).
    let named_by_loop = loop_called_at_the_end(ctx, at);
    if let Some(found) = named_by_loop {
        origin = found;
    }
    while named_by_loop.is_none()
        && let Some(Term::Let(id)) = ctx.cx().store().term(at)
        && let Some(data) = ctx.cx().store().let_data(id)
    {
        if let Some(block) = ctx
            .cx()
            .store()
            .origin(at)
            .filter(|found| !found.is_checker())
            .and_then(|found| expression_block(ctx, root, ctx.loc(found).span.start))
        {
            origin = ctx.origin_of_expr(block);
            break;
        }
        // A binding to a value form is never this error (`lang.md` 2.15):
        // the computation is a binding further in, `b = a + 4` after `a:
        // u64 = 3`.
        if is_value_form(ctx, data.value) {
            at = data.body;
            continue;
        }
        at = data.value;
        match ctx.cx().store().origin(at) {
            Some(found)
                if !found.is_checker()
                    && ctx.loc(found).span.start > ctx.loc(origin).span.start =>
            {
                origin = found;
            }
            _ => break,
        }
    }
    let loc = ctx.loc(origin);
    let text = source_text(ctx, loc);
    // `constant` binds tighter than an operator (`lang.md` 2.15), so a sum takes
    // braces to be computed whole.
    let written = if !one_block(&text)
        && [" + ", " - ", " * ", " / ", " % ", " < ", " == "]
            .iter()
            .any(|operator| text.contains(operator))
    {
        format!("constant {{ {text} }}")
    } else {
        format!("constant {text}")
    };
    Diagnostic::new(
        codes::CLOSED_COMPUTATION_WITHOUT_CONST,
        loc,
        format!(
            "`{text}` depends on nothing: write `{written}` for the checker to compute it, or give it an input"
        ),
    )
    .with_data("term", Data::str(text))
    .with_edit(loc, written)
}

/// Whether a text is one block, `{ ... }` from its first character to its
/// last, which `constant` takes as it is.
fn one_block(text: &str) -> bool {
    if !text.starts_with('{') {
        return false;
    }
    let mut depth = 0u32;
    for (at, character) in text.char_indices() {
        match character {
            '{' => depth = depth.saturating_add(1),
            '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return at.saturating_add(1) == text.len();
                }
            }
            _ => {}
        }
    }
    false
}

/// The block written as an expression whose first statement starts at
/// `start`, in the definition whose value is `root`. The braces of a body, of
/// a function, of a loop or of a branch, are no expression: a `constant` does
/// not stand there.
fn expression_block<'r>(ctx: &Ctx<'_, 'r>, root: ExprId, start: u32) -> Option<ExprId> {
    let ast = ctx.ast()?;
    let mut todo = vec![(NodeId::Expr(root), None)];
    let mut kids = Vec::new();
    while let Some((node, parent)) = todo.pop() {
        if let NodeId::Expr(expr) = node
            && let Expr::Block { stmts, .. } = ast.expr(expr)
            && let Some(first) = ast.stmt_list(*stmts).first()
            && ast.stmt_span(*first).start == start
        {
            let body = match parent {
                Some(NodeId::Branch(_)) => true,
                Some(NodeId::Expr(around)) => match ast.expr(around) {
                    Expr::Function(id) => {
                        ast.function(*id).and_then(|data| data.body) == Some(expr)
                    }
                    Expr::Loop(id) => ast.loop_data(*id).map(|data| data.body) == Some(expr),
                    _ => false,
                },
                _ => false,
            };
            return (!body).then_some(expr);
        }
        ast.children_into(node, &mut kids);
        todo.extend(kids.drain(..).map(|child| (child, Some(node))));
    }
    None
}

/// Where the loop stands that a closed computation is a call of, through the
/// bindings of its start values in front of it, when it is one.
fn loop_called_at_the_end<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> Option<Origin> {
    let store = ctx.cx().store();
    let mut at = term;
    for _ in 0..lus_term::error::MAX_DEPTH {
        match store.term(at)? {
            Term::Let(id) => at = store.let_data(id)?.body,
            Term::App(fun, _) if matches!(store.term(fun), Some(Term::Fix(_))) => {
                return store.origin(fun).filter(|origin| !origin.is_checker());
            }
            _ => return None,
        }
    }
    None
}

/// LUS2029: the value of a top-level definition that reaches a declared
/// function with no equation, or a definition that may not end. In a body
/// such a call runs as it is written; at the top level nothing runs, so the
/// value is the checker's and it stops there (`lang.md` 2.2). A function is
/// a value form whatever its body calls, and is not run.
pub fn top_level_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    table: &mut Table,
    term: TermId,
    loc: Loc,
) -> Elab<'r, ()> {
    if matches!(ctx.cx().store().term(term), Some(Term::Lam(..))) {
        return Ok(());
    }
    match run(ctx, table, term) {
        Err(Stop::Stuck(
            stuck @ (Stuck::Extern(_)
            | Stuck::MayNotEnd(_)
            | Stuck::AsWritten(_)
            | Stuck::Unbounded(_)),
        )) => {
            let (head, what) = describe(ctx, loc, stuck);
            Err(ElabError::of(
                Diagnostic::new(
                    codes::CONST_IS_STUCK,
                    loc,
                    format!(
                        "the value of a top-level definition is computed by the checker, since nothing runs at the top level, and it is stuck at `{head}`, {what}: call it from a function"
                    ),
                )
                .with_data("head", Data::str(head))
                .with_data("what", Data::str(what)),
            ))
        }
        _ => Ok(()),
    }
}

/// The text of the source at a place, on one line, with no comment.
pub(crate) fn source_text<'r>(ctx: &Ctx<'_, 'r>, loc: Loc) -> String {
    let text = ctx.session().sources.text(loc.file);
    let start = loc.span.start as usize;
    let end = loc.span.end as usize;
    text.get(start..end)
        .unwrap_or("")
        .lines()
        .map(without_comment)
        .flat_map(str::split_whitespace)
        .collect::<Vec<_>>()
        .join(" ")
}

/// A line of source with its `//` comment cut off, where the `//` stands
/// outside a string literal.
fn without_comment(line: &str) -> &str {
    let mut in_string = false;
    let mut escaped = false;
    let mut previous = None;
    for (at, character) in line.char_indices() {
        match character {
            '\\' if in_string && !escaped => {
                escaped = true;
                previous = Some(character);
                continue;
            }
            '"' if !escaped => in_string = !in_string,
            '/' if !in_string && previous == Some('/') => {
                return line.get(..at.saturating_sub(1)).unwrap_or(line);
            }
            _ => {}
        }
        escaped = false;
        previous = Some(character);
    }
    line
}
