//! `const` and keys at the end of a definition (`lang.md` 2.15).
//!
//! A `const e` is run by the checker once the holes of its definition are
//! decided: the unknown that stood for its value is solved with the value
//! form, or the definition fails with the head that stopped it. An argument
//! given to a key has to be closed. And the runtime code of the definition
//! may hold no closed computation that does not say `const`.

use std::cell::RefCell;
use std::collections::BTreeSet;

use lus_core::check::closed::{self, Table};
use lus_core::class::Class4;
use lus_core::ids::{Lvl, Mark, Origin, TermId};
use lus_core::strict::{self, STEP_LIMIT, Scope, Stop, Stuck};
use lus_core::term::Term;
use lus_core::value::{Head, Value};
use lus_core::zonk::zonk;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;

use crate::ctx::{ConstSite, Ctx, KeySite, LocalKind};
use crate::error::{Elab, ElabError};
use crate::roles;

/// Runs every `const` of the definition and solves the unknown that stood for
/// each with its value form. A `const` stuck only at a key is left as it is
/// written, since the key has a value at each instance and none here; the
/// origins of those are given back, so that the rule of closed computations
/// passes them.
pub fn settle(ctx: &mut Ctx, table: &mut Table) -> Elab<BTreeSet<Origin>> {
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

/// One `const`, in its own scope.
fn settle_one(ctx: &mut Ctx, table: &mut Table, site: &ConstSite) -> Elab<Option<Origin>> {
    let depth = ctx.depth();
    let term = zonk(ctx.cx_mut(), depth, site.term)?;
    if roles::class_here(ctx, &site.ty)? == Class4::Zero {
        return Err(prefix(
            site.loc,
            "a term of class `0` is the checker's already: `const` adds nothing",
        ));
    }
    if is_value_form(ctx, term) {
        return Err(prefix(
            site.loc,
            "a value form has nothing to compute: write it without `const`",
        ));
    }
    let mut types = vec![Value::U64(0); depth.0 as usize];
    for local in ctx.locals() {
        if local.kind.binds()
            && let Some(slot) = types.get_mut(local.level.0 as usize)
        {
            *slot = local.ty.clone();
        }
    }
    let env = ctx.env().clone();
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
    let origin = ctx.cx().store().origin(term).unwrap_or(Origin::CHECKER);
    match outcome {
        Ok((value, _)) => {
            let written = strict::write_back(ctx.cx_mut(), depth, &value).map_err(stop_error)?;
            let value = ctx.eval(written)?;
            ctx.unify(origin, &site.stands_for, &value)?;
            Ok(None)
        }
        Err(Stop::Stuck(Stuck::Var(level))) if !runs(ctx, level)? => {
            // A key has a value at each instance and none here: the term
            // stays, and each instance knows it (`lang.md` 2.15).
            let value = ctx.eval(term)?;
            ctx.unify(origin, &site.stands_for, &value)?;
            Ok(Some(site.inner))
        }
        Err(Stop::Stuck(stuck)) => Err(stuck_error(ctx, site.loc, stuck)),
        Err(Stop::CutShort) => Err(ElabError::of(
            Diagnostic::new(
                codes::CONST_EVALUATION_CUT_SHORT,
                site.loc,
                format!(
                    "the evaluation of this `const` was cut short at the limit of {} steps",
                    "10,000,000"
                ),
            )
            .with_data("limit", Data::str("10,000,000")),
        )),
        Err(Stop::Core(error)) => Err(ElabError::Core(error)),
    }
}

/// A failure of writing back, which can only be the core's.
fn stop_error(stop: Stop) -> ElabError {
    match stop {
        Stop::Core(error) => ElabError::Core(error),
        _ => ElabError::Core(lus_core::error::CoreError::TooDeep),
    }
}

/// LUS2018 at a `const`.
fn prefix(loc: Loc, why: &str) -> ElabError {
    ElabError::of(
        Diagnostic::new(codes::PREFIX_DOES_NOT_FIT, loc, why.to_string())
            .with_data("reason", Data::str(why)),
    )
}

/// True when a term of the scope is a value form as it is written: a
/// literal, a string, a lambda, a name, or a constructor with nothing given.
/// A `const` on one adds nothing (`lang.md` 2.15).
fn is_value_form(ctx: &Ctx, term: TermId) -> bool {
    matches!(
        ctx.cx().store().term(term),
        Some(
            Term::U64(_)
                | Term::Nat(_)
                | Term::Str(_)
                | Term::Lam(..)
                | Term::Ctor(_)
                | Term::Global(_)
                | Term::Var(_)
        )
    )
}

/// True when the variable at that level is a runtime variable of the scope:
/// a parameter, a state or a pattern name that is no key, is not written
/// `0` and whose type is not of class `0` (`lang.md` 2.15).
fn runs(ctx: &mut Ctx, level: Lvl) -> Elab<bool> {
    let Some(local) = ctx
        .locals()
        .iter()
        .find(|local| local.level == level && local.kind.binds())
        .cloned()
    else {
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
fn local_name(ctx: &Ctx, level: Lvl) -> String {
    ctx.locals()
        .iter()
        .find(|local| local.level == level && local.kind.binds())
        .map(|local| ctx.text_of(local.name))
        .unwrap_or_else(|| "_".to_string())
}

/// LUS2029: a `const` stuck at a head, named with what it is.
fn stuck_error(ctx: &Ctx, loc: Loc, stuck: Stuck) -> ElabError {
    let global = |id| {
        ctx.cx()
            .signature()
            .global(id)
            .map(|decl| ctx.text_of(decl.name))
            .unwrap_or_default()
    };
    let (head, what) = match stuck {
        Stuck::Var(level) => (local_name(ctx, level), "a parameter".to_string()),
        Stuck::Extern(id) => (global(id), "an extern with no equation".to_string()),
        Stuck::MayNotEnd(id) => (global(id), "which may not end".to_string()),
        Stuck::Unbounded(id) => (
            ctx.cx()
                .store()
                .fix_data(id)
                .map(|data| ctx.text_of(data.name))
                .unwrap_or_else(|| "loop".to_string()),
            "an `unbounded` loop, which may not end".to_string(),
        ),
        Stuck::Cell(id) => (
            global(id),
            "which needs a cell, and no constant has one".to_string(),
        ),
        Stuck::Meta(_) => (
            "_".to_string(),
            "a value the checker could not infer".to_string(),
        ),
    };
    ElabError::of(
        Diagnostic::new(
            codes::CONST_IS_STUCK,
            loc,
            format!("this `const` is stuck at `{head}`, {what}"),
        )
        .with_data("head", Data::str(head))
        .with_data("what", Data::str(what)),
    )
}

/// LUS2030: every argument given to a key is closed (`lang.md` 2.15).
pub fn check_keys(ctx: &mut Ctx) -> Elab<()> {
    for site in ctx.take_key_sites() {
        let was = ctx.enter_scope(site.scope.clone());
        let outcome = check_key(ctx, &site);
        ctx.enter_scope(was);
        outcome?;
    }
    Ok(())
}

/// One argument given to a key, in the scope of its call.
fn check_key(ctx: &mut Ctx, site: &KeySite) -> Elab<()> {
    let value = ctx.force(&site.value)?;
    let Some(level) = runtime_variable(ctx, &value, 0)? else {
        return Ok(());
    };
    let variable = local_name(ctx, level);
    let instances = instances_of(ctx, &site.ty)?;
    let name = &site.name;
    let message = match instances.first() {
        Some(first) => format!(
            "`{name}` is a key: give it an instance, `{name} = {first}`; it mentions `{variable}`, which runs"
        ),
        None => {
            format!("`{name}` is a key: give it a constant; it mentions `{variable}`, which runs")
        }
    };
    Err(ElabError::of(
        Diagnostic::new(codes::KEY_NOT_CLOSED, site.loc, message)
            .with_data("key", Data::str(name.clone()))
            .with_data("variable", Data::str(variable))
            .with_data(
                "instances",
                Data::List(instances.into_iter().map(Data::Str).collect()),
            ),
    ))
}

/// The first runtime variable a value mentions where it runs: at its head,
/// in the arguments of a call or a constructor, or in the fields of a tuple.
/// A closure is not looked into: what it captures is the rule of lambdas.
fn runtime_variable(ctx: &mut Ctx, value: &Value, depth: u32) -> Elab<Option<Lvl>> {
    if depth > 64 {
        return Ok(None);
    }
    let next = depth.saturating_add(1);
    let spine = match value {
        Value::Rigid(Head::Var(level), spine) => {
            if runs(ctx, *level)? {
                return Ok(Some(*level));
            }
            spine.clone()
        }
        Value::Rigid(_, spine) | Value::Unfold(_, spine, _) => spine.clone(),
        Value::Ctor(_, args) | Value::Tuple(_, args) => {
            for arg in args.iter() {
                let forced = ctx.force(arg)?;
                if let Some(level) = runtime_variable(ctx, &forced, next)? {
                    return Ok(Some(level));
                }
            }
            return Ok(None);
        }
        _ => return Ok(None),
    };
    for elim in spine {
        if let lus_core::value::Elim::App(args) = elim {
            for arg in args.iter() {
                let forced = ctx.force(arg)?;
                if let Some(level) = runtime_variable(ctx, &forced, next)? {
                    return Ok(Some(level));
                }
            }
        }
    }
    Ok(None)
}

/// The top-level definitions whose type is the same type former as a key's,
/// by their full names: the instances a message about a key lists
/// (`lang.md` 4.7).
fn instances_of(ctx: &mut Ctx, ty: &Value) -> Elab<Vec<String>> {
    let Value::TypeCon(wanted, _) = ctx.force(ty)? else {
        return Ok(Vec::new());
    };
    let count = ctx.cx().signature().global_count();
    let mut found = Vec::new();
    for index in 0..count {
        let id = lus_core::ids::GlobalId::new(index);
        let Some(decl) = ctx.cx().signature().global(id).copied() else {
            continue;
        };
        if decl.body.is_none() {
            continue;
        }
        let ty = ctx.eval(decl.ty)?;
        if let Value::TypeCon(former, _) = ctx.force(&ty)?
            && former == wanted
            && let Some(item) = ctx.item_of_global(id)
        {
            let module = ctx.session().short_name(item.module).to_string();
            found.push(format!("{module}.{}", ctx.text_of(decl.name)));
        }
    }
    Ok(found)
}

/// LUS2028: the first closed computation of the runtime code of a definition
/// written without `const` (`lang.md` 2.15).
pub fn closed_computations(
    ctx: &mut Ctx,
    table: &mut Table,
    term: TermId,
    kept: &BTreeSet<Origin>,
) -> Elab<()> {
    let skip = |origin: Origin| origin.is_checker() || kept.contains(&origin);
    let found = {
        let (cx, levels) = ctx.core_mut();
        closed::closed_computations(cx, levels, table, term, &skip)
    };
    // A term the walk cannot read is the business of the passes that read
    // it after this; the rule of closed computations says nothing of it.
    let Ok(found) = found else {
        return Ok(());
    };
    let Some(first) = found.first() else {
        return Ok(());
    };
    let loc = ctx.loc(first.origin);
    let text = source_text(ctx, loc);
    // `const` binds tighter than an operator (`lang.md` 2.15), so a sum takes
    // braces to be computed whole.
    let written = if [" + ", " - ", " / ", " < ", " == "]
        .iter()
        .any(|operator| text.contains(operator))
    {
        format!("const {{ {text} }}")
    } else {
        format!("const {text}")
    };
    Err(ElabError::of(
        Diagnostic::new(
            codes::CLOSED_COMPUTATION_WITHOUT_CONST,
            loc,
            format!(
                "`{text}` depends on nothing: write `{written}` for the checker to compute it, or give it an input"
            ),
        )
        .with_data("term", Data::str(text)),
    ))
}

/// The text of the source at a place, on one line.
fn source_text(ctx: &Ctx, loc: Loc) -> String {
    let text = ctx.session().sources.text(loc.file);
    let start = loc.span.start as usize;
    let end = loc.span.end as usize;
    text.get(start..end)
        .unwrap_or("")
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}
