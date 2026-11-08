//! `decide(P)`: the decision of a proposition of the table, which code
//! computes (`lang.md` 2.12).
//!
//! The proposition is read by its head before each step of computing it, as
//! 3.1 reads a goal, and stops at an entry: the order and the equality of
//! two values of an integer type, the three comparisons of floats, the order
//! and the equality of two `Natural`, two `Integer` or two parts, the
//! equality of two addresses, and `Not` of any of them. Each entry is an
//! `external` of `fixed_integers.lus`, `floats.lus` or `memory.lus`, one
//! instruction, or a ghost function by recursion of the prelude or of
//! `memory.lus`. `Not` of an equality of the machine is the inverse
//! instruction; `Not` of any other entry takes the decision of what it
//! negates with its two cases swapped. The decision's type is `Decision(P)`
//! with `P` as written.

use lus_core::arith::goal::{Decision, Entry as GoalEntry};
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::Diagnostic;
use lus_syntax::ast::{Arg, Expr, ExprId, Range};
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, Origin, TermId};
use lus_term::library::Known;

use crate::call::{Applied, Entry};
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// Where a call is `decide(P)`, its term and its type, `Decision(P)`; `None`
/// for any other call. A definition named `decide` in scope is called as
/// it is.
///
/// # Cost
///
/// One inference of the proposition, then one force of its head for each
/// step of computing it, and one call of the entry.
///
/// # Called by
///
/// `crate::expr::check`, `crate::expr::infer`.
pub(crate) fn form<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    head: ExprId,
    args: Range<Arg>,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    if !is_form(ctx, head) {
        return Ok(None);
    }
    let args = ctx.args(args);
    let [arg] = args.as_slice() else {
        return Ok(None);
    };
    if arg.name.is_some() {
        return Ok(None);
    }
    // The argument is read where a sort is expected, so a comparison in it
    // is its claim (`lang.md` 2.12).
    let level = ctx.fresh_level();
    let sort = Value::Sort(level, lus_term::term::SortClass::Any);
    let claim = crate::expr::check(ctx, arg.value, &sort)?;
    crate::numbers::spelled_decide(ctx, expr, arg.value);
    let value = ctx.eval(claim)?;
    let origin = ctx.origin_of_expr(expr);
    let Some(made) = decided(ctx, &value, origin)? else {
        let names = ctx.names();
        let shown = ctx.show(&value, &names);
        let loc = ctx.expr_loc(arg.value);
        return Err(ElabError::of(Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!(
                "`decide` takes a proposition of its table, the order or the equality of two values of an integer type, two `Natural`, two `Integer` or two parts, a comparison of two floats, the equality of two addresses, or `Not` of one: `{shown}` is none"
            ),
        )));
    };
    let builtins = *ctx.cx().signature().builtins();
    let Some(decision) = builtins.type_con(Known::PreludeDecision) else {
        return Ok(Some((made.term, made.result)));
    };
    let wanted =
        lus_core::make::type_con_value(ctx.cx(), decision, ctx.cx().region().run(vec![value]));
    let term = crate::expr::check_against(ctx, made.term, &made.result, &wanted, origin)?;
    Ok(Some((term, wanted)))
}

/// True when a call of `head` is the form `decide(P)`: the name `decide`
/// where no definition of that name is in scope.
///
/// # Called by
///
/// [`form`], `crate::hoist::operators`.
pub(crate) fn is_form<'r>(ctx: &mut Ctx<'_, 'r>, head: ExprId) -> bool {
    let Expr::Name(name) = ctx.expr(head) else {
        return false;
    };
    ctx.text(name.sym) == "decide" && crate::names::resolve(ctx, name).is_err()
}

/// The call that decides `claim`, read by its head before each step, or
/// `None` where no step reaches an entry of the table (`lang.md` 2.12).
///
/// # Cost
///
/// One [`lus_core::arith::goal::decision`] of the claim, and one call of the
/// entry, or one for each `Not` around it.
///
/// # Called by
///
/// [`form`], `crate::numbers::decided_comparison`.
pub(crate) fn decided<'r>(
    ctx: &mut Ctx<'_, 'r>,
    claim: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Applied<'r>>> {
    let Some(decision) = lus_core::arith::goal::decision(ctx.cx(), claim)? else {
        return Ok(None);
    };
    applied(ctx, decision, origin)
}

/// The term of a decision: the call of its entry, or `decide_not` around the
/// decision of what a `Not` negates.
fn applied<'r>(
    ctx: &mut Ctx<'_, 'r>,
    decision: Decision<'r>,
    origin: Origin,
) -> Elab<'r, Option<Applied<'r>>> {
    let (inner, decision) = match decision {
        Decision::Entry(found) => return call_with_all(ctx, found, origin),
        Decision::Not(inner, decision) => (inner, *decision),
    };
    let Some(made) = applied(ctx, decision, origin)? else {
        return Ok(None);
    };
    let Some(not) = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeDecideNot)
    else {
        return Ok(None);
    };
    let quoted = ctx.quote(&inner)?;
    let sort = crate::numbers::type_here(ctx, quoted)?;
    let entries = [
        ("P", Entry::Term(quoted, sort)),
        ("decided", Entry::Term(made.term, made.result)),
    ];
    crate::call::apply_named(ctx, not, &entries, origin, "decide_not").map(Some)
}

/// A call of an entry given every argument, keys and operands, by name in
/// the order of its binders.
fn call_with_all<'r>(
    ctx: &mut Ctx<'_, 'r>,
    found: GoalEntry<'r>,
    origin: Origin,
) -> Elab<'r, Option<Applied<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(global) = builtins.global(found.known) else {
        return Ok(None);
    };
    let binders = binder_names(ctx, global)?;
    if binders.len() != found.args.len() {
        return Ok(None);
    }
    let first_operand = found.args.len().saturating_sub(2);
    let mut owned: Vec<(String, TermId, Value<'r>)> = Vec::with_capacity(found.args.len());
    for (at, (name, value)) in binders.into_iter().zip(&found.args).enumerate() {
        let term = ctx.quote(value)?;
        let ty = match (at >= first_operand, found.operands) {
            (true, Some(ty)) => ty,
            _ => crate::numbers::type_here(ctx, term)?,
        };
        owned.push((name, term, ty));
    }
    let entries: Vec<(&str, Entry<'r>)> = owned
        .iter()
        .map(|(name, term, ty)| (name.as_str(), Entry::Term(*term, *ty)))
        .collect();
    crate::call::apply_named(ctx, global, &entries, origin, found.known.name()).map(Some)
}

/// The names of the binders of a global's function type.
fn binder_names<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId) -> Elab<'r, Vec<String>> {
    let fun_ty = crate::expr::global_type(ctx, global)?;
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    Ok(binders
        .iter()
        .map(|binder| ctx.text_of(binder.name))
        .collect())
}
