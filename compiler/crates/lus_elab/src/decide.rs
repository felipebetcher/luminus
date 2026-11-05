//! `decide(P)`: the decision of a claim of the table, which code computes
//! (`lang.md` 2.12).
//!
//! The claim is read by its head before each step of computing it, as 3.1
//! reads a goal, and stops at an entry: the order and the equality of two
//! values of an integer type, the three comparisons of floats, the equality
//! of two `Natural` or two `Integer`, and `Not` of any of them. Each entry is an
//! `external` of `machine.lus` or `floats.lus`, one instruction, or a ghost
//! function of the prelude by recursion; `Not` takes the decision of what it
//! negates with its two cases swapped. The decision's type is `Decision(P)`
//! with `P` as written.

use lus_core::error::CoreError;
use lus_core::eval::{Unfolding, force_at_with};
use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::library::Known;
use lus_core::region::Thin;
use lus_core::value::{Args, Elim, Head, UnfoldHead, Value};
use lus_diag::codes;
use lus_diag::diagnostic::Diagnostic;
use lus_syntax::ast::{Arg, Expr, ExprId, Range};

use crate::call::{Applied, Entry};
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// Where a call is `decide(P)`, its term and its type, `Decision(P)`; `None`
/// for any other call. A definition named `decide` in scope is called as
/// it is.
///
/// # Cost
///
/// One inference of the claim, then one force of its head for each step of
/// computing it, and one call of the entry.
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
    let Expr::Name(name) = ctx.expr(head) else {
        return Ok(None);
    };
    if ctx.text(name.sym) != "decide" || crate::names::resolve(ctx, name).is_ok() {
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
    let sort = Value::Sort(level, lus_core::term::SortClass::Any);
    let claim = crate::expr::check(ctx, arg.value, &sort)?;
    let value = ctx.eval(claim)?;
    let origin = ctx.origin_of_expr(expr);
    let Some(made) = decided(ctx, &value, origin, 0)? else {
        let names = ctx.names();
        let shown = ctx.show(&value, &names);
        let loc = ctx.expr_loc(arg.value);
        return Err(ElabError::of(Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!(
                "`decide` takes a claim of its table, a comparison of two numbers of the machine, two floats or two `Natural` or `Integer`, or `Not` of one: `{shown}` is none"
            ),
        )));
    };
    let builtins = *ctx.cx().signature().builtins();
    let Some(decision) = builtins.type_con(Known::PreludeDecision) else {
        return Ok(Some((made.term, made.result)));
    };
    let wanted = Value::TypeCon(decision, ctx.cx().region().run(vec![value]));
    let term = crate::expr::check_against(ctx, made.term, &made.result, &wanted, origin)?;
    Ok(Some((term, wanted)))
}

/// The call that decides `claim`, read by its head before each step.
fn decided<'r>(
    ctx: &mut Ctx<'_, 'r>,
    claim: &Value<'r>,
    origin: Origin,
    rec: u32,
) -> Elab<'r, Option<Applied<'r>>> {
    if rec >= 64 {
        return Ok(None);
    }
    let builtins = *ctx.cx().signature().builtins();
    let folded = force_at_with(ctx.cx(), *claim, 0, Unfolding::No)?;
    if let Some((id, args)) = global_call(&folded) {
        let is = |known: Known| builtins.global(known) == Some(id);
        if is(Known::PreludeNot) {
            let Some(inner) = args.first().copied() else {
                return Ok(None);
            };
            let Some(made) = decided(ctx, &inner, origin, rec + 1)? else {
                return Ok(None);
            };
            let Some(not) = builtins.global(Known::PreludeDecideNot) else {
                return Ok(None);
            };
            let quoted = ctx.quote(&inner)?;
            let sort = crate::numbers::type_here(ctx, quoted)?;
            let entries = [
                ("P", Entry::Term(quoted, sort)),
                ("decided", Entry::Term(made.term, made.result)),
            ];
            return crate::call::apply_named(ctx, not, &entries, origin, "decide_not").map(Some);
        }
        let entry = [
            (Known::MachineLess, Known::MachineLt),
            (Known::MachineLessEqual, Known::MachineLe),
            (Known::FloatsBefore, Known::FloatsLess),
            (Known::FloatsNotAfter, Known::FloatsLessEqual),
            (Known::FloatsSame, Known::FloatsEqual),
        ]
        .into_iter()
        .find(|(claim, _)| is(*claim))
        .map(|(_, entry)| entry);
        if let Some(entry) = entry {
            return call_with_all(ctx, entry, &args, origin);
        }
    }
    if let Value::TypeCon(id, args) = folded
        && builtins.type_con(Known::PreludeEq) == Some(id)
        && let [ty, left, right] = args.as_slice()
    {
        let ty = ctx.force(ty)?;
        let entry = match crate::numbers::number_of(ctx, &ty)? {
            Some(crate::numbers::Number::Nat) => Some((Known::PreludeEqNat, ["a", "b"])),
            Some(crate::numbers::Number::Int) => Some((Known::PreludeEqInt, ["x", "y"])),
            None => None,
        };
        if let Some((known, [one, other])) = entry {
            let Some(global) = builtins.global(known) else {
                return Ok(None);
            };
            let entries = [
                (one, side(ctx, left, &ty)?),
                (other, side(ctx, right, &ty)?),
            ];
            return crate::call::apply_named(ctx, global, &entries, origin, known.name()).map(Some);
        }
        if let Some((sign, width)) = lus_core::integer::keys_at(ctx.cx(), &ty, 0)? {
            let args: Vec<Value<'r>> = vec![sign, width, *left, *right];
            return call_with_all(ctx, Known::MachineEq, &args, origin);
        }
        return Ok(None);
    }
    match folded {
        Value::Unfold(_, _, lazy) => {
            let next = lazy.get(ctx.cx(), 0)?;
            decided(ctx, &next, origin, rec + 1)
        }
        _ => Ok(None),
    }
}

/// A call of `known` given every argument, keys and operands, by position
/// in the order of its binders.
fn call_with_all<'r>(
    ctx: &mut Ctx<'_, 'r>,
    known: Known,
    args: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, Option<Applied<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(global) = builtins.global(known) else {
        return Ok(None);
    };
    let binders = binder_names(ctx, global)?;
    if binders.len() != args.len() {
        return Ok(None);
    }
    let mut entries: Vec<(&str, Entry<'r>)> = Vec::with_capacity(args.len());
    let mut owned: Vec<(String, TermId, Value<'r>)> = Vec::with_capacity(args.len());
    for (name, value) in binders.into_iter().zip(args) {
        let term = ctx.quote(value)?;
        let ty = crate::numbers::type_here(ctx, term)?;
        owned.push((name, term, ty));
    }
    for (name, term, ty) in &owned {
        entries.push((name.as_str(), Entry::Term(*term, *ty)));
    }
    crate::call::apply_named(ctx, global, &entries, origin, known.name()).map(Some)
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

/// One side of an equality as an entry of type `ty`.
fn side<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>, ty: &Value<'r>) -> Elab<'r, Entry<'r>> {
    let term = ctx.quote(value)?;
    Ok(Entry::Term(term, *ty))
}

/// A global applied to its arguments, whether it has a body to unfold or not.
fn global_call<'r>(value: &Value<'r>) -> Option<(GlobalId, Args<'r>)> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id), spine) => (*id, spine),
        Value::Unfold(UnfoldHead::Global(id), spine, _) => (*id, spine),
        _ => return None,
    };
    let args = match spine.as_slice() {
        [] => Thin::empty(),
        [Elim::App(args)] => Args::clone(args),
        _ => return None,
    };
    Some((id, args))
}
