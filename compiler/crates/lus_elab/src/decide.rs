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
    let sort = Value::Sort(level, lus_core::term::SortClass::Any);
    let claim = crate::expr::check(ctx, arg.value, &sort)?;
    crate::numbers::spelled_decide(ctx, expr, arg.value);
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
                "`decide` takes a proposition of its table, the order or the equality of two values of an integer type, two `Natural`, two `Integer` or two parts, a comparison of two floats, the equality of two addresses, or `Not` of one: `{shown}` is none"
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
/// One force of the head for each step of computing the claim, at most 64,
/// and one call of the entry, or one for each `Not` around it.
///
/// # Called by
///
/// [`form`], `crate::holes`, which decides a goal of the table this way.
pub(crate) fn decided<'r>(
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
    if let Some((id, args)) = global_call(&folded)
        && builtins.global(Known::PreludeNot) == Some(id)
    {
        let Some(inner) = args.first().copied() else {
            return Ok(None);
        };
        // The inequality of two integers, of two floats and of two addresses
        // is one instruction, the inverse of the equality, as `!=` is.
        if let Some(found) = entry(ctx, &inner, true)? {
            return call_with_all(ctx, found, origin);
        }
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
    if let Some(found) = entry(ctx, &folded, false)? {
        return call_with_all(ctx, found, origin);
    }
    match folded {
        Value::Unfold(_, _, lazy) => {
            let next = lazy.get(ctx.cx(), 0)?;
            decided(ctx, &next, origin, rec + 1)
        }
        _ => Ok(None),
    }
}

/// The claims of the table read by their global head, before it unfolds:
/// the claim, its entry, and the type of the two operands where the entry
/// is a ghost function of them alone. `NaturalLess` is read before it
/// unfolds to `NaturalLessOrEqual`.
const BY_HEAD: [(Known, Known, Option<Known>); 11] = [
    (
        Known::FixedIntegersFixedIntegerLess,
        Known::FixedIntegersDecideFixedIntegerLess,
        None,
    ),
    (
        Known::FixedIntegersFixedIntegerLessOrEqual,
        Known::FixedIntegersDecideFixedIntegerLessOrEqual,
        None,
    ),
    (Known::FloatsBefore, Known::FloatsDecideBefore, None),
    (
        Known::FloatsBeforeOrSame,
        Known::FloatsDecideBeforeOrSame,
        None,
    ),
    (Known::FloatsSame, Known::FloatsDecideSame, None),
    (
        Known::PreludeNaturalLess,
        Known::PreludeDecideNaturalLess,
        Some(Known::PreludeNatural),
    ),
    (
        Known::PreludeNaturalLessOrEqual,
        Known::PreludeDecideNaturalLessOrEqual,
        Some(Known::PreludeNatural),
    ),
    (
        Known::PreludeIntegerLess,
        Known::PreludeDecideIntegerLess,
        Some(Known::PreludeInteger),
    ),
    (
        Known::PreludeIntegerLessOrEqual,
        Known::PreludeDecideIntegerLessOrEqual,
        Some(Known::PreludeInteger),
    ),
    (
        Known::MemoryPartLess,
        Known::MemoryDecidePartLess,
        Some(Known::MemoryPart),
    ),
    (
        Known::MemoryPartLessOrEqual,
        Known::MemoryDecidePartLessOrEqual,
        Some(Known::MemoryPart),
    ),
];

/// The claims under `Not` that one instruction decides, read by their
/// global head, with that instruction.
const INVERSE_BY_HEAD: [(Known, Known, Option<Known>); 1] =
    [(Known::FloatsSame, Known::FloatsDecideNotSame, None)];

/// An entry of the table and every argument it takes, by position in the
/// order of its binders.
struct Found<'r> {
    /// The entry.
    known: Known,
    /// Its arguments.
    args: Vec<Value<'r>>,
    /// The type of its last two arguments, the operands, where it is known
    /// without asking the core.
    operands: Option<Value<'r>>,
}

/// The entry that decides `claim` as it stands, with no step of computing
/// it. With `negated`, the claim stands under `Not`, and the entry is the
/// instruction that decides `Not` of it, where one does.
fn entry<'r>(
    ctx: &mut Ctx<'_, 'r>,
    claim: &Value<'r>,
    negated: bool,
) -> Elab<'r, Option<Found<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let folded = force_at_with(ctx.cx(), *claim, 0, Unfolding::No)?;
    if let Some((id, args)) = global_call(&folded) {
        let table: &[(Known, Known, Option<Known>)] = match negated {
            false => &BY_HEAD,
            true => &INVERSE_BY_HEAD,
        };
        let Some((_, known, operands)) = table
            .iter()
            .find(|(head, _, _)| builtins.global(*head) == Some(id))
            .copied()
        else {
            return Ok(None);
        };
        let operands = operands
            .and_then(|number| builtins.type_con(number))
            .map(|number| Value::TypeCon(number, ctx.cx().region().run(Vec::new())));
        return Ok(Some(Found {
            known,
            args: args.to_vec(),
            operands,
        }));
    }
    let Value::TypeCon(id, args) = folded else {
        return Ok(None);
    };
    if builtins.type_con(Known::PreludeEqual) != Some(id) {
        return Ok(None);
    }
    let [ty, left, right] = args.as_slice() else {
        return Ok(None);
    };
    // Two addresses are compared by their numbers, one instruction each way.
    if let Some((pointee, at_left, at_right)) = addresses(ctx, left, right)? {
        let known = match negated {
            false => Known::MemoryDecideAddressEqual,
            true => Known::MemoryDecideAddressNotEqual,
        };
        return Ok(Some(Found {
            known,
            args: vec![pointee, at_left, at_right],
            operands: None,
        }));
    }
    let ty = ctx.force(ty)?;
    if let Some((sign, width)) = lus_core::integer::keys_at(ctx.cx(), &ty, 0)? {
        let known = match negated {
            false => Known::FixedIntegersDecideFixedIntegerEqual,
            true => Known::FixedIntegersDecideFixedIntegerNotEqual,
        };
        return Ok(Some(Found {
            known,
            args: vec![sign, width, *left, *right],
            operands: Some(ty),
        }));
    }
    // The equality of two numbers of the prelude or two parts is a ghost
    // function by recursion, and `Not` of it is `decide_not` around it.
    if negated {
        return Ok(None);
    }
    let known = match crate::numbers::number_of(ctx, &ty)? {
        Some(crate::numbers::Number::Nat) => Known::PreludeDecideNaturalEqual,
        Some(crate::numbers::Number::Int) => Known::PreludeDecideIntegerEqual,
        None if crate::numbers::is_part(ctx, &ty) => Known::MemoryDecidePartEqual,
        None => return Ok(None),
    };
    Ok(Some(Found {
        known,
        args: vec![*left, *right],
        operands: Some(ty),
    }))
}

/// The type pointed to and the two pointers, where both sides of an
/// equality are `address(at = p)`.
fn addresses<'r>(
    ctx: &mut Ctx<'_, 'r>,
    left: &Value<'r>,
    right: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(address) = builtins.global(Known::MemoryAddress) else {
        return Ok(None);
    };
    let left = force_at_with(ctx.cx(), *left, 0, Unfolding::No)?;
    let right = force_at_with(ctx.cx(), *right, 0, Unfolding::No)?;
    let (Some((one, of_left)), Some((other, of_right))) = (global_call(&left), global_call(&right))
    else {
        return Ok(None);
    };
    if one != address || other != address {
        return Ok(None);
    }
    let ([pointee, at_left], [_, at_right]) = (of_left.as_slice(), of_right.as_slice()) else {
        return Ok(None);
    };
    Ok(Some((*pointee, *at_left, *at_right)))
}

/// A call of an entry given every argument, keys and operands, by name in
/// the order of its binders.
fn call_with_all<'r>(
    ctx: &mut Ctx<'_, 'r>,
    found: Found<'r>,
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

/// A global applied to its arguments, whether it has a body to unfold or not.
fn global_call<'r>(value: &Value<'r>) -> Option<(GlobalId, Args<'r>)> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id, ..), spine) => (*id, spine),
        Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => (*id, spine),
        _ => return None,
    };
    let args = match spine.as_slice() {
        [] => Thin::empty(),
        [Elim::App(args)] => Args::clone(args),
        _ => return None,
    };
    Some((id, args))
}
