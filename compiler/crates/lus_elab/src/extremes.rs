//! `minimum` and `maximum` of an integer type (`lang.md` 2.12).
//!
//! The prelude writes each once, for every type with an order that runs. On
//! an integer type the machine has each as one instruction, the extern
//! `fixed_integer_minimum` or `fixed_integer_maximum`, whose equation
//! says which of the two it gave. So a call that leaves the order to the
//! table, on two values of one integer type, is that extern, and is bound in
//! front of its statement as an operator of arithmetic is (`hoist.rs`): its
//! value is the field `minimum` or `maximum`, and its equation `same` is a
//! hypothesis of the holes after it. In an erased position where no
//! statement stands it is the call in place, as an operator is there. A call
//! that writes the order, or whose operands are of any other type, is the
//! prelude's function.

use lus_core::ids::TermId;
use lus_core::library::Known;
use lus_core::value::Value;
use lus_syntax::ast::{Expr, ExprId};

use crate::call::{Applied, Entry};
use crate::ctx::{Ctx, InFront, Position};
use crate::error::{Elab, ElabError};

/// The extern of the machine a call stands for, and its two operands, when
/// it is a call of `minimum` or `maximum` of the prelude that writes the two
/// values and nothing else: both by position, or `a` then `b` by name. A
/// call that writes the order or the type is the prelude's function, and so
/// is one that writes `b` first, whose operands would not run in the order
/// they are bound in.
fn of_call<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<(Known, [ExprId; 2])> {
    let Expr::Call { head, args } = ctx.expr(expr) else {
        return None;
    };
    let global = crate::names::global_named(ctx, head)?;
    let builtins = *ctx.cx().signature().builtins();
    let machine = if builtins.global(Known::PreludeMinimum) == Some(global) {
        Known::FixedIntegersFixedIntegerMinimum
    } else if builtins.global(Known::PreludeMaximum) == Some(global) {
        Known::FixedIntegersFixedIntegerMaximum
    } else {
        return None;
    };
    let written = ctx.args(args);
    let [first, second] = written.as_slice() else {
        return None;
    };
    let in_order = match (first.name, second.name) {
        (None, None) => true,
        (Some(one), Some(other)) => ctx.text(one.sym) == "a" && ctx.text(other.sym) == "b",
        _ => false,
    };
    in_order.then_some((machine, [first.value, second.value]))
}

/// The two operands of a call that may be the extern of the machine, in the
/// order they run.
///
/// # Called by
///
/// `crate::hoist::operators`, `crate::hoist::taken_whole`.
pub(crate) fn operands<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<[ExprId; 2]> {
    of_call(ctx, expr).map(|(_, operands)| operands)
}

/// Whether a hoist point lists the call as it lists an operator: it may be
/// the extern of the machine, and no reading of the point has found it to
/// be the prelude's function.
///
/// # Called by
///
/// `crate::hoist::operators`, `crate::hoist::bindings` and the walks of
/// `hoist.rs` that tell an operator from a call.
pub(crate) fn binds_in_front<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    !ctx.left_operator(expr) && of_call(ctx, expr).is_some()
}

/// The call of the extern of the machine that a call of `minimum` or
/// `maximum` stands for, where its operands are of one integer type. The
/// operand with a type of its own is read first and gives the sign and the
/// width, and the other is checked against that type, as the operands of
/// an operator are (`lang.md` 2.12). `None` where the operands are of no
/// integer type, after reading them: the caller undoes that reading and
/// reads the call as the prelude's function.
///
/// # Cost
///
/// One `crate::expr::infer` of one operand, or of both where the first one's
/// type is still to be found, and one `crate::call::apply_named`.
///
/// # Called by
///
/// `crate::hoist::one_extreme`, `crate::hoist::whole_call`, [`call`].
pub(crate) fn machine_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
) -> Elab<'r, Option<Applied<'r>>> {
    let Some((machine, [a, b])) = of_call(ctx, expr) else {
        return Ok(None);
    };
    // Without the module `fixed_integers` there is no instruction to call, and the
    // prelude's function is what the program wrote.
    let Some(global) = ctx.cx().signature().builtins().global(machine) else {
        return Ok(None);
    };
    let typed_a = !crate::hoist::no_type_of_its_own(ctx, a);
    let typed_b = !crate::hoist::no_type_of_its_own(ctx, b);
    let (first, first_name, other, other_name) = match (typed_a, typed_b) {
        (true, _) => (a, "a", b, "b"),
        (false, true) => (b, "b", a, "a"),
        // Two literals: nothing gives them an integer type.
        (false, false) => return Ok(None),
    };
    let (term, ty) = crate::expr::infer(ctx, first)?;
    // A first operand whose type is still to be found takes it from the
    // other, where that one has a type of its own.
    let other_read = match ctx.force(&ty)? {
        Value::Flex(..) if !crate::hoist::no_type_of_its_own(ctx, other) => {
            Some(crate::expr::infer(ctx, other)?)
        }
        _ => None,
    };
    let keys = other_read.map_or(ty, |(_, other_ty)| other_ty);
    let mut entries: Vec<(&str, Entry<'r>)> = Vec::with_capacity(4);
    crate::hoist::key_entries(ctx, &keys, &mut entries)?;
    if entries.is_empty() {
        return Ok(None);
    }
    entries.push((first_name, Entry::Term(term, ty)));
    match other_read {
        Some((other_term, other_ty)) => {
            entries.push((other_name, Entry::Term(other_term, other_ty)))
        }
        None => entries.push((other_name, Entry::Expr(other))),
    }
    let origin = ctx.origin_of_expr(expr);
    crate::call::apply_named(ctx, global, &entries, origin, machine.name()).map(Some)
}

/// A call of `minimum` or `maximum` where it is read, before the call is
/// read as any other: the value of the extern a hoist point bound in front
/// of the statement, or in an erased position where no statement stands the
/// first field of the extern called in place, whose equation is then no
/// hypothesis (`lang.md` 2.12). `None` for any other call, and for one that
/// is the prelude's function.
///
/// # Called by
///
/// `crate::call::call`.
pub(crate) fn call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    if of_call(ctx, expr).is_none() {
        return Ok(None);
    }
    let erased = ctx.position() == Position::Erased;
    let origin = ctx.origin_of_expr(expr);
    let (term, ty) = match ctx.in_front(expr) {
        Some(InFront::Operator(level, bound_erased)) if bound_erased || !erased => {
            crate::operator::bound_use(ctx, expr, level)?
        }
        // A binding in front of a statement that runs, of a call in an
        // erased position, would run for a value nothing uses: the point is
        // read again with the call where it stands.
        Some(InFront::Operator(..)) => return Err(crate::operator::read_again(ctx, expr)),
        // Where the program runs and nothing was bound, no point reached the
        // call or one found it to be the prelude's function.
        _ if !erased => return Ok(None),
        _ => {
            let checkpoint = ctx.checkpoint();
            match machine_call(ctx, expr) {
                Ok(Some(applied)) => crate::hoist::first_field(ctx, &applied, origin)?,
                Err(
                    error @ (ElabError::Move(_) | ElabError::Bind(_) | ElabError::NotChecked(_)),
                ) => {
                    return Err(error);
                }
                // Read as the prelude's function, whose error is the one the
                // program is told.
                Ok(None) | Err(_) => {
                    ctx.rewind(checkpoint);
                    return Ok(None);
                }
            }
        }
    };
    match expected {
        Some(expected) => {
            let term = crate::expr::check_against(ctx, term, &ty, expected, origin)?;
            Ok(Some((term, *expected)))
        }
        None => Ok(Some((term, ty))),
    }
}
