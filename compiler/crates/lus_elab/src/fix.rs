//! Local functions.
//!
//! A `function` with a body that calls itself and that is not the top-level
//! definition being elaborated is a `Fix`; `function.rs` settles which it is
//! and calls this.
//!
//! The signature is elaborated as it is for any function, and then the self
//! name goes into scope on top of the binders: a `Fix` body stands under the
//! binders and then the function, which is index zero there, while the
//! telescope and the result do not stand under the function at all.

use lus_core::error::CoreError;
use lus_core::ids::TermId;
use lus_core::term::{FixData, FixKind, PiClass, Term, Unfold};
use lus_core::value::Value;
use lus_syntax::ast::{ExprId, FunctionId};

use crate::ctx::{Ctx, SelfFunction};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::function::{open_signature, signature_of_class};

/// `function [label] (binders) -> T { body }` inside a definition, whose body
/// calls itself: a `Fix`. `written` is the class written before `function`,
/// which the roles of the binders follow (`lang.md` 2.3 and 2.5).
pub fn infer_fix<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    id: FunctionId,
    written: PiClass,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(body) = data.body else {
        // `function.rs` calls this only for a function with a body.
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let signature = signature_of_class(ctx, expr, id, written)?;
    let outer = signature.outer;
    // The function type stands outside the binders, so they go away while it
    // is read.
    ctx.truncate(outer);
    let pi = ctx.eval(signature.pi)?;
    let ran = ctx.set_body_runs(signature.runs);
    let around = ctx.enter_body(signature.tracked);
    let first_parameter = ctx.mark();
    open_signature(ctx, &signature);
    // The binders of the body, in order: the parameters, then the function.
    let mut bound: Vec<_> = ctx
        .locals_since(first_parameter)
        .iter()
        .filter(|local| local.kind.binds())
        .map(|local| local.id)
        .collect();
    let name = match data.label {
        Some(label) => ctx.name(label.sym),
        None => ctx.no_name(),
    };
    // The self name comes after the binders, which is the order the body of a
    // `Fix` is read with the self name after the binders. So a parameter of the
    // same name is hidden by it, and not in reverse as at the top level. With
    // no label, `self` is the one name of it (`lang.md` 2.1).
    let itself = ctx.push_self_function(
        data.label.map(|label| label.sym),
        name,
        pi,
        SelfFunction::Local,
    );
    bound.push(itself);
    let result_ty = signature.result_ty;
    // A parameter whose address the body takes is a cell from the start of
    // the body (`lang.md` 2.10).
    let nodes = [lus_syntax::ast::NodeId::Expr(body)];
    let made = crate::memory::with_cells(ctx, first_parameter, &nodes, body, origin, &mut |ctx| {
        check(ctx, body, &result_ty)
    });
    ctx.leave_body(around);
    ctx.set_body_runs(ran);
    ctx.truncate(outer);
    let body = ctx.close_over(made?, &bound)?;

    let id = ctx.cx_mut().store_mut().add_fix(FixData {
        name,
        kind: FixKind::Function,
        telescope: signature.telescope,
        result: signature.result,
        body,
        // Only an `unbounded` loop is opaque, and `unbounded` is for loops
        // only (`lang.md` 2.8).
        unfold: Unfold::Transparent,
    });
    let term = ctx.add(Term::Fix(id), origin);
    Ok((term, pi))
}
