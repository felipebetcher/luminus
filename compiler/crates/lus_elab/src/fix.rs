//! Local functions (m2.md B4).
//!
//! A `function` with a body and a self name that is not the top-level
//! definition being elaborated is a `Fix`; `function.rs` settles which it is
//! and calls this.
//!
//! The signature is elaborated as it is for any function, and then the self
//! name goes into scope on top of the binders: a `Fix` body stands under the
//! binders and then the function, which is index zero there, while the
//! telescope and the result do not stand under the function at all (m2.md A3).

use lus_core::error::CoreError;
use lus_core::ids::TermId;
use lus_core::term::{FixData, FixKind, Term, Unfold};
use lus_core::value::Value;
use lus_syntax::ast::{ExprId, FunctionId};

use crate::ctx::{Ctx, SelfFunction};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::function::{open_signature, signature};

/// `function f(binders) -> T { body }` inside a definition: a `Fix` that may
/// call itself.
pub fn infer_fix(ctx: &mut Ctx, expr: ExprId, id: FunctionId) -> Elab<(TermId, Value)> {
    let Some(data) = ctx.function(id) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let (Some(body), Some(written)) = (data.body, data.self_name) else {
        // `function.rs` calls this only for a function with both.
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let signature = signature(ctx, expr, id)?;
    let outer = signature.outer;
    // The function type stands outside the binders, so they go away while it
    // is read.
    ctx.truncate_locals(outer);
    let pi = ctx.eval(signature.pi)?;
    open_signature(ctx, &signature);
    let name = ctx.name(written.sym);
    // The self name comes after the binders, which is the order the body of a
    // `Fix` is read in (m2.md A3). So a parameter of the same name is hidden
    // by it, and not the other way round as at the top level (m2.md B12).
    ctx.push_self_function(Some(written.sym), name, pi.clone(), SelfFunction::Local);
    let result_ty = signature.result_ty.clone();
    let made = check(ctx, body, &result_ty);
    ctx.truncate_locals(outer);
    let body = made?;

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
