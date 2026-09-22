//! `loop` and `decreases` (`lang.md` 2.14 and 2.8).
//!
//! These entry points keep the same LUS9001 diagnostics as the expression,
//! function and call paths. The implementation is shared with `measure.rs`.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{Arg, ExprId, FunctionId, LoopId, Range};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// A `loop` whose type nothing says.
pub fn infer_loop(ctx: &mut Ctx, expr: ExprId, id: LoopId) -> Elab<(TermId, Value)> {
    let _ = id;
    Err(ElabError::not_built_yet(ctx.expr_loc(expr), "a `loop`"))
}

/// A `loop` against the type its place asks for.
pub fn check_loop(ctx: &mut Ctx, expr: ExprId, id: LoopId, expected: &Value) -> Elab<TermId> {
    let _ = expected;
    let (term, _) = infer_loop(ctx, expr, id)?;
    Ok(term)
}

/// A `function` with a `decreases` clause (`lang.md` 2.8): the declared
/// function over an inner `Fix` that takes one more binder, the fuel.
pub fn function_with_decreases(
    ctx: &mut Ctx,
    expr: ExprId,
    id: FunctionId,
) -> Elab<(TermId, Value)> {
    let _ = id;
    Err(ElabError::not_built_yet(
        ctx.expr_loc(expr),
        "a `decreases` clause",
    ))
}

/// A call whose callee is the name of the enclosing `loop`, or the self name
/// of a function with `decreases`: the state positionally, and `decreases: p`
/// as the one argument by name it knows (`lang.md` 2.8).
pub fn call_of_self(
    ctx: &mut Ctx,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let _ = (callee, args, expected);
    Err(ElabError::not_built_yet(
        ctx.expr_loc(expr),
        "a call of a `loop`",
    ))
}
