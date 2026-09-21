//! Lambdas (m2.md B7). This is the stub of M2.9: the entry point has its
//! final signature and reports LUS9001.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{ExprId, FieldPat, Range};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// `function (params) { body }` against a function type: the parameters are
/// matched to the binders as the arguments of a call are.
pub fn check_lambda(
    ctx: &mut Ctx,
    expr: ExprId,
    params: Range<FieldPat>,
    body: ExprId,
    expected: &Value,
) -> Elab<TermId> {
    let _ = (params, body, expected);
    Err(ElabError::not_built_yet(ctx.expr_loc(expr), "a lambda"))
}
