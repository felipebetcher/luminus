//! Tuple types and tuple values (m2.md B9). This is the stub of M2.9: every
//! entry point has its final signature and reports LUS9001.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{Arg, ExprId, Range, TupleTypeId};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// `tuple self (fields)`: a telescope, with the self name in scope while the
/// fields are elaborated.
pub fn infer_tuple_type(ctx: &mut Ctx, expr: ExprId, id: TupleTypeId) -> Elab<(TermId, Value)> {
    let _ = id;
    Err(ElabError::not_built_yet(ctx.expr_loc(expr), "a tuple type"))
}

/// `(a, b)` against a tuple type: the fields are matched to the telescope as
/// the arguments of a call are.
pub fn check_tuple(
    ctx: &mut Ctx,
    expr: ExprId,
    elems: Range<Arg>,
    expected: &Value,
) -> Elab<TermId> {
    let _ = (elems, expected);
    Err(ElabError::not_built_yet(ctx.expr_loc(expr), "a tuple"))
}
