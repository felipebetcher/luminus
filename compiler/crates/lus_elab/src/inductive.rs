//! `type` definitions and constructors (m2.md B10). This is the stub of
//! M2.7: every entry point has its final signature and reports LUS9001.

use lus_core::ids::{CtorId, TermId};
use lus_core::value::Value;
use lus_syntax::ast::{Arg, ExprId, Range, TypeDefId};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// `type Self(params) { ctors }`: the type former, its constructors, and the
/// `Lam` over the parameters that the expression stands for.
pub fn infer_type_def(ctx: &mut Ctx, expr: ExprId, id: TypeDefId) -> Elab<(TermId, Value)> {
    let _ = id;
    Err(ElabError::not_built_yet(
        ctx.expr_loc(expr),
        "a `type` definition",
    ))
}

/// A constructor in an expression, `c` or `c(args)`, whose parameters come
/// from the expected type (m2.md B10).
pub fn check_constructor(
    ctx: &mut Ctx,
    expr: ExprId,
    ctor: CtorId,
    args: Range<Arg>,
    expected: &Value,
) -> Elab<TermId> {
    let _ = (ctor, args, expected);
    Err(ElabError::not_built_yet(
        ctx.expr_loc(expr),
        "a constructor",
    ))
}
