//! `match` (m2.md B11). This is the stub of M2.8: every entry point has its
//! final signature and reports LUS9001.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{ExprId, MatchId};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// `match e { branches }` against the type its place asks for, which is the
/// motive when the source wrote none.
pub fn check_match(ctx: &mut Ctx, expr: ExprId, id: MatchId, expected: &Value) -> Elab<TermId> {
    let _ = (id, expected);
    Err(ElabError::not_built_yet(ctx.expr_loc(expr), "a `match`"))
}

/// `match e { branches }` with no type to go by: the motive is `as x return T`
/// when the source wrote one, and a fresh unknown otherwise.
pub fn infer_match(ctx: &mut Ctx, expr: ExprId, id: MatchId) -> Elab<(TermId, Value)> {
    let _ = id;
    Err(ElabError::not_built_yet(ctx.expr_loc(expr), "a `match`"))
}
