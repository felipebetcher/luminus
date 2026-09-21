//! Field paths (m2.md B9). This is the stub of M2.9: the entry point has its
//! final signature and reports LUS9001.
//!
//! A path whose base is a module is a name and no field, and `expr.rs`
//! settles that before this is called.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{ExprId, Ident};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// `base.field`, where `base` is a value: the field of a tuple, or of a type
/// with one constructor.
pub fn infer_path(
    ctx: &mut Ctx,
    expr: ExprId,
    base: ExprId,
    field: Ident,
) -> Elab<(TermId, Value)> {
    let _ = (base, field);
    Err(ElabError::not_built_yet(ctx.expr_loc(expr), "a field path"))
}
