//! Local functions (m2.md B4). This is the stub of M2.9: the entry point has
//! its final signature and reports LUS9001.
//!
//! A `function` with a body and a self name that is not the top-level
//! definition being elaborated is a `Fix`; `function.rs` settles which it is
//! and calls this.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{ExprId, FunctionId};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// `function f(binders) -> T { body }` inside a definition: a `Fix` that may
/// call itself.
pub fn infer_fix(ctx: &mut Ctx, expr: ExprId, id: FunctionId) -> Elab<(TermId, Value)> {
    let _ = id;
    Err(ElabError::not_built_yet(
        ctx.expr_loc(expr),
        "a local function",
    ))
}
