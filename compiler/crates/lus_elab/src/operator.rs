//! Operators and string literals (m2c.md C2 and C3). M2.12 builds them.
//!
//! M2.11 only moves the refusals out of `expr.rs`, so that the package that
//! builds these edits this file and no other. Both entry points give the same
//! LUS9001 they gave before.
//!
//! Each one takes the expected type when the place has one, because `check`
//! and `infer` both call it: an operator against `u64` and one whose type
//! nothing says are the same node, and a string literal has a type of its own.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::ExprId;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// `a + b` and the other four operators of `lang.md` 2.12. Its value is the
/// local that `hoist::point` bound in front of the statement.
pub fn binary(ctx: &mut Ctx, expr: ExprId, expected: Option<&Value>) -> Elab<(TermId, Value)> {
    let _ = expected;
    Err(ElabError::not_built_yet(ctx.expr_loc(expr), "an operator"))
}

/// A string literal, whose type is the `Str` of the module `effects`
/// (m2c.md C2).
pub fn string(ctx: &mut Ctx, expr: ExprId, expected: Option<&Value>) -> Elab<(TermId, Value)> {
    let _ = expected;
    Err(ElabError::not_built_yet(
        ctx.expr_loc(expr),
        "a string literal",
    ))
}
