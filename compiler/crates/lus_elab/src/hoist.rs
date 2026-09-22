//! Hoist points (m2c.md C3). M2.12 builds them.
//!
//! An operator is a call that leaves an equation behind, so it cannot stand
//! inside an expression: `lang.md` 2.12 says it is bound in front of the
//! statement it is written in. A hoist point is a place where such a binding
//! can go: a statement of a block, the body of a `match` branch, and a branch
//! after `else`.
//!
//! [`point`] wraps the elaboration of one of those. M2.11 runs the body and
//! does nothing else, so no term moves.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::ExprId;

use crate::ctx::Ctx;
use crate::error::Elab;

/// Elaborates a hoist point: every operator under `roots` is bound in front of
/// what `body` makes, and the term is the bindings around it.
///
/// `roots` are the expressions the point is made of, which is one for a
/// statement and the whole rest of a block for the statements after it.
/// `expected` is the type the point is checked against, when the place has
/// one, because a binding in front of it does not change that type.
pub fn point(
    ctx: &mut Ctx,
    roots: &[ExprId],
    expected: Option<&Value>,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let _ = (roots, expected);
    body(ctx)
}
