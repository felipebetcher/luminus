//! The pattern binding (m2.md B11), which a binding in a block, a lambda
//! parameter and a branch field all open a body with. This is the stub of
//! M2.8: the entry point has its final signature and reports LUS9001.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{Branch, PatId, Range};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// Takes `scrutinee`, whose type is `ty`, apart with `pat`, and runs `body`
/// with the variables of the pattern in scope. `else_branches` are the ones
/// that leave early, when the source wrote an `else`.
pub fn bind_pattern(
    ctx: &mut Ctx,
    scrutinee: TermId,
    ty: &Value,
    pat: PatId,
    else_branches: Option<Range<Branch>>,
    expected: &Value,
    body: &mut dyn FnMut(&mut Ctx) -> Elab<TermId>,
) -> Elab<TermId> {
    let _ = (scrutinee, ty, else_branches, expected, body);
    let origin = ctx.origin_of_pat(pat);
    let loc = ctx.loc(origin);
    Err(ElabError::not_built_yet(
        loc,
        "a binding that takes a value apart",
    ))
}
