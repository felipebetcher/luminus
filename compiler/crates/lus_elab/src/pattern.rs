//! The pattern binding (m2.md B11 and B8), which a binding in a block, a
//! lambda parameter and a nested field of a branch all open a body with.
//!
//! A binding is sugar for a `match` (`lang.md` 2.7), so this is the walk of
//! `matching.rs` with one branch whose body is the rest of the block, and the
//! `else` branches after it. With no `else` exactly one constructor may fit,
//! which needs no rule of its own: the others fit, have no branch, and
//! LUS2014 names them.

use lus_core::error::CoreError;
use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{Branch, Pat, PatId, Range};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::matching::{self, Case, Subject};
use crate::opened;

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
    // A path rebinds a field of a local instead of binding a name, which is
    // M2.14 (m2c.md C5). The stub never answers, so the error is all there is.
    if let Pat::Path { .. } = ctx.pat(pat) {
        opened::bind_path(ctx, pat, Some(ty))?;
        return Err(ElabError::Core(CoreError::BadId));
    }
    let origin = ctx.origin_of_pat(pat);
    // The one branch has no expression: its body is the rest of the block,
    // which the caller runs.
    let mut cases = vec![Case { pat, body: None }];
    if let Some(branches) = else_branches {
        cases.extend(matching::cases_of(ctx, branches));
    }
    let subject = Subject {
        term: scrutinee,
        ty: ty.clone(),
        origin,
    };
    let (term, _) = matching::run(
        ctx,
        subject,
        &cases,
        origin,
        Some(expected),
        None,
        &mut Some(body),
    )?;
    Ok(term)
}
