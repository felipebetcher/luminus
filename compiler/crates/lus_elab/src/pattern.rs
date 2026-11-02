//! The pattern binding, which a binding in a block, a lambda parameter and a
//! nested field of a branch all open a body with.
//!
//! A binding is sugar for a `match` (`lang.md` 2.7), so this is the walk of
//! `matching.rs` with one branch whose body is the rest of the block, and the
//! `else` branches after it. A pattern that is a path takes the whole value,
//! as a variable does, and rebinds a field with it (`lang.md` 2.10). With no
//! `else` exactly one constructor may fit, which needs no rule of its own: the
//! others fit, have no branch, and LUS2014 names them.

use lus_core::ids::TermId;
use lus_core::value::Value;
use lus_syntax::ast::{Branch, PatId, Range};

use crate::ctx::Ctx;
use crate::error::Elab;
use crate::matching::{self, Case, Subject};

/// Takes `scrutinee`, whose type is `ty`, apart with `pat`, and runs `body`
/// with the variables of the pattern in scope. `else_branches` are the ones
/// that leave early, when the source wrote an `else`.
pub fn bind_pattern<'r>(
    ctx: &mut Ctx<'_, 'r>,
    scrutinee: TermId,
    ty: &Value<'r>,
    pat: PatId,
    else_branches: Option<Range<Branch>>,
    expected: &Value<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    bind(
        ctx,
        scrutinee,
        ty,
        pat,
        else_branches,
        expected,
        false,
        body,
    )
}

/// The same for the pattern written on a field of an outer pattern, which
/// takes that field apart. A catch-all there is never LUS2026: a `_` on a
/// field keeps what `.C` would refine (`lang.md` 2.6).
pub(crate) fn bind_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    scrutinee: TermId,
    ty: &Value<'r>,
    pat: PatId,
    expected: &Value<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    bind(ctx, scrutinee, ty, pat, None, expected, true, body)
}

/// The one walk behind both.
#[allow(clippy::too_many_arguments)]
fn bind<'r>(
    ctx: &mut Ctx<'_, 'r>,
    scrutinee: TermId,
    ty: &Value<'r>,
    pat: PatId,
    else_branches: Option<Range<Branch>>,
    expected: &Value<'r>,
    from_field: bool,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_pat(pat);
    // The one branch has no expression: its body is the rest of the block,
    // which the caller runs.
    let mut cases = vec![Case { pat, body: None }];
    if let Some(branches) = else_branches {
        cases.extend(matching::cases_of(ctx, branches));
    }
    let subject = Subject {
        term: scrutinee,
        ty: *ty,
        origin,
        from_field,
        place: None,
    };
    let (term, _) = matching::run(
        ctx,
        subject,
        &cases,
        origin,
        Some(expected),
        &mut Some(body),
    )?;
    Ok(term)
}
