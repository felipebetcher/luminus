//! The casts and the congs the checker writes where it stands, with their
//! families closed over what they would capture (`lang.md` 2.5 and 3.4).
//! The closing itself is `lus_decide::closed`; this gives it the scope of
//! the locals in scope.

use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::level::LevelGraph;
use lus_decide::closed::{self, Scope};

use crate::ctx::Ctx;
use crate::error::Elab;

/// The scope of the locals where the checker stands.
pub fn scope_here<'r>(ctx: &mut Ctx<'_, 'r>) -> Scope<'r> {
    Scope {
        depth: ctx.depth(),
        types: std::rc::Rc::from(ctx.types_in_scope().as_slice()),
        values: *ctx.env(),
        names: ctx.names(),
        locals: ctx.scope_locals(),
        held: ctx.made_name("held"),
        blank: ctx.no_name(),
        rule: closed::KeptRule::default(),
    }
}

/// `cast(T, from, to, family, value, equal)` of the prelude, as `cast_with`
/// over the family closed where it names a value the rule keeps out.
pub fn cast_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cast: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> Elab<'r, TermId> {
    let scope = scope_here(ctx);
    let (cx, levels) = ctx.core_mut();
    Ok(closed::cast(cx, levels, &scope, cast, args, origin)?)
}

/// `congruence(A, B, f, a, b, equal)` of the prelude, as `congruence_with` over the
/// function closed where it names a value the rule keeps out.
pub fn cong_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cong: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> Elab<'r, TermId> {
    let scope = scope_here(ctx);
    let (cx, levels) = ctx.core_mut();
    Ok(closed::cong(cx, levels, &scope, cong, args, origin)?)
}

/// `ap(family, left, right, equal)` of `lang.md` 1.5, at the type `ty` of its
/// sides, closed over the pair of what the family names that the rule keeps
/// out.
pub fn ap_call<'r>(ctx: &mut Ctx<'_, 'r>, args: [TermId; 5], origin: Origin) -> Elab<'r, TermId> {
    let scope = scope_here(ctx);
    let (cx, levels) = ctx.core_mut();
    Ok(closed::ap(cx, levels, &scope, args, origin)?)
}

/// What closes the family of an `ap` that the table of `Equal` writes where
/// the checker stands, as `congruence` and `cast` are closed (`lang.md` 2.5).
pub struct Closer<'a, 'r> {
    /// The levels the closing reads.
    pub levels: &'a mut LevelGraph,
    /// The scope of the locals where the checker stands.
    pub scope: Scope<'r>,
}

impl<'r> lus_core::equality::FamilyCloser<'r> for Closer<'_, 'r> {
    fn close(
        &mut self,
        cx: &mut lus_core::eval::Cx<'r>,
        family: TermId,
        index: TermId,
    ) -> Result<Option<lus_core::equality::ClosedFamily>, lus_core::error::CoreError> {
        closed::close_family(
            cx,
            self.levels,
            &self.scope,
            (family, index),
            Origin::CHECKER,
        )
    }
}
