//! The proof a `match` on a quotient holds (`lang.md` 2.6): that its one
//! branch gives one value for two related values. Where the type of the
//! `match` is a claim it owes nothing. Otherwise a local in scope whose type
//! is what it owes proves it, and else the checker asks it as a hole, decided
//! as any hole is (section 3).

use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use lus_core::error::CoreError;
use lus_core::ids::{Ix, Origin, TermId, TypeConId};
use lus_core::quotient::{Obligation, is_quotient, obligation};
use lus_core::term::{BranchData, Term};
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// The proof a `match` on `type_con` at `params` holds, with `motive` its
/// type under the scrutinee, or `None` where it holds none: a `match` on
/// no quotient, or one whose type is a claim.
///
/// # Cost
///
/// Where the `match` is on a quotient: [`obligation`], one comparison with
/// the type of each local in scope until one fits, and else one hole.
///
/// # Called by
///
/// `crate::matching::inductive`.
pub(crate) fn respects<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (type_con, params): (TypeConId, &[Value<'r>]),
    motive: TermId,
    (branches, default): (&[BranchData], Option<TermId>),
    at: Origin,
) -> Elab<'r, Option<TermId>> {
    if !is_quotient(ctx.cx().signature(), type_con) {
        return Ok(None);
    }
    let ([branch], None, [carrier, related, objective]) = (branches, default, params) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let hypotheses = ctx.cx().store().telescope_len(branch.hypotheses);
    let depth = ctx.depth();
    let env = *ctx.env();
    let names = [
        ctx.made_name("a"),
        ctx.made_name("b"),
        ctx.made_name("related"),
    ];
    let owed = obligation(
        ctx.cx_mut(),
        depth,
        &env,
        (carrier, related, objective),
        (motive, branch.body, hypotheses),
        names,
    )?;
    let goal = match owed {
        Obligation::None => return Ok(None),
        Obligation::Depends => return Err(depends(ctx, at)),
        Obligation::Owes(goal) => goal,
    };
    // A local whose type is what the `match` owes proves it: a lemma the
    // program bound for it, as `respects = total_ignores_order;`.
    for place in (0..ctx.locals_len()).rev() {
        let Some(local) = ctx.local(place) else {
            continue;
        };
        let (level, ty) = (local.level, local.ty);
        let conv = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        // Two mentions at two instances are one where their levels are, and
        // those equalities join the graph of the program (`lang.md` 1.4).
        let (cx, levels) = ctx.core_mut();
        let fits = convert_at(
            cx,
            levels,
            conv,
            &ty,
            &goal,
            &mut NoSolving,
            0,
        );
        if fits.is_ok_and(|answer| answer.is_equal()) {
            let ix = Ix(depth.0.saturating_sub(level.0).saturating_sub(1));
            return Ok(Some(ctx.add(Term::Var(ix), at)));
        }
    }
    let (term, _) = ctx.hole_asked_by(&goal, at, None)?;
    Ok(Some(term))
}

/// LUS2050: a `match` on a quotient whose type depends on the class it
/// reads.
fn depends<'r>(ctx: &Ctx<'_, 'r>, at: Origin) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::QUOTIENT_TYPE_DEPENDS_ON_ITS_CLASS,
            ctx.loc(at),
            "the type of a `match` on a quotient depends on the class it reads: \
             two related values would give values of two types"
                .to_string(),
        )
        .with_data("rule", Data::str("lang.md 2.6".to_string())),
    )
}
