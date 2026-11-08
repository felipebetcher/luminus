//! A call of a function the checker runs (`lang.md` 2.15): a function whose
//! result is `constant U`. The call writes no `constant` and is computed as one
//! is: its term is run once the holes of the definition are decided, and
//! what stands for it is its value form.

use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::ExprId;
use lus_term::ids::TermId;

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// True when a call of a function the checker runs is computed where it
/// stands. Under a `constant`, and in the body of a function the checker runs,
/// it is part of what is run already, and nothing is materialized there.
pub fn stands_alone<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    ctx.inside_const() == 0 && !ctx.checker_body()
}

/// The call `expr`, which `make` elaborates, as the constant it stands for.
/// `name` is the callee as it is written.
pub fn stand<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    name: &str,
    make: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, (TermId, Value<'r>)>,
) -> Elab<'r, (TermId, Value<'r>)> {
    // The call stands on a path the checker decides: the body of a loop
    // that runs is none (`lang.md` 2.15).
    if crate::block::innermost_loop(ctx).is_some() {
        let loc = ctx.expr_loc(expr);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::CONSTANT_WRITTEN_ON_A_RUNTIME_PATH,
                loc,
                format!(
                    "`{name}` runs in the checker, and this call stands in the body of a loop that runs: call it before the loop"
                ),
            )
            .with_data("name", Data::str(name)),
        ));
    }
    // Nor is a branch of a `match` on a value of the program.
    if ctx.branches_on_input() > 0 {
        let loc = ctx.expr_loc(expr);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::CONSTANT_WRITTEN_ON_A_RUNTIME_PATH,
                loc,
                format!(
                    "`{name}` runs in the checker, and this call stands in a branch of a `match` on a value of the program: call it before the `match`"
                ),
            )
            .with_data("name", Data::str(name)),
        ));
    }
    // Every argument is closed and computed with the call, so a `constant`
    // inside adds nothing, as inside a `constant`.
    let was = ctx.set_inside_const(ctx.inside_const().saturating_add(1));
    let made = make(ctx);
    ctx.set_inside_const(was);
    let (term, ty) = made?;
    let origin = ctx.origin_of_expr(expr);
    let (node, value) = ctx.fresh_term_meta(&ty, origin)?;
    let loc = ctx.expr_loc(expr);
    ctx.note_const(crate::ctx::ConstSite {
        scope: ctx.scope(),
        loc,
        inner: origin,
        term,
        stands_for: value,
        node,
        ty,
        kind: crate::ctx::ConstKind::Call,
    });
    Ok((node, ty))
}

/// LUS2033: a binder in the program of a function the checker runs that is
/// not written `constant`.
pub fn runtime_binder<'r>(
    ctx: &Ctx<'_, 'r>,
    function: &str,
    binder: &str,
    ty: ExprId,
) -> ElabError<'r> {
    let loc = ctx.expr_loc(ty);
    let written = crate::constant::source_text(ctx, loc);
    ElabError::of(
        Diagnostic::new(
            codes::CHECKER_FUNCTION_WITH_A_RUNTIME_BINDER,
            loc,
            format!("`{function}` runs in the checker: write `{binder}: constant {written}`"),
        )
        .with_data("function", Data::str(function))
        .with_data("binder", Data::str(binder)),
    )
}
