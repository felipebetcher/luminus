//! Tuple types and tuple values.
//!
//! A tuple type is a telescope. A field that names an earlier one is not
//! read yet (LUS9001), so every field stands alone.
//!
//! A tuple value has no type of its own: its marks and its field types come
//! from the type its place asks for, so only `check` exists.

use lus_core::ids::{LevelId, TermId};
use lus_core::term::{Binder, SortClass, Term, Written};
use lus_core::value::Value;
use lus_syntax::ast::{Arg, Binder as AstBinder, ExprId, Range};

use crate::call::{Binders, match_arguments};
use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::function::{Mentions, binder_prefix, implicit_binders, mentions_an_earlier_field};

/// `(fields)`: a telescope.
pub fn infer_tuple_type(
    ctx: &mut Ctx,
    expr: ExprId,
    binders: Range<AstBinder>,
) -> Elab<(TermId, Value)> {
    let origin = ctx.origin_of_expr(expr);
    let written = ctx.binders(binders);
    if let Some(ast) = ctx.ast()
        && let Some(field) = mentions_an_earlier_field(ast, &written)
    {
        let loc = ctx.expr_loc(field);
        return Err(ElabError::not_implemented(
            loc,
            "a field of a tuple type that names an earlier field",
            "E1b",
        ));
    }
    // No field names another, so none is implicit.
    let flags = match ctx.ast() {
        Some(ast) => implicit_binders(ast, &written, None, Mentions::SelfName(None)),
        None => vec![false; written.len()],
    };

    let outer = ctx.locals_len();
    let level = ctx.fresh_level();
    // Everything inside a type is erased.
    let was = ctx.set_position(Position::Erased);
    let made = fields(ctx, &written, &flags, level);
    ctx.set_position(was);
    ctx.truncate_locals(outer);
    let binders = made?;

    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    // The self name is the source's way to reach a field and nothing of the
    // core reads it, so the tuple type does not keep it.
    let term = ctx.add(Term::TupleTy(telescope, None), origin);
    Ok((term, Value::Sort(level, SortClass::Any)))
}

/// The fields of a tuple type, left to right. Every field's level is at most
/// the level of the whole (`lang.md` 1.4).
fn fields(
    ctx: &mut Ctx,
    written: &[AstBinder],
    flags: &[bool],
    level: LevelId,
) -> Elab<Vec<Binder>> {
    let mut binders: Vec<Binder> = Vec::with_capacity(written.len());
    for (at, field) in written.iter().enumerate() {
        let here = ctx.origin_of_expr(field.ty);
        let (mark, written_ty) = binder_prefix(ctx, field)?;
        let of_field = ctx.fresh_level();
        let ty = check(ctx, written_ty, &Value::Sort(of_field, SortClass::Any))?;
        ctx.level_le(of_field, level, here)?;
        let value = ctx.eval(ty)?;
        let name = ctx.name(field.name.sym);
        // The field binds no name of the source, since no later field names
        // it. The name rides along for printing.
        ctx.push_bound(None, name, value, Some(mark));
        binders.push(Binder::new(
            name,
            ty,
            Written::from_mark(mark),
            flags.get(at).copied().unwrap_or(false),
        ));
    }
    Ok(binders)
}

/// `(a, b)` against a tuple type: the fields are matched to the telescope as
/// the arguments of a call are.
pub fn check_tuple(
    ctx: &mut Ctx,
    expr: ExprId,
    elems: Range<Arg>,
    expected: &Value,
) -> Elab<TermId> {
    let origin = ctx.origin_of_expr(expr);
    let Value::TupleTy(closure, _) = ctx.force(expected)? else {
        // A tuple takes its marks and its field types from the type its place
        // asks for, so anything else leaves it without one (`lang.md` 2.13).
        let loc = ctx.expr_loc(expr);
        return Err(ctx.takes_its_type(
            loc,
            "a tuple takes its type from where it is used",
            "a tuple",
            expected,
        ));
    };
    let written = ctx.args(elems);
    let binders = Binders::of(&closure);
    let matched = match_arguments(ctx, &binders, &written, origin, "this tuple", None)?;
    // Every core term has a type that can be read off it, so the tuple keeps
    // the type it was checked against, as it was written.
    let ty = ctx.quote(expected)?;
    let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
    Ok(ctx.add(Term::Tuple(ty, range), origin))
}
