//! Tuple types and tuple values.
//!
//! A tuple type is a telescope. A field that names an earlier one is not
//! read yet (LUS9001), so every field stands alone.
//!
//! A tuple value has no type of its own: its marks and its field types come
//! from the type its place asks for, so only `check` exists.

use lus_core::class::Class4;
use lus_core::ids::{Class, LevelId, TermId};
use lus_core::term::{Binder, SortClass, Term};
use lus_core::value::Value;
use lus_syntax::ast::{Arg, Binder as AstBinder, ExprId, Range};

use crate::call::{Binders, match_arguments};
use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::function::{elab_binder, mentions_an_earlier_field};
use crate::roles::{self, Callee, Entry};

/// `(fields)`: a telescope.
pub fn infer_tuple_type(
    ctx: &mut Ctx,
    expr: ExprId,
    binders: Range<AstBinder>,
) -> Elab<(TermId, Value)> {
    infer_tuple_type_of_class(ctx, expr, binders, None)
}

/// The same, with the class written in front of it: `0 (a: T, ...)` is
/// erased whatever its fields are (`lang.md` 2.13).
pub fn infer_tuple_type_of_class(
    ctx: &mut Ctx,
    expr: ExprId,
    binders: Range<AstBinder>,
    class: Option<Class>,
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
    let outer = ctx.locals_len();
    let level = ctx.fresh_level();
    // Everything inside a type is erased.
    let was = ctx.set_position(Position::Erased);
    let made = fields(ctx, &written, level);
    ctx.set_position(was);
    ctx.truncate_locals(outer);
    let (mut binders, entries) = made?;
    // A tuple type is a callee for a tuple value and a tuple pattern: its
    // class is the one written, or the largest of its fields (`lang.md` 2.3).
    let callee = match class {
        Some(written) => Callee::of_class(written.into()),
        None => Callee::of_class(
            entries
                .iter()
                .fold(Class4::Zero, |found, entry| found.join(entry.class)),
        ),
    };
    let found = roles::findable(ctx, &binders, &[]);
    roles::assign(ctx, callee, &mut binders, &entries, &found)?;

    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    // The self name is the source's way to reach a field and nothing of the
    // core reads it, so the tuple type does not keep it.
    let term = ctx.add(Term::TupleTy(telescope, class), origin);
    Ok((term, Value::Sort(level, SortClass::Any)))
}

/// The fields of a tuple type, left to right. Every field's level is at most
/// the level of the whole (`lang.md` 1.4).
fn fields(ctx: &mut Ctx, written: &[AstBinder], level: LevelId) -> Elab<(Vec<Binder>, Vec<Entry>)> {
    let mut binders: Vec<Binder> = Vec::with_capacity(written.len());
    let mut entries = Vec::with_capacity(written.len());
    for field in written {
        let made = elab_binder(ctx, field, Some(level))?;
        let mark = made.mark();
        // The field binds no name of the source, since no later field names
        // it. The name rides along for printing.
        ctx.push_bound(None, made.binder.name, made.value.clone(), Some(mark));
        binders.push(made.binder);
        entries.push(made.entry);
    }
    Ok((binders, entries))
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
