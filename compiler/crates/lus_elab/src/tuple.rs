//! Tuple types and tuple values.
//!
//! A tuple type is a telescope. Its self name is the only way a field reaches
//! another field (`lang.md` 2.13), so while the fields are elaborated it is a
//! `LocalKind::TupleSelf` local that carries the level of each field declared
//! so far; `path.rs` turns `out.got` into the variable of that field, and a
//! bare `out` is LUS2011 in `expr.rs`.
//!
//! A tuple value has no type of its own: its marks and its field types come
//! from the type its place asks for, so only `check` exists.

use lus_core::error::CoreError;
use lus_core::ids::{LevelId, Lvl, Name, Origin, TermId};
use lus_core::term::{Binder, SortClass, Term, Written};
use lus_core::value::{Env, Value};
use lus_syntax::ast::{Arg, Binder as AstBinder, ExprId, Range, TupleTypeId};
use lus_syntax::intern::Symbol;

use crate::call::{Binders, match_arguments};
use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::function::{Mentions, implicit_binders, mark_of};

/// The self name of a tuple type while its fields are elaborated.
struct TupleSelf {
    /// The name as the source wrote it.
    sym: Symbol,
    /// The name, for printing.
    name: Name,
}

/// `tuple self (fields)`: a telescope, with the self name in scope while the
/// fields are elaborated.
pub fn infer_tuple_type(ctx: &mut Ctx, expr: ExprId, id: TupleTypeId) -> Elab<(TermId, Value)> {
    let Some(data) = ctx.ast().and_then(|ast| ast.tuple_type(id)).copied() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let written = ctx.binders(data.binders);
    // A tuple type has no result, so only the type of a later field can make a
    // field implicit, and it names it through the self name.
    let flags = match ctx.ast() {
        Some(ast) => implicit_binders(
            ast,
            &written,
            None,
            Mentions::SelfName(data.self_name.map(|it| it.sym)),
        ),
        None => vec![false; written.len()],
    };
    let it = data.self_name.map(|written| TupleSelf {
        sym: written.sym,
        name: ctx.name(written.sym),
    });

    let outer = ctx.locals_len();
    let outside = ctx.env().clone();
    let level = ctx.fresh_level();
    // Everything inside a type is erased.
    let was = ctx.set_position(Position::Erased);
    let made = fields(ctx, &written, &flags, it.as_ref(), level, &outside, origin);
    ctx.set_position(was);
    ctx.truncate_locals(outer);
    let binders = made?;

    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    // The self name is the source's way to reach a field and nothing of the
    // core reads it, so the tuple type does not keep it.
    let term = ctx.add(Term::TupleTy(telescope, None), origin);
    Ok((term, Value::Sort(level, SortClass::Any)))
}

/// The fields of a tuple type, left to right. Each one is elaborated with the
/// self name in scope over the fields before it, which is what makes
/// `self.field` reach only earlier fields (`lang.md` 2.13). Every field's
/// level is at most the level of the whole (`lang.md` 1.4).
fn fields(
    ctx: &mut Ctx,
    written: &[AstBinder],
    flags: &[bool],
    it: Option<&TupleSelf>,
    level: LevelId,
    outside: &Env,
    origin: Origin,
) -> Elab<Vec<Binder>> {
    let mut binders: Vec<Binder> = Vec::with_capacity(written.len());
    let mut levels: Vec<Lvl> = Vec::with_capacity(written.len());
    for (at, field) in written.iter().enumerate() {
        let here = ctx.origin_of_expr(field.ty);
        let before_self = ctx.locals_len();
        if let Some(it) = it {
            // The self name stands for a value of the tuple type as far as it
            // is written. Nothing reads that type today; it is what an error
            // about the self name would show.
            let ty = so_far(ctx, &binders, outside, origin)?;
            ctx.push_tuple_self(Some(it.sym), it.name, levels.clone(), ty);
        }
        let of_field = ctx.fresh_level();
        let ty = check(ctx, field.ty, &Value::Sort(of_field, SortClass::Any));
        // The self name goes out of scope before the field it describes is
        // bound, so no field of the tuple ever hides it.
        ctx.truncate_locals(before_self);
        let ty = ty?;
        ctx.level_le(of_field, level, here)?;
        let value = ctx.eval(ty)?;
        let mark = mark_of(field.mark);
        let name = ctx.name(field.name.sym);
        // The field binds no name of the source: a field is reached only
        // through the self name (`lang.md` 2.13), and `path.rs` finds it by
        // the level the self name carries. The name rides along for printing.
        levels.push(ctx.push_bound(None, name, value, Some(mark)));
        binders.push(Binder::new(
            name,
            ty,
            Written::from_mark(mark),
            flags.get(at).copied().unwrap_or(false),
        ));
    }
    Ok(binders)
}

/// The tuple type of the fields declared so far, read outside them: what the
/// self name stands for while a later field is elaborated.
fn so_far(ctx: &mut Ctx, binders: &[Binder], outside: &Env, origin: Origin) -> Elab<Value> {
    let telescope = ctx.cx_mut().store_mut().add_telescope(binders);
    let term = ctx.add(Term::TupleTy(telescope, None), origin);
    ctx.eval_in(outside, term)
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
