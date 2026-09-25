//! Tuple types and tuple values.
//!
//! A tuple type is a telescope. A later field mentions an earlier one by its
//! bare name, as a parameter mentions an earlier parameter, and the core holds
//! that mention as a variable of the telescope (`lang.md` 2.13).
//!
//! A tuple value has no type of its own: its marks and its field types come
//! from the type its place asks for, so only `check` exists.

use lus_core::class::Class4;
use lus_core::ids::{Class, LevelId, Name, TermId};
use lus_core::term::{Binder, SortClass, Term};
use lus_core::value::{Closure, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Arg, Binder as AstBinder, ExprId, Range};

use crate::call::{Binders, match_arguments};
use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::check_against;
use crate::function::elab_binder;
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
        // A later field names this one bare, and a field hides an outer name
        // of the same text from here to the end of the tuple (`lang.md` 2.13).
        ctx.push_bound(
            Some(field.name.sym),
            made.binder.name,
            made.value.clone(),
            Some(mark),
        );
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
    let written = runtime_fields_in_place(ctx, &closure, written);
    let binders = Binders::of(&closure);
    let matched = match_arguments(ctx, &binders, &written, origin, "this tuple", None)?;
    // Every core term has a type that can be read off it, so the tuple keeps
    // the type it was checked against, as it was written.
    let ty = ctx.quote(expected)?;
    let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
    Ok(ctx.add(Term::Tuple(ty, range), origin))
}

/// The entries of a tuple value with each runtime field written `name = e`
/// taken as the entry at its place. A tuple value writes its runtime fields
/// in the order of the declaration, by name, and may write one entry alone,
/// `(got = e)`, when the fields it leaves out are found (`lang.md` 2.13).
/// An entry that names a runtime field out of that order keeps its name, and
/// the matching of the entries says what is wrong with it.
fn runtime_fields_in_place(ctx: &mut Ctx, closure: &Closure, written: Vec<Arg>) -> Vec<Arg> {
    let names: Vec<Option<Name>> = written
        .iter()
        .map(|arg| arg.name.map(|name| ctx.name(name.sym)))
        .collect();
    let Some(binders) = ctx.cx().store().telescope(closure.telescope) else {
        return written;
    };
    let mut runtime = binders.iter().filter(|binder| !binder.implicit);
    written
        .into_iter()
        .zip(names)
        .map(|(arg, named)| {
            let Some(named) = named else {
                runtime.next();
                return arg;
            };
            let is_runtime = binders
                .iter()
                .any(|binder| binder.name == named && !binder.implicit);
            if !is_runtime {
                return arg;
            }
            match runtime.next() {
                Some(next) if next.name == named => Arg {
                    name: None,
                    value: arg.value,
                },
                _ => arg,
            }
        })
        .collect()
}

/// `(name: T, ...)` against the type its place asks for. A list of binders is
/// a tuple type whatever the place wants, so where a value is asked for it is
/// LUS2023: the fields of a tuple value are written `name = value`
/// (`lang.md` 2.13).
pub fn check_tuple_type(
    ctx: &mut Ctx,
    expr: ExprId,
    binders: Range<AstBinder>,
    expected: &Value,
) -> Elab<TermId> {
    if !matches!(ctx.force(expected)?, Value::Sort(..) | Value::Flex(..)) {
        let loc = ctx.expr_loc(expr);
        let why = "a tuple value writes a runtime field as `name = value`";
        return Err(ElabError::of(
            Diagnostic::new(codes::TUPLE_TYPE_WHERE_A_VALUE_IS_EXPECTED, loc, why)
                .with_data("reason", Data::str(why)),
        ));
    }
    let (term, found) = infer_tuple_type(ctx, expr, binders)?;
    let origin = ctx.origin_of_expr(expr);
    check_against(ctx, term, &found, expected, origin)
}
