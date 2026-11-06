//! The two ways an expression is elaborated: `check` against a
//! type that the place asks for, and `infer`, which works the type out.
//!
//! A form with no `check` rule of its own is inferred and its type is made
//! equal to the expected one, and a failure there is LUS2001.

use lus_core::error::CoreError;
use lus_core::ids::Origin;
use lus_core::ids::TermId;
use lus_core::ids::{Class, GlobalId};
use lus_core::library::Known;
use lus_core::nat::BigUint;
use lus_core::term::{PiClass, SortClass, Term};
use lus_core::value::{Env, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Expr, ExprId, Ident, Mark as AstMark};

use crate::block;
use crate::call;
use crate::content::Coercion;
use crate::ctx::{ClassCheck, Ctx, DeferredCast, Position};
use crate::equal_types::{self, Cast};
use crate::error::{CastFailure, Elab, ElabError};
use crate::function::{self, SelfAs};
use crate::inductive;
use crate::lambda;
use crate::loops;
use crate::matching;
use crate::memory::Length;
use crate::names::{self, Resolved, constructor_of};
use crate::opened;
use crate::operator;
use crate::path;
use crate::tuple;
use crate::unify::Mismatch;

/// Elaborates an expression against the type its place asks for.
///
/// A type checked against a sort with a class is noted, to be checked by
/// class once the holes of the definition are decided (`lang.md` 1.3): a
/// type of class `linear` is no member of `ghost Type`, wherever it stands.
///
/// # Cost
///
/// Elaborates the expression once, each sub-expression through [`check`] or
/// [`infer`] in turn: there is no memo, so what is elaborated again is
/// elaborated at full cost. Before the form, it asks whether the expression is
/// an exit leaf or a bound part. When the expected type is a sort with a class
/// it copies the types and the names of every local in scope into the class
/// check it notes: linear in the scope, at every such check. A constructor or a
/// call against an array whose cells are a content takes a [`Ctx::checkpoint`]
/// (a copy of the context that also drops the caches of the core) and a
/// [`Ctx::rewind`] on a mismatch of a call. A block, a `match` and a `loop` run
/// inside [`crate::block::nested`].
///
/// # Called by
///
/// `crate::block::in_front`, `crate::block::tail_value`,
/// `crate::block::binding`, `crate::call::argument`,
/// `crate::lambda::take_apart`.
pub fn check<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, expected: &Value<'r>) -> Elab<'r, TermId> {
    if let Some(term) = crate::loops::exit_leaf(ctx, expr, expected)? {
        return Ok(term);
    }
    if let Some((term, found)) = crate::block::bound_part_use(ctx, expr)? {
        let origin = ctx.origin_of_expr(expr);
        crate::tokens::used(ctx, term, ctx.expr_loc(expr));
        return check_against(ctx, term, &found, expected, origin);
    }
    ctx.note_expected(expr, expected);
    let term = check_form(ctx, expr, expected)?;
    if let Value::Sort(_, sort) = ctx.force(expected)?
        && sort != SortClass::Any
    {
        let loc = ctx.expr_loc(expr);
        let types = ctx
            .locals()
            .iter()
            .filter(|local| local.kind.binds())
            .map(|local| local.ty)
            .collect();
        let names = ctx.names().to_vec();
        ctx.note_class_check(ClassCheck {
            loc,
            arg: term,
            sort,
            types,
            names,
            marked: None,
        });
    }
    Ok(term)
}

/// [`check`] by the form of the expression.
fn check_form<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, expected: &Value<'r>) -> Elab<'r, TermId> {
    // A path to a cell in memory is a read of it (`lang.md` 2.10).
    if matches!(
        ctx.expr(expr),
        Expr::Path { .. } | Expr::Deref(_) | Expr::Index { .. }
    ) && let Some((term, found)) = memory_path(ctx, expr)?
    {
        let origin = ctx.origin_of_expr(expr);
        return check_against(ctx, term, &found, expected, origin);
    }
    // Where a `Part` is expected, `1` and `m/n` are its literals
    // (`lang.md` 2.11).
    if let Some(term) = crate::memory::part_literal(ctx, expr, expected)? {
        return Ok(term);
    }
    // A name written unapplied where a function is expected is the lambda
    // that calls it, its other binders found as a call finds them
    // (`lang.md` 2.12): `Sorted(Less, items)`.
    if matches!(ctx.expr(expr), Expr::Name(_) | Expr::Path { .. })
        && let Some(term) = crate::lambda::unapplied(ctx, expr, expected)?
    {
        return Ok(term);
    }
    // An array in an erased position is the list of the contents of its
    // cells, so a constructor and a call there are checked as that list, and
    // owe its length (`lang.md` 2.10). The value of a block is its last
    // expression and the value of a `match` is that of a branch: each is
    // given there, and owes the length with the facts in scope there.
    // A call that gives an array is a value of the array: one that is no
    // list is checked against the array as it is.
    if matches!(ctx.expr(expr), Expr::Ctor(_) | Expr::Call { .. })
        && let Some((cells, len)) = crate::memory::content_of_array(ctx, expected)?
    {
        let origin = ctx.origin_of_expr(expr);
        let call = matches!(ctx.expr(expr), Expr::Call { .. });
        let checkpoint = ctx.checkpoint();
        match check(ctx, expr, &cells) {
            Ok(term) => return array_of_length(ctx, term, &cells, &len, expected, origin),
            Err(ElabError::Mismatch(_)) if call => ctx.rewind(checkpoint),
            Err(error) => return Err(error),
        }
    }
    // A value of `T` where a `Content(T)` is asked is its `.Initialized`, and so is
    // a constructor of `T` there (`lang.md` 2.10).
    if let Some(elem) = crate::content::content_elem(ctx, expected)? {
        match value_for_content(ctx, expr, expected)? {
            ForContent::Wrap => {
                let origin = ctx.origin_of_expr(expr);
                let term = check(ctx, expr, &elem)?;
                return crate::content::init_term(ctx, &elem, term, origin);
            }
            ForContent::Infer => {
                let (term, found) = infer(ctx, expr)?;
                let origin = ctx.origin_of_expr(expr);
                return check_against(ctx, term, &found, expected, origin);
            }
            ForContent::AsIs => {}
        }
    }
    // A function or a tuple where an `Equal` is expected proves what the `Equal`
    // computes to: two functions are equal at every point, two claims when
    // each implies the other (`lang.md` 1.5).
    if matches!(ctx.expr(expr), Expr::Lambda { .. } | Expr::Tuple(_))
        && let Some(computed) = ctx.unfold_equality(expected)?
    {
        return check(ctx, expr, &computed);
    }
    match ctx.expr(expr) {
        Expr::Hole => {
            let origin = ctx.origin_of_expr(expr);
            let (term, _) = ctx.hole(expected, origin)?;
            Ok(term)
        }
        Expr::List(elems) => check_list(ctx, expr, Literal::Items(elems), expected),
        Expr::Repeat { value, count } => {
            check_list(ctx, expr, Literal::Repeat(value, count), expected)
        }
        Expr::Number(digits) => crate::literal::check(ctx, expr, digits, false, expected),
        Expr::Negative(digits) => crate::literal::check(ctx, expr, digits, true, expected),
        Expr::Name(name) => check_name(ctx, expr, name, expected),
        Expr::Path { base, field } => check_path(ctx, expr, base, field, expected),
        Expr::Ctor(name) => check_ctor(ctx, expr, name, expected),
        // A call that gives a value of the full type is packed where the
        // type of some value is expected, so its own type is worked out
        // first (`lang.md` 2.3). A constructor goes through to the value.
        Expr::Call { head, .. }
            if !matches!(ctx.expr(head), Expr::Ctor(_))
                && crate::some::is_of_a_former(ctx, expected)? =>
        {
            let (term, found) = infer(ctx, expr)?;
            let origin = ctx.origin_of_expr(expr);
            check_against(ctx, term, &found, expected, origin)
        }
        Expr::Call { head, args } => match crate::decide::form(ctx, expr, head, args)? {
            Some((term, found)) => {
                let origin = ctx.origin_of_expr(expr);
                check_against(ctx, term, &found, expected, origin)
            }
            None => call::check_call(ctx, expr, head, args, expected),
        },
        Expr::Block { stmts, tail } if !stmts.is_empty() => {
            let made = block::nested(ctx, expr, Some(expected), &mut |ctx| {
                let term = block::check_block(ctx, expr, stmts, tail, expected)?;
                Ok((term, *expected))
            });
            Ok(made?.0)
        }
        Expr::Block { stmts, tail } => block::check_block(ctx, expr, stmts, tail, expected),
        Expr::Lambda { params, body } => lambda::check_lambda(ctx, expr, params, body, expected),
        Expr::Tuple(elems) => tuple::check_tuple(ctx, expr, elems, expected),
        Expr::Match {
            scrutinee,
            branches,
        } => {
            let made = block::nested(ctx, expr, Some(expected), &mut |ctx| {
                let term = matching::check_match(ctx, expr, scrutinee, branches, expected)?;
                Ok((term, *expected))
            });
            Ok(made?.0)
        }
        // Each form knows the expected type, because an
        // operator against `u64` and a `loop` whose result type comes from
        // its place both need it (`lang.md` 2.8 and 2.11).
        Expr::Binary { .. } => {
            let (term, found) = operator::binary(ctx, expr, Some(expected))?;
            let origin = ctx.origin_of_expr(expr);
            check_against(ctx, term, &found, expected, origin)
        }
        Expr::Str(_) => {
            let (term, found) = operator::string(ctx, expr, Some(expected))?;
            let origin = ctx.origin_of_expr(expr);
            check_against(ctx, term, &found, expected, origin)
        }
        Expr::Loop(id) => {
            let made = block::nested(ctx, expr, Some(expected), &mut |ctx| {
                let term = loops::check_loop(ctx, expr, id, expected)?;
                Ok((term, *expected))
            });
            Ok(made?.0)
        }
        Expr::TupleType(binders) => tuple::check_tuple_type(ctx, expr, binders, expected),
        // `constant Type` is `Type` (`lang.md` 2.15), and is inferred as it is.
        Expr::Const(inner) if !matches!(ctx.expr(inner), Expr::Type) => {
            Ok(constant(ctx, expr, inner, Some(expected))?.0)
        }
        _ => {
            let (term, found) = infer(ctx, expr)?;
            let origin = ctx.origin_of_expr(expr);
            check_against(ctx, term, &found, expected, origin)
        }
    }
}

/// How a form meets a `Content(T)` its place asks for.
enum ForContent {
    /// It is a value of `T`, checked against `T` and wrapped in `.Initialized`.
    Wrap,
    /// It is inferred, and [`check_against`] wraps it when its type is `T`.
    Infer,
    /// It is checked against the `Content(T)` itself.
    AsIs,
}

/// How a form meets a `Content(T)` (`lang.md` 2.10): a literal, a tuple, a
/// lambda, an operator and a constructor of `T` are values of `T`; `.Initialized`
/// and `.Uninitialized` are the content's own; a call is inferred, so that one that
/// gives a `T` is wrapped and one that gives a content is not.
fn value_for_content<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, ForContent> {
    let ctor = match ctx.expr(expr) {
        Expr::Ctor(name) => Some(name),
        Expr::Call { head, .. } => match ctx.expr(head) {
            Expr::Ctor(name) => Some(name),
            _ => return Ok(ForContent::Infer),
        },
        Expr::Number(_)
        | Expr::Negative(_)
        | Expr::Tuple(_)
        | Expr::Lambda { .. }
        | Expr::List(_)
        | Expr::Repeat { .. }
        | Expr::Binary { .. }
        | Expr::Str(_) => return Ok(ForContent::Wrap),
        _ => return Ok(ForContent::AsIs),
    };
    match ctor {
        Some(name) if names::constructor_of(ctx, expected, name.sym)?.is_none() => {
            Ok(ForContent::Wrap)
        }
        _ => Ok(ForContent::AsIs),
    }
}

/// The two literals of a list or an array (`lang.md` 2.11).
#[derive(Clone, Copy)]
pub(crate) enum Literal {
    /// `[a, b]`, and `[]`.
    Items(lus_syntax::ast::Range<ExprId>),
    /// `[e; n]`.
    Repeat(ExprId, ExprId),
}

/// `[a, b]`, `[]` and `[e; n]`, typed by the type their place asks for: a
/// `List(T)`, or an `Array(T, n)` when the number of elements, or the count,
/// is `n` (`lang.md` 2.10, 2.11).
fn check_list<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    literal: Literal,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    // A library with no `List` has no type to give a literal (`lang.md`
    // 2.11 and section 8, LUS1004).
    if ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeList)
        .is_none()
    {
        return Err(crate::operator::unknown_builtin(
            ctx.expr_loc(expr),
            "List",
            "prelude",
            "a list or an array literal is a `List` of the prelude",
        ));
    }
    let forced = ctx.force(expected)?;
    // Where a vector is expected the literal builds one, a lane per item
    // (`lang.md` 2.10).
    if let Some(term) = crate::vector::check_literal(ctx, expr, literal, &forced, expected)? {
        return Ok(term);
    }
    // An array in an erased position is the list of the contents of its
    // cells (`lang.md` 2.10): its literal there is a literal of that list.
    if let Some((cells, len)) = crate::memory::content_of_array(ctx, &forced)? {
        let term = check_list(ctx, expr, literal, &cells)?;
        return array_of_length(ctx, term, &cells, &len, expected, origin);
    }
    if let Value::Array(parts) = &forced {
        return check_array(ctx, expr, literal, parts.0, expected);
    }
    if let Value::Flex(..) = forced {
        return Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a list literal takes its type from where it is used: write the type",
        ));
    }
    let elem = match crate::content::list_elem(ctx, &forced)? {
        Some(elem) => elem,
        None => ctx.fresh_type_meta(origin)?.1,
    };
    let elem_term = ctx.quote(&elem)?;
    let term = match literal {
        Literal::Items(range) => {
            let items = ctx
                .ast()
                .map(|ast| ast.expr_list(range).to_vec())
                .unwrap_or_default();
            let mut terms = Vec::with_capacity(items.len());
            for item in items {
                terms.push(check(ctx, item, &elem)?);
            }
            let range = ctx.cx_mut().store_mut().add_terms(&terms);
            ctx.add(Term::List(elem_term, range), origin)
        }
        Literal::Repeat(value, count) => {
            let item = check(ctx, value, &elem)?;
            let nat = crate::content::nat_type(ctx)?;
            let was = ctx.set_position(Position::Erased);
            let count = check(ctx, count, &nat);
            ctx.set_position(was);
            ctx.add(Term::Repeat(elem_term, item, count?), origin)
        }
    };
    let found = crate::content::list_type(ctx, elem)?;
    check_against(ctx, term, &found, expected, origin)
}

/// A list that stands for an array in an erased position has the length of
/// the array, or it is no value of its type (`lang.md` 2.10).
///
/// # Mirrors
///
/// `lus_kernel::cells::array_content` checks this again: a list of contents
/// that stands for an array has the length of the array (`lang.md` 2.10).
fn array_of_length<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    cells: &Value<'r>,
    len: &Value<'r>,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    // A term that is an array itself is compared as any value is, so that
    // two lengths that differ as written are cast (`lang.md` 3.4).
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    if let Ok(found) = lus_core::check::typing::type_of(cx, levels, &mut locals, term)
        && matches!(ctx.force(&found)?, Value::Array(_))
    {
        return check_against(ctx, term, &found, expected, origin);
    }
    // A literal of the list that waited for its type, as the `0` of
    // `replicate(k, Content.Initialized(0))`, has it now: typed, it no longer holds
    // the length's goal back.
    crate::literal::settle_known(ctx)?;
    match crate::memory::has_the_length(ctx, term, cells, len, origin)? {
        Length::Held => Ok(term),
        // The list carries the proof of its length (`lang.md` 2.10).
        Length::Proved(proof) => {
            let form = ctx
                .cx_mut()
                .store_mut()
                .add_form(lus_core::term::Form::Sized(term, proof));
            Ok(ctx.add(Term::Form(form), origin))
        }
        // The length that is owed, and how it fails (`lang.md` 2.10 and 3.1).
        Length::Owed(read, error) => {
            let names = ctx.names();
            let read = ctx.show(&read, &names);
            let asked = ctx.show(len, &names);
            let array = ctx.show(expected, &names);
            let loc = ctx.loc(origin);
            let mut found = crate::holes::diagnostic(loc, &error);
            let why = match error.code == codes::ARITHMETIC_HOLE_FAILS {
                true => "and these numbers break the equation",
                false => "and the two are not decided equal",
            };
            found.message = format!(
                "this list is given as the content of `{array}` and owes that its length is `{asked}`: \
                 its length is `{read}`, {why}"
            );
            Err(ElabError::of(
                found
                    .with_data("length", Data::str(read))
                    .with_data("owed", Data::str(asked)),
            ))
        }
        Length::Unknown => Err(ElabError::Mismatch(
            ctx.equation_at(origin, cells, expected),
        )),
    }
}

/// An array literal where an `Array(T, n)` is asked for: each element a `T`,
/// and the literal of type `Array(T, m)`, `m` the number of elements or the
/// count, which has to be `n` (`lang.md` 2.10).
///
/// # Mirrors
///
/// `lus_kernel::cells::array_value` checks this again: an array literal against
/// Array(T, n) (`lang.md` 2.10).
fn check_array<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    literal: Literal,
    elem: Value<'r>,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    let elem_term = ctx.quote(&elem)?;
    let (term, count) = match literal {
        Literal::Items(range) => {
            let items = ctx
                .ast()
                .map(|ast| ast.expr_list(range).to_vec())
                .unwrap_or_default();
            let mut terms = Vec::with_capacity(items.len());
            for item in &items {
                terms.push(check(ctx, *item, &elem)?);
            }
            let range = ctx.cx_mut().store_mut().add_terms(&terms);
            let count = Value::Nat(ctx.cx().region().nat(BigUint::from(items.len())));
            (ctx.add(Term::List(elem_term, range), origin), count)
        }
        Literal::Repeat(value, count) => {
            let item = check(ctx, value, &elem)?;
            let nat = crate::content::nat_type(ctx)?;
            let was = ctx.set_position(Position::Erased);
            let count = check(ctx, count, &nat);
            ctx.set_position(was);
            let count = count?;
            let number = ctx.eval(count)?;
            (
                ctx.add(Term::Repeat(elem_term, item, count), origin),
                number,
            )
        }
    };
    let found = Value::Array(ctx.cx().region().alloc((elem, count)));
    check_against(ctx, term, &found, expected, origin)
}

/// Makes the type a form inferred equal to the type its place asks for, and
/// puts in the casts of `lang.md` 3.4 when the two are the same type former at
/// arguments that differ.
///
/// It is the one place where a form that infers meets what is expected of it,
/// so it is the one place 3.4 runs. A cast is tried only where the equation
/// cannot hold: when the two types are fixed, the equation of each differing
/// argument goes to the checker; when one of them still holds an unknown, the
/// cast waits, because the other arguments of the call may fix it.
///
/// # Cost
///
/// One [`Ctx::force`] of each type to see whether either is an array or a
/// content, then the coercions of a content, then one [`Ctx::unify`] of the
/// two types: a comparison that solves the unknowns it meets. When it fails and
/// the two are the same former, it asks whether each is known
/// ([`crate::equal_types::is_known`]) and either defers the cast
/// ([`defer`]: one unknown over the scope, [`Ctx::scope`], a copy of the whole
/// scope) or tries it ([`crate::equal_types::try_cast`], which takes a
/// checkpoint). A term that checks without a cast costs the unification alone.
///
/// # Called by
///
/// [`check`], `crate::block::check_block`, `crate::block::tail_value`,
/// `crate::call::apply_binders`.
pub fn check_against<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    // A value of an integer type where `Natural` or `Integer` is expected is read by
    // `natural` or `integer`, as an operand is (`lang.md` 2.12).
    if let Some(number) = crate::numbers::read_as(ctx, found, expected)? {
        return crate::numbers::reading_of(ctx, (term, found), number, origin);
    }
    // An array in an erased position is the list of the contents of its
    // cells (`lang.md` 2.10), so a list stands there for one.
    if let Some((cells, len)) = crate::memory::content_of_array(ctx, expected)?
        && !matches!(ctx.force(found)?, Value::Array(_) | Value::Flex(..))
    {
        let term = check_against(ctx, term, found, &cells, origin)?;
        return array_of_length(ctx, term, &cells, &len, expected, origin);
    }
    // An erased array where no array is asked is that list.
    if !matches!(ctx.force(expected)?, Value::Array(_) | Value::Flex(..))
        && let Some(cells) = crate::memory::array_as_content(ctx, term, found)?
    {
        return check_against(ctx, term, &cells, expected, origin);
    }
    // A value of the full type where the type of some value of its former
    // is expected is packed (`lang.md` 2.3).
    if let Some(packed) = crate::some::pack_found(ctx, term, found, expected, origin)? {
        return Ok(packed);
    }
    match crate::content::coercion(ctx, found, expected)? {
        Coercion::Itself => {}
        Coercion::Init(elem) => {
            let term = check_against(ctx, term, found, &elem, origin)?;
            return crate::content::init_term(ctx, &elem, term, origin);
        }
        Coercion::Contents(elem) => {
            let list = crate::content::list_type(ctx, elem)?;
            let term = check_against(ctx, term, found, &list, origin)?;
            return crate::content::contents_term(ctx, &elem, term, origin);
        }
    }
    // A function that writes its trace where one whose trace is found is
    // asked is called under the binders asked (`lang.md` 4.2).
    if let Some(widened) = crate::trace::widen(ctx, term, found, expected, origin)? {
        return Ok(widened);
    }
    // A token written where its trace is asked as `append(did, done)` gives
    // `did` as the search would (`lang.md` 4.2).
    let fitted = crate::trace::fit_written(ctx, term, found, expected, origin)?;
    let (term, found) = match &fitted {
        Some((term, found)) => (*term, found),
        None => (term, found),
    };
    // An address of a cell of a some-type where the full type is asked is
    // viewed at the parameters an access to it states (`lang.md` 2.10, 3.4).
    if let Some(viewed) = crate::memory::view(ctx, term, found, expected, origin)? {
        return Ok(viewed);
    }
    let failed = match ctx.unify(origin, found, expected) {
        // The equation holds, or it waits on an unknown. One that waits may
        // still turn out to be a cast, so it is put off with the equation it
        // left behind (`lang.md` 2.3 and 3.4).
        Ok(()) => {
            if let Some(waiting) = ctx.waiting_equation()
                && equal_types::same_former(ctx, found, expected)?
            {
                // The equation is held while the cast is worked out: it must
                // not be reported, and it must not be tried again, before the
                // checker knows whether a cast covers it.
                ctx.hold_equation(waiting);
                let mismatch = ctx.equation_at(origin, found, expected);
                return defer(ctx, origin, term, found, expected, mismatch, Some(waiting));
            }
            return Ok(term);
        }
        Err(ElabError::Mismatch(mismatch)) => mismatch,
        Err(other) => return Err(other),
    };
    if !equal_types::same_former(ctx, found, expected)? {
        return Err(ElabError::Mismatch(failed));
    }
    // A type that still holds an unknown is not fixed, and 3.4 runs only on
    // two types that are. The other arguments of the call may fix it, so the
    // cast waits for them.
    if !equal_types::is_known(ctx, found)? || !equal_types::is_known(ctx, expected)? {
        return defer(ctx, origin, term, found, expected, failed, None);
    }
    match equal_types::try_cast(ctx, origin, term, found, expected, &failed)? {
        Cast::Made(made) => Ok(made),
        Cast::Nothing => Err(ElabError::Mismatch(failed)),
        // The checker tries nothing else and says why, so that a reader knows
        // to write the `cast` and its `Family` (`lang.md` 3.4).
        Cast::Stops(why) => Err(ElabError::CastFailed(Box::new(CastFailure {
            mismatch: failed,
            hole: None,
            notes: vec![why],
        }))),
    }
}

/// Compares the type a form will have with the one its place asks for, before
/// the term of that form is built.
///
/// `lang.md` 3.4 puts no condition on the form of the value, so a call, a
/// `match` and a `loop` are wrapped whole, and the comparison cannot be the
/// answer until the term stands. So the answer here says whether
/// [`check_against`] owes that comparison: it does when the two types cannot
/// be made equal and they are one former at arguments that differ, and when
/// the equation only waits on an unknown, which the arguments may still fix.
/// It owes the reading of an integer where `Natural` or `Integer` is expected too
/// (`lang.md` 2.12).
///
/// An equation that waits is held meanwhile, so that nothing reports it before
/// the cast has had its say; [`owed_cast`] is what lets it go again.
///
/// # Cost
///
/// One [`crate::numbers::read_as`], a force of each type, then one
/// [`Ctx::unify`] of the two types and, when it waits or fails, one
/// [`crate::equal_types::same_former`].
///
/// # Called by
///
/// `crate::call::call`.
pub fn check_result<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    found: &Value<'r>,
    expected: &Value<'r>,
) -> Elab<'r, Owed> {
    if crate::numbers::read_as(ctx, found, expected)?.is_some() {
        return Ok(Owed::Read);
    }
    match ctx.unify(origin, found, expected) {
        Ok(()) => {
            let Some(waiting) = ctx.waiting_equation() else {
                return Ok(Owed::Nothing);
            };
            if !equal_types::same_former(ctx, found, expected)? {
                return Ok(Owed::Nothing);
            }
            ctx.hold_equation(waiting);
            Ok(Owed::Cast(Some(waiting)))
        }
        Err(ElabError::Mismatch(mismatch)) => {
            if equal_types::same_former(ctx, found, expected)? {
                return Ok(Owed::Cast(None));
            }
            Err(ElabError::Mismatch(mismatch))
        }
        Err(other) => Err(other),
    }
}

/// What [`check_result`] left for the term of the form to answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Owed {
    /// The two types fit, or they could never be one former, so the form owes
    /// nothing more.
    Nothing,
    /// The comparison is owed once the term stands, with the equation the
    /// unifier left waiting over the two, held meanwhile.
    Cast(Option<u32>),
    /// The form gives an integer where `Natural` or `Integer` is expected: its term
    /// is read by `natural` or `integer` once it stands (`lang.md` 2.12).
    Read,
}

/// The cast [`check_result`] left owing, now that the term of the form stands.
///
/// The equation that waited is let go again, and the one [`check_against`]
/// makes is the same one with everything checked since in it.
///
/// # Cost
///
/// When a cast is owed, one [`check_against`] of the term, as it says;
/// otherwise constant.
///
/// # Called by
///
/// `crate::call::call`.
pub fn owed_cast<'r>(
    ctx: &mut Ctx<'_, 'r>,
    owed: Owed,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    match owed {
        Owed::Nothing => return Ok(term),
        Owed::Read => {}
        Owed::Cast(waiting) => {
            if let Some(mark) = waiting {
                ctx.forget_equation(mark);
            }
        }
    }
    check_against(ctx, term, found, expected, origin)
}

/// Puts off a cast of `lang.md` 3.4 and gives back what stands for the value
/// meanwhile: a fresh unknown of the type its place asks for, applied to the
/// binders in scope.
///
/// The value goes into the term, into the types of what comes after it and
/// into the equations the checker makes, and by the time the cast is settled
/// no one of those places can be found again. The unknown is in all of them,
/// so solving it once puts the value, or the cast around it, everywhere it
/// belongs. Nothing else solves it: an equation that meets it meanwhile waits,
/// and is checked against the value once it is in.
fn defer<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    mismatch: Box<Mismatch<'r>>,
    waiting: Option<u32>,
) -> Elab<'r, TermId> {
    let (stands_for, value) = ctx.fresh_put_off_meta(expected, origin)?;
    ctx.defer_cast(DeferredCast {
        scope: ctx.scope(),
        origin,
        term,
        stands_for: value,
        found: *found,
        expected: *expected,
        mismatch,
        waiting,
        named: Vec::new(),
    });
    Ok(stands_for)
}

/// `Type`, or `Type` with a mark, which selects the types of that class
/// (`lang.md` 1.2).
fn sort_of_class<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    class: SortClass,
) -> Elab<'r, (TermId, Value<'r>)> {
    let origin = ctx.origin_of_expr(expr);
    let level = ctx.fresh_level();
    let above = ctx.fresh_level();
    // `Type` at one level is a value of `Type` at a higher one
    // (`lang.md` 1.4).
    ctx.level_lt(level, above, origin)?;
    let term = ctx.add(Term::Sort(level, class), origin);
    Ok((term, Value::Sort(above, SortClass::Any)))
}

/// The class a mark before `Type` selects.
fn sort_class(mark: AstMark) -> SortClass {
    match mark {
        AstMark::Zero => SortClass::Zero,
        AstMark::One => SortClass::One,
        AstMark::Tracked => SortClass::Tracked,
        AstMark::Many => SortClass::Many,
        AstMark::Prop => SortClass::Prop,
    }
}

/// Why a mark before a tuple type other than `ghost` is LUS2018: a tuple type has
/// the class of its fields, and `ghost` is the one other class written on it
/// (`lang.md` 2.13).
pub const TUPLE_CLASS: &str =
    "a tuple type has the class of its fields: the one mark written before it is `ghost`";

/// A mark on an expression: the class of `Type`, `type`, `function` or a
/// tuple type, or LUS2018 (`lang.md` 4.6).
fn marked<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    mark: AstMark,
    inner: ExprId,
) -> Elab<'r, (TermId, Value<'r>)> {
    match (mark, ctx.expr(inner)) {
        (_, Expr::Type) => sort_of_class(ctx, expr, sort_class(mark)),
        // `c constant Type` is `c Type` (`lang.md` 2.15).
        (_, Expr::Const(under)) if matches!(ctx.expr(under), Expr::Type) => {
            sort_of_class(ctx, expr, sort_class(mark))
        }
        (_, Expr::TypeDef(id)) => {
            let stated = inductive::Stated {
                class: class_of_mark(mark),
                claim: mark == AstMark::Prop,
            };
            inductive::infer_type_def_of_class(ctx, expr, id, Some(stated))
        }
        (AstMark::Prop, _) => Err(function::plain_prefix_error(ctx, expr, PROP_PLACE)),
        (AstMark::Zero, Expr::Function(id)) => {
            function::infer_function_of_class(ctx, expr, id, SelfAs::Local, PiClass::Zero)
        }
        (AstMark::Tracked, Expr::Function(id)) => {
            function::infer_function_of_class(ctx, expr, id, SelfAs::Local, PiClass::Tracked)
        }
        (_, Expr::Function(_)) => Err(function::plain_prefix_error(
            ctx,
            expr,
            "a function type is `free` already, and no function is used once: write `function`, `ghost function` or `tracked function`",
        )),
        (AstMark::Zero, Expr::TupleType(binders)) => {
            tuple::infer_tuple_type_of_class(ctx, expr, binders, Some(Class::Zero))
        }
        (_, Expr::TupleType(_)) => Err(function::plain_prefix_error(ctx, expr, TUPLE_CLASS)),
        _ => Err(function::plain_prefix_error(
            ctx,
            expr,
            "a mark stands at the head of a binder's type, never inside a larger type or on a result",
        )),
    }
}

/// Why `proposition` anywhere but before `type` or `Type` is LUS2018: it is the
/// class of a claim, which a type states, and a binder holds a proof as its
/// type says (`lang.md` 1.1, 1.2).
pub const PROP_PLACE: &str = "`proposition` stands before `type` or `Type`: a proposition is a type of class `proposition`, and a binder holds a proof as its type says";

/// The class a mark before `type` declares. `proposition` declares `ghost`, and the
/// type is a claim besides.
fn class_of_mark(mark: AstMark) -> Class {
    match mark {
        AstMark::Prop => Class::Zero,
        AstMark::Zero => Class::Zero,
        AstMark::One => Class::One,
        AstMark::Tracked => Class::Tracked,
        AstMark::Many => Class::Many,
    }
}

/// Elaborates an expression and works out its type.
///
/// # Cost
///
/// Elaborates the expression once, each sub-expression through [`check`] or
/// [`infer`] in turn, with no memo. A hole makes a type unknown and a hole over
/// the scope ([`Ctx::hole`]); a name, a path and a call go to their own
/// routines. A block, a `match` and a `loop` run inside
/// [`crate::block::nested`].
///
/// # Called by
///
/// [`check_form`], `crate::block::one_statement`,
/// `crate::block::read_in_front`, `crate::block::tail_value`,
/// `crate::block::binding`.
pub fn infer<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, (TermId, Value<'r>)> {
    if let Some(found) = crate::block::bound_part_use(ctx, expr)? {
        crate::tokens::used(ctx, found.0, ctx.expr_loc(expr));
        return Ok(found);
    }
    match ctx.expr(expr) {
        Expr::Type => sort_of_class(ctx, expr, SortClass::Any),
        Expr::Hole => {
            let origin = ctx.origin_of_expr(expr);
            let (_, ty) = ctx.fresh_type_meta(origin)?;
            let (term, _) = ctx.hole(&ty, origin)?;
            Ok((term, ty))
        }
        Expr::Name(name) => infer_name(ctx, expr, name),
        Expr::Path { base, field } => match memory_path(ctx, expr)? {
            Some(found) => Ok(found),
            None => infer_path(ctx, expr, base, field),
        },
        Expr::SelfFn => infer_self(ctx, expr, false),
        Expr::SelfType => infer_self(ctx, expr, true),
        Expr::Call { head, args } => match crate::decide::form(ctx, expr, head, args)? {
            Some(made) => Ok(made),
            None => call::infer_call(ctx, expr, head, args),
        },
        Expr::Block { stmts, tail } if !stmts.is_empty() => {
            block::nested(ctx, expr, None, &mut |ctx| {
                block::infer_block(ctx, expr, stmts, tail)
            })
        }
        Expr::Block { stmts, tail } => block::infer_block(ctx, expr, stmts, tail),
        Expr::Function(id) => function::infer_function(ctx, expr, id, SelfAs::Local),
        Expr::TupleType(binders) => tuple::infer_tuple_type(ctx, expr, binders),
        Expr::TypeDef(id) => inductive::infer_type_def(ctx, expr, id),
        Expr::Match {
            scrutinee,
            branches,
        } => block::nested(ctx, expr, None, &mut |ctx| {
            matching::infer_match(ctx, expr, scrutinee, branches)
        }),
        Expr::Ctor(name) => Err(names::nothing_gives_its_type(ctx, name)),
        // A mark before `Type`, `type`, `function` or a tuple type is part of
        // that type; anywhere else it stands inside a larger type, since the
        // head of a binder's type reads its own (`lang.md` 1.2 and 4.6).
        Expr::Marked { mark, inner } => marked(ctx, expr, mark, inner),
        // `constant` before a type is the type of its computed values, and
        // before any other expression it computes it (`lang.md` 2.15). The
        // type stands at the head of a binder's type or of a result, which
        // read it themselves, so here it is `constant Type`, which is `Type`,
        // or it stands inside a larger type.
        Expr::Const(inner) if matches!(ctx.expr(inner), Expr::Type) => infer(ctx, inner),
        Expr::Const(inner) => constant(ctx, expr, inner, None),
        Expr::Deref(base) => match memory_path(ctx, expr)? {
            Some(found) => Ok(found),
            None => path::infer_deref(ctx, expr, base),
        },
        Expr::Index { base, .. } => match memory_path(ctx, expr)? {
            Some(found) => Ok(found),
            None => Err(not_an_array(ctx, expr, base)),
        },
        Expr::List(_) | Expr::Repeat { .. } => Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a list literal takes its type from where it is used: write the type",
        )),
        // A literal, a lambda and a tuple take their type from where they are
        // used (`lang.md` 2.3 and 2.13).
        Expr::Number(_) => Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a literal takes its type from where it is used",
        )),
        Expr::Negative(_) => Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a literal takes its type from where it is used",
        )),
        Expr::AddressOf(inner) => crate::memory::address(ctx, expr, inner),
        // The type of a bare entry of a result is read with its binder.
        Expr::Given => Err(function::bare_entry_out_of_place(ctx, expr)),
        Expr::Lambda { .. } => Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a lambda takes its type from where it is used",
        )),
        // `(name)` with no tuple type around it would be a grouping, and a
        // block groups (`lang.md` 2.1).
        // A tuple with no type to take makes its own from its fields
        // (`lang.md` 2.13).
        Expr::Tuple(elems) => match tuple::one_bare_name(ctx, &ctx.args(elems)) {
            Some(name) => Err(tuple::grouping(ctx, expr, name)),
            None => {
                let origin = ctx.origin_of_expr(expr);
                let written = ctx.args(elems);
                tuple::synthesize(ctx, expr, &written, origin)
            }
        },
        // Operators and loops are handled by their dedicated modules.
        Expr::Binary { .. } => operator::binary(ctx, expr, None),
        Expr::Str(_) => operator::string(ctx, expr, None),
        Expr::Loop(id) => {
            block::nested(ctx, expr, None, &mut |ctx| loops::infer_loop(ctx, expr, id))
        }
        // An async function is the value of a definition of the top level,
        // which the parser wrote the parts of (`lang.md` 2.5).
        Expr::Async(_) | Expr::Machine { .. } => {
            Err(ElabError::of(lus_diag::diagnostic::Diagnostic::new(
                lus_diag::codes::STATEMENT_NOT_ALLOWED,
                ctx.expr_loc(expr),
                "an async function stands as the value of a definition of the top level"
                    .to_string(),
            )))
        }
        Expr::Await(request) => crate::machine::await_here(ctx, expr, request),
        Expr::Core(number) => {
            let term = crate::machine::core_here(ctx, expr, number)?;
            let value = ctx.eval(term)?;
            let ty = crate::machine::type_of_core(ctx, term, &value)?;
            Ok((term, ty))
        }
        // Only the step of an async function writes one, as the value of a
        // binding, which `crate::block` reads before it gets here.
        Expr::InFrame(_) => Err(ElabError::never_reached(
            ctx.expr_loc(expr),
            "the cell of a local in a task's frame, outside a binding",
        )),
        // A file the parser could not read is not checked, so nothing reaches
        // this; it is here so that no input can make the checker panic.
        Expr::Error => Err(ElabError::never_reached(
            ctx.expr_loc(expr),
            "an expression the parser could not read",
        )),
    }
}

/// An index step that names no cell (`lang.md` 2.10). A base that has an
/// error of its own gives that one. What is no array has no cells to index:
/// LUS2011. An element is reached through the address of the array, so a
/// library with no `Pointer` has no index (LUS1004), a value that is no place has
/// no address to index through (LUS2038), and in an erased position the
/// address says nothing of what the cell holds (LUS2011).
fn not_an_array<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, base: ExprId) -> ElabError<'r> {
    let ty = match infer(ctx, base) {
        Ok((_, ty)) => ty,
        Err(error) => return error,
    };
    let loc = ctx.expr_loc(expr);
    if let Ok(Value::Array(_)) = ctx.force(&ty) {
        if !crate::memory::addresses_are_values(ctx) {
            return operator::unknown_builtin(
                loc,
                "Pointer",
                "memory",
                "an element of an array is reached through its address, and `Pointer` is of the module `memory`",
            );
        }
        if !crate::memory::is_path(ctx, base) {
            return crate::memory::no_place(loc, "it has no cells to index");
        }
        if ctx.position() == Position::Erased {
            let text = crate::path::text_of(ctx, expr);
            return crate::memory::through_an_address(loc, text);
        }
        // A path to an array in code names a cell, and the read binds it in
        // front of its statement before any expression is inferred.
        return ElabError::never_reached(loc, "an index of an array that is no cell");
    }
    let names = ctx.names();
    let shown = ctx.show(&ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::NO_SUCH_FIELD,
            loc,
            format!("this value has no cells to index: its type is `{shown}`"),
        )
        .with_data("type", Data::str(shown)),
    )
}

/// A path that names a cell in memory, read (`lang.md` 2.10). A library that
/// declares no `Pointer` has no such path.
fn memory_path<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    if crate::memory::addresses_are_values(ctx) {
        return crate::memory::read(ctx, expr);
    }
    Ok(None)
}

/// A name in `check`. A bare name is never a constructor (`lang.md` 2.3).
fn check_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    name: Ident,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let resolved = names::resolve(ctx, name)?;
    let origin = ctx.origin_of_expr(expr);
    let (term, found) = value_of(ctx, origin, resolved, Some(expected))?;
    // A bare former where a type is expected is the type of some value of
    // it (`lang.md` 2.3).
    let text = ctx.text(name.sym).to_string();
    if let Some(made) = crate::some::bare_former(ctx, origin, term, &found, expected, Some(text))? {
        return Ok(made);
    }
    let Some(note) = taken_before(ctx, resolved, name) else {
        return check_against(ctx, term, &found, expected, origin);
    };
    let casts = ctx.casts_len();
    match check_against(ctx, term, &found, expected, origin) {
        Ok(term) => {
            ctx.note_casts_from(casts, &note);
            Ok(term)
        }
        Err(ElabError::Mismatch(mut mismatch)) => {
            mismatch.notes.push(note);
            Err(ElabError::Mismatch(mismatch))
        }
        Err(ElabError::CastFailed(mut failure)) => {
            failure.mismatch.notes.push(note);
            Err(ElabError::CastFailed(failure))
        }
        Err(other) => Err(other),
    }
}

/// Where a statement before took the whole of a local that holds a token
/// (`lang.md` 4.6), as a note for an error at its name. The name still has
/// the type the token had there, so a type that does not match it says what
/// the cell held then: a cut, a read or a write of a field gives the token
/// back at its address, where the search finds it, and not to the name.
fn taken_before<'r>(ctx: &Ctx<'_, 'r>, resolved: Resolved, name: Ident) -> Option<String> {
    let Resolved::Local(at) = resolved else {
        return None;
    };
    let level = ctx.local(at)?.level;
    let here = ctx.loc_of_span(name.span);
    let used = ctx.token_uses().iter().find(|used| {
        used.root == level
            && used.fields.is_empty()
            && used.at.file == here.file
            && used.at.span.end <= here.span.start
    })?;
    let text = ctx.text(name.sym);
    let line = crate::hypotheses::line_of(ctx, used.at);
    Some(match &used.by {
        Some(by) if by.back => format!(
            "`{text}` went to {by} at line {line}, and what the checker gives back is found \
             where it is asked, not by this name: leave `{text}` out"
        ),
        Some(by) => format!("`{text}` went to `{by}` at line {line}"),
        None => format!("`{text}` was used at line {line}"),
    })
}

/// `.Name` in `check`: a constructor of the type the place asks for, and
/// nothing else (`lang.md` 2.3).
fn check_ctor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    name: Ident,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    // A some-type is the one tuple type a constructor goes through.
    let none = lus_syntax::ast::Range::EMPTY;
    if let Some(made) = crate::some::constructor(ctx, expr, name, none, expected, false)? {
        return Ok(made);
    }
    match constructor_of(ctx, expected, name.sym)? {
        Some(ctor) => {
            inductive::check_constructor(ctx, expr, ctor, lus_syntax::ast::Range::EMPTY, expected)
        }
        None => Err(names::no_constructor(ctx, name, expected)),
    }
}

/// `self` or `Self`: the innermost function or `loop`, or the innermost
/// `type`, whatever its label (`lang.md` 2.1).
fn infer_self<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    of_type: bool,
) -> Elab<'r, (TermId, Value<'r>)> {
    let found = if of_type {
        ctx.lookup_self_type()
    } else {
        ctx.lookup_self()
    };
    let Some(at) = found else {
        let loc = ctx.expr_loc(expr);
        let (word, what) = if of_type {
            ("Self", "a `type`")
        } else {
            ("self", "a function or a `loop`")
        };
        return Err(ElabError::of(
            Diagnostic::new(
                codes::UNKNOWN_NAME,
                loc,
                format!("`{word}` is written outside {what}"),
            )
            .with_data("name", Data::str(word)),
        ));
    };
    let origin = ctx.origin_of_expr(expr);
    local_value(ctx, origin, at, None)
}

/// A name in `infer`.
fn infer_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    name: Ident,
) -> Elab<'r, (TermId, Value<'r>)> {
    let resolved = names::resolve(ctx, name)?;
    let origin = ctx.origin_of_expr(expr);
    value_of(ctx, origin, resolved, None)
}

/// The value a name stands for where no expression of the source holds it: the
/// first value of a state variable of a `loop` that has no `= e`
/// (`lang.md` 2.14). It is read exactly as the same name written in the
/// scope outside the loop would be, so a record something rebound there is
/// put together again.
///
/// The name is resolved as a value: the state of a loop stands outside it, so
/// nothing of the state can make the name a constructor of its type.
///
/// # Cost
///
/// One [`crate::names::resolve`] of the name (a scan of the locals and the
/// tables of the module), a new origin, and one [`value_of`].
///
/// # Called by
///
/// `crate::loops::first_value_of`.
pub fn value_of_bare_name<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Ident,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let resolved = names::resolve(ctx, name)?;
    let origin = ctx.origin_of_span(name.span);
    value_of(ctx, origin, resolved, expected)
}

/// The term and the type of a name that is not a constructor. `expected` is
/// the type its place asks for, which a record read whole needs when it is a
/// tuple (`lang.md` 2.10).
fn value_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    resolved: Resolved,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    match resolved {
        Resolved::Local(at) => local_value(ctx, origin, at, expected),
        Resolved::Global(global) => {
            let global = crate::generalize::at_use(ctx, global, origin)?;
            let term = ctx.add(Term::Global(global), origin);
            let ty = mention_type(ctx, global, origin)?;
            // In an erased position a constant whose value is an array
            // written out is the list of the contents of its cells, as a
            // value given to a binder is (`lang.md` 2.10 and 2.15).
            if ctx.position() == Position::Erased {
                let value = ctx.eval(term)?;
                if let Some(named) = crate::content::named_cells_of(ctx, &ty, &value)? {
                    return Ok((ctx.quote(&named)?, ty));
                }
            }
            Ok((term, ty))
        }
    }
}

/// The term and the type of a local, by its place in the scope.
fn local_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    at: usize,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Some(local) = ctx.local(at) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let ty = local.ty;
    let level = local.level;
    let binds = local.kind.binds();
    // A local with an address is read through its access (`lang.md` 2.10).
    // One that binds nothing, as the self name of a definition, carries the
    // level of the binder after it, and has no cell.
    if binds && let Some(found) = crate::memory::name_read(ctx, origin, level)? {
        return Ok(found);
    }
    let (term, _) = ctx.local_use(at, origin)?;
    // A token read by its name went here (`lang.md` 4.6).
    crate::tokens::used(ctx, term, ctx.loc(origin));
    // A record something rebound is no variable any more: it is the
    // fields as they are now, put together again (`lang.md` 2.10).
    if let Some(made) = opened::read_whole(ctx, origin, level, expected)? {
        return Ok(made);
    }
    Ok((term, ty))
}

/// `base.field` where the base is a module; anything else is a field path.
fn infer_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    base: ExprId,
    field: Ident,
) -> Elab<'r, (TermId, Value<'r>)> {
    module_as_value(ctx, expr)?;
    if let Some(target) = names::module_of(ctx, base)? {
        let resolved = names::member(ctx, target, field)?;
        // A name of a module is a global, which no rebind reaches.
        let origin = ctx.origin_of_expr(expr);
        return value_of(ctx, origin, resolved, None);
    }
    let made = path::infer_path(ctx, expr, base, field)?;
    crate::tokens::used(ctx, made.0, ctx.expr_loc(expr));
    Ok(made)
}

/// `base.field` in `check`. A field that holds a record something rebound is
/// read as its fields are now, and a tuple among them takes its type from
/// where it is used (`lang.md` 2.10 and 2.13), so the path gets the expected
/// type.
fn check_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    base: ExprId,
    field: Ident,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    module_as_value(ctx, expr)?;
    let (term, found) = if let Some(target) = names::module_of(ctx, base)? {
        let resolved = names::member(ctx, target, field)?;
        let origin = ctx.origin_of_expr(expr);
        let (term, found) = value_of(ctx, origin, resolved, Some(expected))?;
        // A bare former of a module is the same (`lang.md` 2.3).
        let text = ctx.text(field.sym).to_string();
        if let Some(made) =
            crate::some::bare_former(ctx, origin, term, &found, expected, Some(text))?
        {
            return Ok(made);
        }
        (term, found)
    } else {
        let made = path::check_path(ctx, expr, base, field, expected)?;
        crate::tokens::used(ctx, made.0, ctx.expr_loc(expr));
        made
    };
    let origin = ctx.origin_of_expr(expr);
    check_against(ctx, term, &found, expected, origin)
}

/// LUS1010 when a path names a whole module, `std.array_list`, where a type is
/// asked: a module stands only where no type is asked (`lang.md` 2.9).
fn module_as_value<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, ()> {
    let Some(target) = names::module_of(ctx, expr)? else {
        return Ok(());
    };
    let span = ctx
        .ast()
        .map_or_else(|| lus_diag::span::Span::empty(0), |ast| ast.expr_span(expr));
    Err(names::module_has_no_type(ctx, span, target))
}

/// The type of a global, as a value. It is closed, so it is read in no
/// environment.
///
/// # Cost
///
/// One [`Ctx::eval_in`] of the declared type of the global in the empty
/// environment, on every call: the type is evaluated again each time.
///
/// # Called by
///
/// [`value_of`], `crate::call::apply_named`, `crate::top::define`,
/// `crate::memory::top_global`.
pub fn global_type<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId) -> Elab<'r, Value<'r>> {
    let ty = ctx
        .cx()
        .signature()
        .global(global)
        .ok_or(CoreError::BadId)?
        .ty;
    ctx.eval_in(&Env::empty(), ty)
}

/// The type of the mention of `global` at `origin`: its declared type, at new
/// levels for its free ones where every mention of it stands at levels of
/// its own, an `external` or the name of a `type` (`lang.md` 1.4).
///
/// # Cost
///
/// [`global_type`], and with a scheme a new level for each of its own
/// levels, a constraint for each of its edges, and one walk of the type.
///
/// # Called by
///
/// [`value_of`], `crate::call::apply_named`, `crate::lambda::unapplied`,
/// `crate::memory::top_global`, `crate::numbers::applied`.
pub fn mention_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: GlobalId,
    origin: Origin,
) -> Elab<'r, Value<'r>> {
    let Some(scheme) = ctx.cx().signature().mention_scheme(global).cloned() else {
        return global_type(ctx, global);
    };
    let ty = ctx
        .cx()
        .signature()
        .global(global)
        .ok_or(CoreError::BadId)?
        .ty;
    let (cx, levels) = ctx.core_mut();
    let renamed = lus_core::instance::mention(levels, &scheme, origin)?;
    let ty = lus_core::instance::rename(cx, ty, &renamed, &std::collections::BTreeMap::new())?;
    ctx.eval_in(&Env::empty(), ty)
}

/// Why `constant T` anywhere but at a head is LUS2018 (`lang.md` 2.15).
const CONST_AT_THE_HEAD: &str = "`constant T` stands at the head of the type of a binder or of a result, never inside a larger type";

/// `constant e`: `e` is elaborated as any expression, and the checker runs it
/// once the holes of the definition are decided (`lang.md` 2.15). An unknown
/// stands for the value meanwhile, and the value form solves it. The node
/// this returns is written as `Const(e, v)` when the term is run, and as
/// `e` when it is stuck only at keys.
///
/// What adds nothing is LUS2018 (`lang.md` 2.15): `constant` inside `constant`, and
/// `constant` on a value form as it is written. A `constant` on a term of class `ghost`
/// is found once its type is known, at the end of the definition.
fn constant<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    inner: ExprId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    if ctx.inside_const() > 0 {
        return Err(function::plain_prefix_error(
            ctx,
            expr,
            "a `constant` inside a `constant` adds nothing: the outer one computes all of it",
        ));
    }
    if written_value_form(ctx, inner) {
        return Err(function::plain_prefix_error(
            ctx,
            expr,
            "a value form has nothing to compute: write it without `constant`",
        ));
    }
    let was = ctx.set_inside_const(ctx.inside_const().saturating_add(1));
    let made = constant_body(ctx, inner, expected);
    ctx.set_inside_const(was);
    let (term, ty) = made?;
    // What was computed is a type, so the `constant` stands before a type, and
    // not at a head: a head reads its own (`lang.md` 2.15).
    if matches!(ctx.force(&ty)?, Value::Sort(..)) {
        return Err(function::plain_prefix_error(ctx, expr, CONST_AT_THE_HEAD));
    }
    let origin = ctx.origin_of_expr(expr);
    let (node, value) = ctx.fresh_term_meta(&ty, origin)?;
    let loc = ctx.expr_loc(expr);
    let inner_origin = ctx.origin_of_expr(inner);
    let site = crate::ctx::ConstSite {
        scope: ctx.scope(),
        loc,
        inner: inner_origin,
        term,
        stands_for: value,
        node,
        ty,
        kind: crate::ctx::ConstKind::Written,
    };
    if !crate::constant::settle_now(ctx, &site)? {
        ctx.note_const(site);
    }
    Ok((node, ty))
}

/// The value of a binding of type `constant T`, named `name` (`lang.md` 2.15).
/// One written `constant e` or as a value form is checked as it is; any other
/// is computed by the checker as a `constant` is, with no `constant` written, and
/// has to be closed.
///
/// # Cost
///
/// A value form or a written `constant` is one [`check`]. Any other value is one
/// elaboration of the body at a hoist point ([`constant_body`]), one unknown
/// over the scope ([`Ctx::fresh_term_meta`]), one copy of the whole scope
/// ([`Ctx::scope`]) for the site, and one try to run it at once
/// ([`crate::constant::settle_now`]).
///
/// # Called by
///
/// `crate::block::constant_value`, `crate::block::binding`.
pub fn computed_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: ExprId,
    expected: &Value<'r>,
    name: String,
) -> Elab<'r, TermId> {
    if matches!(ctx.expr(value), Expr::Const(_)) || written_value_form(ctx, value) {
        return check(ctx, value, expected);
    }
    let was = ctx.set_inside_const(ctx.inside_const().saturating_add(1));
    let made = constant_body(ctx, value, Some(expected));
    ctx.set_inside_const(was);
    let (term, ty) = made?;
    let origin = ctx.origin_of_expr(value);
    let (node, stands_for) = ctx.fresh_term_meta(&ty, origin)?;
    let loc = ctx.expr_loc(value);
    let site = crate::ctx::ConstSite {
        scope: ctx.scope(),
        loc,
        inner: origin,
        term,
        stands_for,
        node,
        ty,
        kind: crate::ctx::ConstKind::Binding(name),
    };
    // Computed where it stands when it can be, as a `constant` is: what reads
    // the binding after it, the address of a place inside it among them,
    // reads its value form (`lang.md` 2.15).
    if !crate::constant::settle_now(ctx, &site)? {
        ctx.note_const(site);
    }
    Ok(node)
}

/// True when an expression is a value form as it is written (`lang.md`
/// 2.15): a literal, a string, a lambda, a constructor, a tuple or an array
/// literal given value forms only, or a block that is one of these. A hole and a type stand for
/// erased fields, which a value form drops. A name is left to the
/// evaluation, which tells a variable from a constant.
///
/// # Cost
///
/// Linear in the expression: an iterative walk of its parts, which copies the
/// arguments of each call and tuple it meets. It stops at the first part that
/// is no value form.
///
/// # Called by
///
/// [`constant`], [`computed_value`].
pub(crate) fn written_value_form<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    let mut todo = vec![expr];
    while let Some(expr) = todo.pop() {
        match ctx.expr(expr) {
            Expr::Number(_)
            | Expr::Negative(_)
            | Expr::Str(_)
            | Expr::Lambda { .. }
            | Expr::Ctor(_)
            | Expr::Hole
            | Expr::Type
            | Expr::TupleType(_) => {}
            Expr::Call { head, args } => {
                if !matches!(ctx.expr(head), Expr::Ctor(_)) {
                    return false;
                }
                todo.extend(ctx.args(args).iter().map(|arg| arg.value));
            }
            Expr::Tuple(args) => todo.extend(ctx.args(args).iter().map(|arg| arg.value)),
            Expr::List(elems) => {
                if let Some(ast) = ctx.ast() {
                    todo.extend(ast.expr_list(elems).iter().copied());
                }
            }
            Expr::Repeat { value, count } => todo.extend([value, count]),
            Expr::Block {
                stmts,
                tail: Some(tail),
            } if stmts.is_empty() => todo.push(tail),
            _ => return false,
        }
    }
    true
}

/// The expression under a `constant`. It is a point operators are bound in
/// front of (`lang.md` 2.12), so that what the checker runs holds them: a
/// `constant { 4000 + 96 }` computes its own sum.
fn constant_body<'r>(
    ctx: &mut Ctx<'_, 'r>,
    inner: ExprId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let goal = match expected {
        Some(expected) => Some(*expected),
        None if crate::hoist::has_operator(ctx, inner) => {
            let origin = ctx.origin_of_expr(inner);
            Some(ctx.fresh_type_meta(origin)?.1)
        }
        None => None,
    };
    let mut found: Option<Value> = None;
    let mut body = |ctx: &mut Ctx<'_, 'r>| {
        let (term, ty) = match &goal {
            Some(goal) => (check(ctx, inner, goal)?, *goal),
            None => infer(ctx, inner)?,
        };
        found = Some(ty);
        Ok(term)
    };
    let term = crate::hoist::point(ctx, &[inner], None, goal.as_ref(), &mut body)?;
    let ty = found.ok_or(ElabError::Core(CoreError::BadId))?;
    Ok((term, ty))
}
