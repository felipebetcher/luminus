//! The two ways an expression is elaborated: `check` against a
//! type that the place asks for, and `infer`, which works the type out.
//!
//! A form with no `check` rule of its own is inferred and its type is made
//! equal to the expected one, and a failure there is LUS2001.

use lus_core::error::CoreError;
use lus_core::ids::GlobalId;
use lus_core::ids::Origin;
use lus_core::ids::TermId;
use lus_core::nat::BigUint;
use lus_core::term::Term;
use lus_core::value::{Env, Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Expr, ExprId, Ident};
use lus_syntax::intern::Symbol;

use crate::block;
use crate::call;
use crate::ctx::{Ctx, DeferredCast, LocalKind};
use crate::equal_types::{self, Cast};
use crate::error::{CastFailure, Elab, ElabError};
use crate::function::{self, SelfAs};
use crate::inductive;
use crate::lambda;
use crate::loops;
use crate::matching;
use crate::names::{self, PathHead, Resolved};
use crate::opened;
use crate::operator;
use crate::path;
use crate::tuple;

/// Elaborates an expression against the type its place asks for.
pub fn check(ctx: &mut Ctx, expr: ExprId, expected: &Value) -> Elab<TermId> {
    match ctx.expr(expr) {
        Expr::Hole => {
            let origin = ctx.origin_of_expr(expr);
            let (term, _) = ctx.hole(expected, origin)?;
            Ok(term)
        }
        Expr::Number(digits) => check_number(ctx, expr, digits, expected),
        Expr::Name(name) => check_name(ctx, expr, name, expected),
        Expr::Path { base, field } => check_path(ctx, expr, base, field, expected),
        Expr::Call { callee, args } => call::check_call(ctx, expr, callee, args, expected),
        Expr::Block { stmts } => block::check_block(ctx, expr, stmts, expected),
        Expr::Lambda { params, body } => lambda::check_lambda(ctx, expr, params, body, expected),
        Expr::Tuple { elems } => tuple::check_tuple(ctx, expr, elems, expected),
        Expr::Match(id) => matching::check_match(ctx, expr, id, expected),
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
        Expr::Loop(id) => loops::check_loop(ctx, expr, id, expected),
        _ => {
            let (term, found) = infer(ctx, expr)?;
            let origin = ctx.origin_of_expr(expr);
            check_against(ctx, term, &found, expected, origin)
        }
    }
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
pub fn check_against(
    ctx: &mut Ctx,
    term: TermId,
    found: &Value,
    expected: &Value,
    origin: Origin,
) -> Elab<TermId> {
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
                ctx.defer_cast(DeferredCast {
                    origin,
                    term,
                    found: found.clone(),
                    expected: expected.clone(),
                    mismatch,
                    waiting: Some(waiting),
                });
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
        ctx.defer_cast(DeferredCast {
            origin,
            term,
            found: found.clone(),
            expected: expected.clone(),
            mismatch: failed,
            waiting: None,
        });
        return Ok(term);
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

/// Elaborates an expression and works out its type.
pub fn infer(ctx: &mut Ctx, expr: ExprId) -> Elab<(TermId, Value)> {
    match ctx.expr(expr) {
        Expr::Type => {
            let origin = ctx.origin_of_expr(expr);
            let level = ctx.fresh_level();
            let above = ctx.fresh_level();
            // `Type` at one level is a value of `Type` at a higher one
            // (`lang.md` 1.4).
            ctx.level_lt(level, above, origin)?;
            let term = ctx.add(Term::Sort(level), origin);
            Ok((term, Value::Sort(above)))
        }
        Expr::Hole => {
            let origin = ctx.origin_of_expr(expr);
            let (_, ty) = ctx.fresh_type_meta(origin)?;
            let (term, _) = ctx.hole(&ty, origin)?;
            Ok((term, ty))
        }
        Expr::Name(name) => infer_name(ctx, expr, name),
        Expr::Path { base, field } => infer_path(ctx, expr, base, field),
        Expr::Call { callee, args } => call::infer_call(ctx, expr, callee, args),
        Expr::Block { stmts } => block::infer_block(ctx, expr, stmts),
        Expr::Function(id) => function::infer_function(ctx, expr, id, SelfAs::Local),
        Expr::TupleType(id) => tuple::infer_tuple_type(ctx, expr, id),
        Expr::TypeDef(id) => inductive::infer_type_def(ctx, expr, id),
        Expr::Match(id) => matching::infer_match(ctx, expr, id),
        // A literal, a lambda and a tuple take their type from where they are
        // used (`lang.md` 2.3 and 2.13).
        Expr::Number(_) => Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a literal takes its type from where it is used",
        )),
        Expr::Lambda { .. } => Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a lambda takes its type from where it is used",
        )),
        Expr::Tuple { .. } => Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a tuple takes its type from where it is used",
        )),
        // Operators and loops are handled by their dedicated modules.
        Expr::Binary { .. } => operator::binary(ctx, expr, None),
        Expr::Str(_) => operator::string(ctx, expr, None),
        Expr::Loop(id) => loops::infer_loop(ctx, expr, id),
        // A file the parser could not read is not checked, so nothing reaches
        // this; it is here so that no input can make the checker panic.
        Expr::Error => Err(ElabError::not_built_yet(
            ctx.expr_loc(expr),
            "an expression the parser could not read",
        )),
    }
}

/// A number, which has no type of its own: `Nat`, or the `u64` of
/// `machine.lus` (`lang.md` 2.11).
fn check_number(ctx: &mut Ctx, expr: ExprId, digits: Symbol, expected: &Value) -> Elab<TermId> {
    let text = ctx.text(digits);
    let Ok(number) = text.parse::<BigUint>() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let origin = ctx.origin_of_expr(expr);
    let forced = ctx.force(expected)?;
    let builtins = *ctx.cx().signature().builtins();
    match forced {
        Value::TypeCon(id, _) if builtins.nat == Some(id) => {
            let nat = ctx.cx_mut().store_mut().add_nat(number);
            Ok(ctx.add(Term::Nat(nat), origin))
        }
        Value::Rigid(Head::Global(id), ref spine)
            if spine.is_empty() && builtins.u64_type == Some(id) =>
        {
            let digits = number.to_u64_digits();
            if digits.len() > 1 {
                let loc = ctx.expr_loc(expr);
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::U64_LITERAL_DOES_NOT_FIT,
                        loc,
                        format!("`{text}` is more than a `u64` holds"),
                    )
                    .with_data("literal", Data::str(text)),
                ));
            }
            let value = digits.first().copied().unwrap_or(0);
            Ok(ctx.add(Term::U64(value), origin))
        }
        _ => {
            let loc = ctx.expr_loc(expr);
            Err(ctx.takes_its_type(
                loc,
                "a literal takes its type from where it is used",
                "a number",
                expected,
            ))
        }
    }
}

/// A name in `check`: the expected type may make it a constructor
/// (`lang.md` 2.3).
fn check_name(ctx: &mut Ctx, expr: ExprId, name: Ident, expected: &Value) -> Elab<TermId> {
    let resolved = names::resolve(ctx, name, Some(expected))?;
    if let Resolved::Ctor(ctor) = resolved {
        return inductive::check_constructor(
            ctx,
            expr,
            ctor,
            lus_syntax::ast::Range::EMPTY,
            expected,
        );
    }
    let origin = ctx.origin_of_expr(expr);
    let (term, found) = value_of(ctx, origin, name, resolved, Some(expected))?;
    check_against(ctx, term, &found, expected, origin)
}

/// A name in `infer`.
fn infer_name(ctx: &mut Ctx, expr: ExprId, name: Ident) -> Elab<(TermId, Value)> {
    let resolved = names::resolve(ctx, name, None)?;
    let origin = ctx.origin_of_expr(expr);
    value_of(ctx, origin, name, resolved, None)
}

/// The value a name stands for where no expression of the source holds it: the
/// first value of a state variable of a `loop` that has no `= e`
/// (`lang.md` 2.14). It is read exactly as the same name written in the
/// scope outside the loop would be, so a record something rebound there is
/// put together again.
///
/// The name is resolved as a value: the state of a loop stands outside it, so
/// nothing of the state can make the name a constructor of its type.
pub fn value_of_bare_name(
    ctx: &mut Ctx,
    name: Ident,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    let resolved = names::resolve(ctx, name, None)?;
    let origin = ctx.origin_of_span(name.span);
    value_of(ctx, origin, name, resolved, expected)
}

/// The term and the type of a name that is not a constructor. `expected` is
/// the type its place asks for, which a record read whole needs when it is a
/// tuple (`lang.md` 2.10).
fn value_of(
    ctx: &mut Ctx,
    origin: Origin,
    name: Ident,
    resolved: Resolved,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    match resolved {
        Resolved::Local(at) => {
            let Some(local) = ctx.local(at) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            // A field of a tuple type is never written bare (`lang.md` 2.13).
            if let LocalKind::TupleSelf(_) = local.kind {
                let text = ctx.text(name.sym).to_string();
                let loc = ctx.loc_of_span(name.span);
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::NO_SUCH_FIELD,
                        loc,
                        format!("`{text}` is the name of a tuple type: write a field of it"),
                    )
                    .with_data("name", Data::str(text)),
                ));
            }
            let ty = local.ty.clone();
            let level = local.level;
            let (term, _) = ctx.local_use(at, origin)?;
            // A record something rebound is no variable any more: it is the
            // fields as they are now, put together again (`lang.md` 2.10).
            if let Some(made) = opened::read_whole(ctx, origin, level, expected)? {
                return Ok(made);
            }
            Ok((term, ty))
        }
        Resolved::Global(global) => {
            let term = ctx.add(Term::Global(global), origin);
            let ty = global_type(ctx, global)?;
            Ok((term, ty))
        }
        // A constructor with no expected type never gets here: `names` reports
        // it as LUS2004.
        Resolved::Ctor(ctor) => {
            let loc = ctx.loc_of_span(name.span);
            let _ = ctor;
            Err(ElabError::cannot_infer(
                loc,
                "a constructor takes its type from where it is used",
            ))
        }
    }
}

/// `base.field` where the base is a module; anything else is a field path.
fn infer_path(ctx: &mut Ctx, expr: ExprId, base: ExprId, field: Ident) -> Elab<(TermId, Value)> {
    if let Expr::Name(name) = ctx.expr(base)
        && let PathHead::Module(target) = names::resolve_head(ctx, name)?
    {
        let resolved = names::member(ctx, target, field)?;
        // A name of a module is a global, which no rebind reaches.
        let origin = ctx.origin_of_expr(expr);
        return value_of(ctx, origin, field, resolved, None);
    }
    path::infer_path(ctx, expr, base, field)
}

/// `base.field` in `check`. A field that holds a record something rebound is
/// read as its fields are now, and a tuple among them takes its type from
/// where it is used (`lang.md` 2.10 and 2.13), so the path gets the expected
/// type.
fn check_path(
    ctx: &mut Ctx,
    expr: ExprId,
    base: ExprId,
    field: Ident,
    expected: &Value,
) -> Elab<TermId> {
    let (term, found) = if let Expr::Name(name) = ctx.expr(base)
        && let PathHead::Module(target) = names::resolve_head(ctx, name)?
    {
        let resolved = names::member(ctx, target, field)?;
        let origin = ctx.origin_of_expr(expr);
        value_of(ctx, origin, field, resolved, Some(expected))?
    } else {
        path::check_path(ctx, expr, base, field, expected)?
    };
    let origin = ctx.origin_of_expr(expr);
    check_against(ctx, term, &found, expected, origin)
}

/// The type of a global, as a value. It is closed, so it is read in no
/// environment.
pub fn global_type(ctx: &mut Ctx, global: GlobalId) -> Elab<Value> {
    let ty = ctx
        .cx()
        .signature()
        .global(global)
        .ok_or(CoreError::BadId)?
        .ty;
    ctx.eval_in(&Env::empty(), ty)
}
