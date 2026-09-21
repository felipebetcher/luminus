//! Lambdas (m2.md B7).
//!
//! A lambda has no type of its own: its parameter types and its marks come
//! from the function type its place asks for (`lang.md` 2.5), so only `check`
//! exists. The parameters are matched to the binders as the arguments of a
//! call are: a plain one to the next explicit binder, `name: pattern` to the
//! implicit binder of that name, and an implicit binder the lambda does not
//! name is still bound, with no surface name.

use lus_core::error::CoreError;
use lus_core::ids::{Origin, TelescopeId, TermId};
use lus_core::term::{Binder, Term};
use lus_core::value::{Closure, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{ExprId, FieldPat, Ident, Pat, PatId, Range};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::pattern;

/// One parameter of a lambda that is a pattern and not a name: the variable it
/// binds, its type, and what to take it apart with.
struct Opened {
    /// The variable the binder bound, as a term.
    scrutinee: TermId,
    /// Its type.
    ty: Value,
    /// The pattern the source wrote.
    pat: PatId,
}

/// `function (params) { body }` against a function type: the parameters are
/// matched to the binders as the arguments of a call are.
pub fn check_lambda(
    ctx: &mut Ctx,
    expr: ExprId,
    params: Range<FieldPat>,
    body: ExprId,
    expected: &Value,
) -> Elab<TermId> {
    let origin = ctx.origin_of_expr(expr);
    let Value::Pi(closure) = ctx.force(expected)? else {
        return Err(ElabError::cannot_infer(
            ctx.expr_loc(expr),
            "a lambda takes its type from where it is used",
        ));
    };
    let list = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let written = ctx
        .ast()
        .map_or(Vec::new(), |ast| ast.field_pats(params).to_vec());

    // The names are checked before the count of the plain parameters, as they
    // are in a call (m2.md B12).
    let mut named: Vec<Option<PatId>> = vec![None; list.len()];
    let mut plain: Vec<PatId> = Vec::new();
    for parameter in &written {
        let Some(name) = parameter.name else {
            plain.push(parameter.pat);
            continue;
        };
        let wanted = ctx.name(name.sym);
        let at = list
            .iter()
            .position(|binder| binder.implicit && binder.name == wanted);
        let Some(at) = at else {
            return Err(no_implicit(ctx, name, &list));
        };
        if named.get(at).copied().flatten().is_some() {
            return Err(given_twice(ctx, name));
        }
        if let Some(slot) = named.get_mut(at) {
            *slot = Some(parameter.pat);
        }
    }
    let explicit = list.iter().filter(|binder| !binder.implicit).count();
    if explicit != plain.len() {
        return Err(wrong_count(ctx, expr, &list, plain.len()));
    }

    let outer = ctx.locals_len();
    let made = binders(ctx, &closure, &list, &named, &plain, body, origin);
    ctx.truncate_locals(outer);
    let (telescope, term) = made?;
    Ok(ctx.add(Term::Lam(telescope, term), origin))
}

/// Brings every binder of the function type into scope, with the name the
/// lambda gave it where it gave one, and elaborates the body under them.
fn binders(
    ctx: &mut Ctx,
    closure: &Closure,
    list: &[Binder],
    named: &[Option<PatId>],
    plain: &[PatId],
    body: ExprId,
    origin: Origin,
) -> Elab<(TelescopeId, TermId)> {
    let mut values: Vec<Value> = Vec::with_capacity(list.len());
    let mut made: Vec<Binder> = Vec::with_capacity(list.len());
    let mut opened: Vec<Opened> = Vec::new();
    let mut next = 0;
    for (at, binder) in list.iter().enumerate() {
        let env = closure.env.extend(values.iter().cloned());
        let ty = ctx.eval_in(&env, binder.ty)?;
        // The binder types come from the expected type, which stands in the
        // environment of its own closure; under the lambda they are written
        // again, so that the `Lam` is a term of the context it sits in.
        let written = ctx.quote(&ty)?;
        let pat = match named.get(at).copied().flatten() {
            Some(pat) => Some(pat),
            None if binder.implicit => None,
            None => {
                let found = plain.get(next).copied();
                next = next.saturating_add(1);
                found
            }
        };
        let (sym, name, takes_apart) = match pat.map(|pat| ctx.pat(pat)) {
            Some(Pat::Name(written)) => (Some(written.sym), ctx.name(written.sym), false),
            // `_` binds a parameter that the body never names.
            Some(Pat::Wildcard) => (None, ctx.no_name(), false),
            // An implicit binder the lambda does not name is still bound, with
            // no surface name; it keeps the name of the type for printing.
            None => (None, binder.name, false),
            Some(_) => (None, binder.name, true),
        };
        let level = ctx.push_bound(sym, name, ty.clone(), Some(binder.mark));
        values.push(Value::var(level));
        made.push(Binder {
            mark: binder.mark,
            name,
            implicit: binder.implicit,
            ty: written,
        });
        if let Some(pat) = pat.filter(|_| takes_apart) {
            let place = ctx.locals_len().saturating_sub(1);
            let (scrutinee, _) = ctx.local_use(place, origin)?;
            opened.push(Opened { scrutinee, ty, pat });
        }
    }
    let result = ctx.close(closure, &values)?;
    let term = take_apart(ctx, &opened, 0, body, &result)?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&made);
    Ok((telescope, term))
}

/// Opens the body with every parameter that is a pattern and not a name, the
/// leftmost outermost (m2.md B7 and B11).
fn take_apart(
    ctx: &mut Ctx,
    opened: &[Opened],
    at: usize,
    body: ExprId,
    expected: &Value,
) -> Elab<TermId> {
    let Some(parameter) = opened.get(at) else {
        return check(ctx, body, expected);
    };
    let mut rest = |ctx: &mut Ctx| take_apart(ctx, opened, at.saturating_add(1), body, expected);
    pattern::bind_pattern(
        ctx,
        parameter.scrutinee,
        &parameter.ty,
        parameter.pat,
        None,
        expected,
        &mut rest,
    )
}

/// LUS2009: a parameter by a name that is no implicit binder of the type.
fn no_implicit(ctx: &Ctx, name: Ident, list: &[Binder]) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let implicit: Vec<Data> = list
        .iter()
        .filter(|binder| binder.implicit)
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let loc = ctx.loc_of_span(name.span);
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            loc,
            format!("`{text}` is no implicit parameter of this type"),
        )
        .with_data("name", Data::str(text))
        .with_data("implicit", Data::List(implicit)),
    )
}

/// LUS2009: one implicit binder bound twice.
fn given_twice(ctx: &Ctx, name: Ident) -> ElabError {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            loc,
            format!("`{text}` is given twice"),
        )
        .with_data("name", Data::str(text)),
    )
}

/// LUS2008: too few or too many plain parameters. It points at the lambda,
/// which is what the reader has to change.
fn wrong_count(ctx: &Ctx, expr: ExprId, list: &[Binder], found: usize) -> ElabError {
    let explicit: Vec<Data> = list
        .iter()
        .filter(|binder| !binder.implicit)
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let wanted = explicit.len();
    let loc = ctx.expr_loc(expr);
    ElabError::of(
        Diagnostic::new(
            codes::WRONG_NUMBER_OF_ARGUMENTS,
            loc,
            format!("this lambda takes {wanted} parameters and got {found}"),
        )
        .with_data("parameters", Data::List(explicit))
        .with_data("found", Data::str(found.to_string())),
    )
}
