//! Lambdas.
//!
//! A lambda has no type of its own: its parameter types and its marks come
//! from the function type its place asks for (`lang.md` 2.5), so only `check`
//! exists. The parameter list is positional (`lang.md` 2.3): a plain
//! parameter takes the next binder the type does not leave out, `name =
//! pattern` binds the left-out binder of that name, and a left-out binder the
//! lambda does not name is still bound, with no surface name. The binders of
//! the lambda keep the names and the roles of the type's, so that a call
//! through it is written as a call through the type.

use lus_core::error::CoreError;
use lus_core::ids::{LocalId, Origin, TelescopeId, TermId};
use lus_core::term::{Binder, PiClass, Role, Term};
use lus_core::value::{Closure, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{ExprId, FieldPat, Ident, Pat, PatId, Range};

use crate::ctx::{Ctx, LocalsMark};
use crate::error::{Elab, ElabError};
use crate::expr::check;
use crate::pattern;
use crate::roles::Callee;

/// One parameter of a lambda that is a pattern and not a name: the variable it
/// binds, its type, and what to take it apart with.
struct Opened<'r> {
    /// The variable the binder bound, as a term.
    scrutinee: TermId,
    /// Its type.
    ty: Value<'r>,
    /// The pattern the source wrote.
    pat: PatId,
}

/// `function (params) { body }` against a function type: the parameters are
/// matched to the binders as the arguments of a call are.
///
/// # Cost
///
/// Reads the function type once ([`Ctx::force`], and the class of the callee),
/// copies its binders, matches each written parameter to a binder (a scan of
/// the binders for each named one), and then opens the binders in order:
/// for each one an environment extended with all the values before it
/// (`closure.env.extend`, a square of the binders in pointer copies), the type
/// evaluated and quoted again whole ([`Ctx::eval_in`], [`Ctx::quote`]), the
/// default likewise, and one [`Ctx::push_bound`] (see its Cost: it reads the
/// class of the type and tells evaluation about the variable). Then one
/// [`Ctx::close`] of the result and one [`check`] of the body, which is the
/// cost of the lambda that matters. A parameter that is a pattern adds one
/// [`Ctx::local_use`] and one `bind_pattern` over the body.
///
/// # Called by
///
/// `crate::expr::check_form`.
pub fn check_lambda<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    params: Range<FieldPat>,
    body: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, TermId> {
    let origin = ctx.origin_of_expr(expr);
    let forced = ctx.force(expected)?;
    // The binders of a lambda for a function type that runs are variables
    // of the program; an erased or a tracked one holds none there
    // (`lang.md` 1.2).
    let tracked = matches!(forced, Value::Pi(_, PiClass::Tracked));
    let runs = !tracked && Callee::of_function(ctx, &forced)? == Callee::Runtime;
    let Value::Pi(closure, _) = forced else {
        let loc = ctx.expr_loc(expr);
        return Err(ctx.takes_its_type(
            loc,
            "a lambda takes its type from where it is used",
            "a function",
            expected,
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
    // are in a call.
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
            .position(|binder| left_out(binder) && binder.name == wanted);
        let Some(at) = at else {
            let loc = ctx.loc_of_span(name.span);
            return Err(no_left_out(ctx, loc, ctx.text(name.sym), &list));
        };
        if named.get(at).copied().flatten().is_some() {
            return Err(given_twice(ctx, name));
        }
        if let Some(slot) = named.get_mut(at) {
            *slot = Some(parameter.pat);
        }
    }
    let listed = list.iter().filter(|binder| !left_out(binder)).count();
    if listed != plain.len() {
        // It points at the lambda, which is what the reader has to change.
        let loc = ctx.expr_loc(expr);
        return Err(wrong_count(ctx, loc, &list, plain.len()));
    }

    let outer = ctx.mark();
    // What the statement around the lambda changes is bound after that
    // statement. A lambda captures erased variables only (`lang.md` 2.5),
    // so every local its body changes is its own, and what the body
    // changed or owes ends with it.
    let aside = ctx.take_rebinds(0);
    let ran = ctx.set_body_runs(runs);
    let around = ctx.enter_body(tracked);
    // A lambda for a tracked function type counts its tokens wherever it
    // stands, though its type is of class `0` (`lang.md` 2.5): its binders
    // and its body are in a position that is tracked. A lambda given to a
    // key is a code address the program calls, so its body runs
    // (`lang.md` 2.15).
    let keyed = runs
        && ctx.position() == crate::ctx::Position::Erased
        && ctx.erased_as() == crate::ctx::ErasedAs::Key;
    let stood = match tracked || keyed {
        true => Some(ctx.set_position(crate::ctx::Position::Runtime)),
        false => None,
    };
    let erased_as = ctx.erased_as();
    let made = binders(ctx, &closure, &list, &named, &plain, body, origin);
    match stood {
        // Back in an erased position, for the reason it was erased for.
        Some(crate::ctx::Position::Erased) => {
            ctx.set_erased(erased_as);
        }
        Some(stood) => {
            ctx.set_position(stood);
        }
        None => {}
    }
    ctx.leave_body(around);
    ctx.set_body_runs(ran);
    ctx.take_rebinds(0);
    ctx.truncate(outer);
    for rebind in aside {
        ctx.note_rebind(rebind);
    }
    let (telescope, term) = made?;
    Ok(ctx.add(Term::Lam(telescope, term), origin))
}

/// Brings every binder of the function type into scope, with the name the
/// lambda gave it where it gave one, and elaborates the body under them.
fn binders<'r>(
    ctx: &mut Ctx<'_, 'r>,
    closure: &Closure<'r>,
    list: &[Binder],
    named: &[Option<PatId>],
    plain: &[PatId],
    body: ExprId,
    origin: Origin,
) -> Elab<'r, (TelescopeId, TermId)> {
    let mut values: Vec<Value> = Vec::with_capacity(list.len());
    let mut made: Vec<Binder> = Vec::with_capacity(list.len());
    let mut ids: Vec<LocalId> = Vec::with_capacity(list.len());
    let mut opened: Vec<Opened> = Vec::new();
    let mut next = 0;
    let first = ctx.mark();
    for (at, binder) in list.iter().enumerate() {
        let env = closure
            .env
            .extend(ctx.cx().region(), values.iter().cloned());
        let ty = ctx.eval_in(&env, binder.ty)?;
        // The binder types come from the expected type, which stands in the
        // environment of its own closure; under the lambda they are written
        // again, so that the `Lam` is a term of the context it sits in.
        let written = ctx.quote(&ty)?;
        let default = match binder.default {
            Some(default) => {
                let value = ctx.eval_in(&env, default)?;
                Some(ctx.quote(&value)?)
            }
            None => None,
        };
        let pat = match named.get(at).copied().flatten() {
            Some(pat) => Some(pat),
            None if left_out(binder) => None,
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
            // A left-out binder the lambda does not name is still bound, with
            // no surface name; it keeps the name of the type for printing.
            None => (None, binder.name, false),
            Some(_) => (None, binder.name, true),
        };
        let local = ctx.push_bound(sym, name, ty, Some(binder.mark_shim()));
        values.push(Value::free(local));
        ids.push(local);
        // The binder keeps the name and the role the type gave it: a call
        // through the lambda writes its entries as a call through the type
        // does (`lang.md` 2.3).
        made.push(binder.with_ty(written).with_default(default));
        if let Some(pat) = pat.filter(|_| takes_apart) {
            let place = ctx.locals_len().saturating_sub(1);
            let (scrutinee, _) = ctx.local_use(place, origin)?;
            opened.push(Opened { scrutinee, ty, pat });
        }
    }
    let result = ctx.close(closure, &values)?;
    let term = take_apart(ctx, &opened, (0, first), body, &result, origin)?;
    let term = ctx.close_over(term, &ids)?;
    let made = ctx.close_telescope(&made, &ids)?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&made);
    Ok((telescope, term))
}

/// Opens the body with every parameter that is a pattern and not a name, the
/// leftmost outermost. A parameter whose address the body takes, and a
/// variable a pattern binds, is a cell from the start of the body
/// (`lang.md` 2.10): `first` is the scope before the parameters.
fn take_apart<'r>(
    ctx: &mut Ctx<'_, 'r>,
    opened: &[Opened<'r>],
    (at, first): (usize, LocalsMark),
    body: ExprId,
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let Some(parameter) = opened.get(at) else {
        let nodes = [lus_syntax::ast::NodeId::Expr(body)];
        return crate::memory::with_cells(ctx, first, &nodes, body, origin, &mut |ctx| {
            check(ctx, body, expected)
        });
    };
    let next = (at.saturating_add(1), first);
    let mut rest = |ctx: &mut Ctx<'_, 'r>| take_apart(ctx, opened, next, body, expected, origin);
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

/// Whether a call through the type leaves the binder out, so that a lambda
/// binds it by name and not by its place in the list (`lang.md` 2.3).
fn left_out(binder: &Binder) -> bool {
    matches!(binder.role, Role::Implicit | Role::Defaulted | Role::Found)
}

/// LUS2008: a lambda whose plain parameters are not as many as the binders
/// its type does not leave out. Where it wrote more, and the type leaves
/// some out, the message names those: a binder the type leaves out is bound
/// by name or not at all (`lang.md` 2.3), so a plain parameter never takes
/// one, though the lambda means it to.
fn wrong_count<'r>(ctx: &Ctx<'_, 'r>, at: Loc, list: &[Binder], found: usize) -> ElabError<'r> {
    let names = |leaves: bool| -> Vec<String> {
        list.iter()
            .filter(|binder| left_out(binder) == leaves)
            .map(|binder| ctx.text_of(binder.name))
            .collect()
    };
    let (taken, left) = (names(false), names(true));
    let wanted = crate::error::counted(taken.len(), "parameter");
    let mut message = format!("this lambda takes {wanted} and got {found}");
    let leaves = found > taken.len() && !left.is_empty();
    if leaves {
        let listed: Vec<String> = left.iter().map(|name| format!("`{name}`")).collect();
        message.push_str(&format!(
            ": its type leaves out {}, which a lambda binds by name, `name = pattern`, or leaves out",
            listed.join(", ")
        ));
    }
    let mut diagnostic = Diagnostic::new(codes::WRONG_NUMBER_OF_ARGUMENTS, at, message)
        .with_data(
            "parameters",
            Data::List(taken.into_iter().map(Data::Str).collect()),
        )
        .with_data("found", Data::str(found.to_string()));
    if leaves {
        diagnostic = diagnostic.with_data(
            "left_out",
            Data::List(left.into_iter().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic)
}

/// LUS2009: a name that is no binder the lambda may bind by name, with the
/// binders it may.
fn no_left_out<'r>(ctx: &Ctx<'_, 'r>, at: Loc, name: &str, list: &[Binder]) -> ElabError<'r> {
    let binders: Vec<Data> = list
        .iter()
        .filter(|binder| left_out(binder))
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            at,
            format!("`{name}` is not a binder this lambda may bind by name"),
        )
        .with_data("name", Data::str(name))
        .with_data("binders", Data::List(binders)),
    )
}

/// LUS2020: one implicit binder bound twice: an entry is written once
/// (`lang.md` 2.3 and section 8).
fn given_twice<'r>(ctx: &Ctx<'_, 'r>, name: Ident) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    ElabError::of(
        Diagnostic::new(
            codes::ENTRY_NOT_WRITTEN_AS_ASKED,
            loc,
            format!("`{text}` is given twice: write it once"),
        )
        .with_data("entry", Data::str(text))
        .with_data("rule", Data::str("once")),
    )
}
