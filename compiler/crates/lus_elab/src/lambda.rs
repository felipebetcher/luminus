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

use lus_core::value::{Closure, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{ExprId, FieldPat, Ident, Pat, PatId, Range};
use lus_term::error::CoreError;
use lus_term::ids::{Mark, Origin, TelescopeId, TermId};
use lus_term::term::{Binder, PiClass, Role, Term};

use crate::ctx::Ctx;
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
    let mut list = list;
    written_left_out(ctx, &mut list, &written, expr)?;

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

    // A kept part left out at the call is the tokens of the scope around
    // the lambda that its body takes (`lang.md` 4.8): the body is read once
    // to find them, seeing that scope, and that reading is undone.
    if tracked && let Some(kept) = open_kept(ctx, &closure, &list)? {
        let start = ctx.depth();
        let taken = ctx.probe(|ctx| {
            let before = ctx.collect_kept(start);
            let unit = unit_type(ctx, origin);
            let _ = ctx.unify(origin, &kept, &unit);
            let _ = in_lambda_body(ctx, (runs, tracked), |ctx| {
                binders(ctx, &closure, &list, &named, &plain, body, origin)
            });
            ctx.collected_kept(before)
        });
        kept_of(ctx, &kept, &taken, origin)?;
    }
    let made = in_lambda_body(ctx, (runs, tracked), |ctx| {
        binders(ctx, &closure, &list, &named, &plain, body, origin)
    });
    let (telescope, term) = made?;
    // A lambda that applies an operator to its binders in order is the name
    // of the operation, where the name has its type (`lang.md` 2.12).
    crate::numbers::spelled_lambda(ctx, expr, params, body, expected)?;
    Ok(ctx.add(Term::Lam(telescope, term), origin))
}

/// A name of a function written unapplied where a function type is
/// expected, whose own binders are more than that type's: the lambda of
/// the expected type that calls it (`lang.md` 2.12). The binders the
/// expected type gives go to the binders a call writes, in order; every
/// other binder is found as a call finds it, from the types or by the
/// table of instances (`lang.md` 4.7). So `Sorted(Less, items)` and
/// `fold(items, sum)` check. A binder a call writes that the expected type
/// has no binder for is what the name owes, and is refused unless its type
/// is `Unit`: `sum` at `u64` owes that the sum fits, and fits no function of
/// two arguments. `None` where the name is no function, or where its type
/// has no more binders than the expected one, which conversion then judges.
///
/// # Cost
///
/// One read of each function type, then what a lambda of the expected type
/// costs ([`check_lambda`]) with one call made by the checker as its body
/// ([`crate::call::apply_named`]).
///
/// # Called by
///
/// `crate::expr::check_form`.
pub fn unapplied<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, Option<TermId>> {
    let Some(global) = crate::names::global_named(ctx, expr) else {
        return Ok(None);
    };
    let name = crate::numbers::source_text(ctx, expr);
    let origin = ctx.origin_of_expr(expr);
    // An operation of the prelude at a number is the number's own
    // definition, as its operator is (`lang.md` 2.12).
    let Some(own) = crate::numbers::own_definition(ctx, global, expected)? else {
        return unapplied_global(ctx, (global, &name), expected, origin);
    };
    if let Some(term) = unapplied_global(ctx, (own, &name), expected, origin)? {
        return Ok(Some(term));
    }
    let (term, ty) = crate::generalize::mention(ctx, own, origin)?;
    Ok(Some(crate::expr::check_against(
        ctx, term, &ty, expected, origin,
    )?))
}

/// [`unapplied`] of a global named `name` in the source.
///
/// # Cost
///
/// Two reads of function types and a copy of their telescopes, then the
/// lambda: a call made by the checker as its body
/// ([`crate::call::apply_named`]), one check of its result against the
/// expected one, and a look at each binder the name's call writes.
///
/// # Called by
///
/// [`unapplied`], `crate::numbers::spelled_lambda`.
pub(crate) fn unapplied_global<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (global, name): (lus_term::ids::GlobalId, &str),
    expected: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let forced = ctx.force(expected)?;
    let tracked = matches!(forced, Value::Pi(_, PiClass::Tracked));
    let Value::Pi(closure, _) = forced else {
        return Ok(None);
    };
    let own_ty = crate::expr::global_type(ctx, global)?;
    let Value::Pi(own, _) = ctx.force(&own_ty)? else {
        return Ok(None);
    };
    let store = ctx.cx().store();
    let list = store
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let own_list = store
        .telescope(own.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if own_list.len() <= list.len() {
        return Ok(None);
    }
    // The binders a call of the name writes, in order.
    let written: Vec<Binder> = own_list
        .iter()
        .filter(|binder| matches!(binder.role, Role::Positional | Role::Named))
        .copied()
        .collect();
    if written.len() < list.len() {
        return Ok(None);
    }
    let runs = !tracked && Callee::of_function(ctx, &forced)? == Callee::Runtime;
    let made = in_lambda_body(ctx, (runs, tracked), |ctx| {
        eta(
            ctx,
            (global, name),
            &closure,
            &list,
            (&written, &own_list),
            origin,
        )
    });
    let (telescope, body) = made?;
    Ok(Some(ctx.add(Term::Lam(telescope, body), origin)))
}

/// Elaborates the binders and the body of a lambda, written or made for a
/// name written unapplied, for a function type that runs (`runs`) or is
/// tracked (`tracked`).
///
/// What the statement around the lambda changes is bound after that
/// statement. A lambda captures erased variables only (`lang.md` 2.5), so
/// every local its body changes is its own, and what the body changed or
/// owes ends with it. A lambda for a tracked function type counts its tokens
/// wherever it stands, though its type is of class `ghost` (`lang.md` 2.5):
/// its binders and its body are in a position that is tracked. A lambda
/// given to a key is a code address the program calls, so its body runs
/// (`lang.md` 2.15).
fn in_lambda_body<'s, 'r, T>(
    ctx: &mut Ctx<'s, 'r>,
    (runs, tracked): (bool, bool),
    inside: impl FnOnce(&mut Ctx<'s, 'r>) -> Elab<'r, T>,
) -> Elab<'r, T> {
    let outer = ctx.locals_len();
    let aside = ctx.take_rebinds(0);
    let ran = ctx.set_body_runs(runs);
    let around = ctx.enter_body(tracked);
    let keyed = runs
        && ctx.position() == crate::ctx::Position::Erased
        && ctx.erased_as() == crate::ctx::ErasedAs::Key;
    let stood = match tracked || keyed {
        true => Some(ctx.set_position(crate::ctx::Position::Runtime)),
        false => None,
    };
    let erased_as = ctx.erased_as();
    let made = inside(ctx);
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
    ctx.truncate_locals(outer);
    for rebind in aside {
        ctx.note_rebind(rebind);
    }
    made
}

/// The binders of the expected type in scope, and the call of `global` on
/// them as the body.
fn eta<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (global, name): (lus_term::ids::GlobalId, &str),
    closure: &Closure<'r>,
    list: &[Binder],
    (written, own_list): (&[Binder], &[Binder]),
    origin: Origin,
) -> Elab<'r, (TelescopeId, TermId)> {
    let mut values: Vec<Value> = Vec::with_capacity(list.len());
    let mut made: Vec<Binder> = Vec::with_capacity(list.len());
    let mut places: Vec<(usize, Value<'r>)> = Vec::with_capacity(list.len());
    for binder in list {
        let env = closure
            .env
            .extend(ctx.cx().region(), values.iter().cloned());
        let ty = ctx.eval_in(&env, binder.ty)?;
        let quoted = ctx.quote(&ty)?;
        let default = binder.default.map(|default| {
            let value = ctx.eval_in(&env, default)?;
            ctx.quote(&value)
        })?;
        let level = ctx.push_bound(None, binder.name, ty, Some(binder.mark_shim()));
        values.push(Value::var(level));
        made.push(binder.with_ty(quoted).with_default(default));
        places.push((ctx.locals_len().saturating_sub(1), ty));
    }
    // Each binder is used once all of them are in scope: a use is an index
    // from where it is made, and one made before the next binder came would
    // name that binder instead.
    let mut given: Vec<(String, TermId, Value<'r>)> = Vec::with_capacity(list.len());
    for ((place, ty), to) in places.into_iter().zip(written) {
        let (term, _) = ctx.local_use(place, origin)?;
        given.push((ctx.text_of(to.name), term, ty));
    }
    let entries: Vec<(&str, crate::call::Entry<'r>)> = given
        .iter()
        .map(|(to, term, ty)| (to.as_str(), crate::call::Entry::Term(*term, *ty)))
        .collect();
    let applied = crate::call::apply_named(ctx, global, &entries, origin, name)?;
    let result = ctx.close(closure, &values)?;
    let body = crate::expr::check_against(ctx, applied.term, &applied.result, &result, origin)?;
    // A binder a call writes that the expected type has no binder for is
    // what the name owes: nothing only where the call fixed it, as a `Unit`
    // it fills or a type the others fix. One that does not run and whose
    // declaration writes no `= _` is written too (`lang.md` 2.3).
    let given: Vec<_> = written
        .iter()
        .take(list.len())
        .map(|one| one.name)
        .collect();
    for (at, owed) in own_list.iter().enumerate() {
        let writes = matches!(
            owed.role,
            Role::Positional | Role::Named | Role::Written { .. }
        );
        if !writes || given.contains(&owed.name) {
            continue;
        }
        let (Some(value), Some(ty)) = (applied.values.get(at), applied.types.get(at)) else {
            continue;
        };
        if matches!(ctx.force(value)?, Value::Flex(..)) {
            return Err(owes(ctx, origin, name, owed, ty));
        }
    }
    let telescope = ctx.cx_mut().store_mut().add_telescope(&made);
    Ok((telescope, body))
}

/// LUS2001: a name written unapplied where the expected function has no
/// binder for what it owes.
fn owes<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    name: &str,
    owed: &Binder,
    ty: &Value<'r>,
) -> ElabError<'r> {
    let names = ctx.names();
    let shown = ctx.show(ty, &names);
    let binder = ctx.text_of(owed.name);
    let loc = ctx.loc(origin);
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!(
                "`{name}` owes `{binder}: {shown}` here, and the function expected has no binder for it: write a lambda that gives it"
            ),
        )
        .with_data("name", Data::str(name))
        .with_data("binder", Data::str(binder))
        .with_data("owes", Data::str(shown)),
    )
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
    let mut opened: Vec<Opened> = Vec::new();
    let mut next = 0;
    let first = ctx.locals_len();
    // A lambda takes the type it is checked against, so a binder that type
    // calls through is a function value whose calls are terms in the body
    // too (rule 6 of `lang.md` 1.3), as one of a definition is.
    let called = lus_core::check::action::called_through(ctx.cx(), closure.telescope, closure.body)
        .unwrap_or_default();
    for (at, binder) in list.iter().enumerate() {
        let env = closure
            .env
            .extend(ctx.cx().region(), values.iter().cloned());
        let ty = ctx.eval_in(&env, binder.ty)?;
        // The binder types come from the expected type, which stands in the
        // environment of its own closure; under the lambda they are written
        // again, so that the `Lam` is a term of the context it sits in.
        let written = ctx.quote(&ty)?;
        let default = binder.default.map(|default| {
            let value = ctx.eval_in(&env, default)?;
            ctx.quote(&value)
        })?;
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
        let known = called.get(at).copied().unwrap_or(false)
            && matches!(binder.mark_shim(), Mark::Many | Mark::One)
            && !crate::hoist::acts_by_type(ctx, &ty);
        let level = ctx.push_bound(sym, name, ty, Some(binder.mark_shim()));
        if known {
            ctx.set_known(level);
        }
        values.push(Value::var(level));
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
    let telescope = ctx.cx_mut().store_mut().add_telescope(&made);
    Ok((telescope, term))
}

/// The type of the left-out binder of a tracked lambda that is an unknown
/// of `tracked Type`: the kept part that a call of `trade.make` or of
/// `invariant.create` leaves out (`lang.md` 4.8). `None` where no binder is
/// such, or more than one is.
fn open_kept<'r>(
    ctx: &mut Ctx<'_, 'r>,
    closure: &Closure<'r>,
    list: &[Binder],
) -> Elab<'r, Option<Value<'r>>> {
    let depth = ctx.depth();
    let mut values: Vec<Value> = Vec::with_capacity(list.len());
    let mut found = None;
    for (at, binder) in list.iter().enumerate() {
        let env = closure
            .env
            .extend(ctx.cx().region(), values.iter().cloned());
        values.push(Value::var(lus_term::ids::Lvl(
            depth
                .0
                .saturating_add(u32::try_from(at).unwrap_or(u32::MAX)),
        )));
        if !left_out(binder) {
            continue;
        }
        let ty = ctx.eval_in(&env, binder.ty)?;
        let Value::Flex(meta, _) = ctx.force(&ty)? else {
            continue;
        };
        let of = ctx.cx().metas().ty(meta).cloned();
        let tracked = match of {
            Some(of) => matches!(
                ctx.force(&of)?,
                Value::Sort(_, lus_term::term::SortClass::Tracked)
            ),
            None => false,
        };
        if !tracked {
            continue;
        }
        if found.is_some() {
            return Ok(None);
        }
        found = Some(ty);
    }
    Ok(found)
}

/// The tuple type of no field.
fn unit_type<'r>(ctx: &mut Ctx<'_, 'r>, origin: Origin) -> Value<'r> {
    let telescope = ctx.cx_mut().store_mut().add_telescope(&[]);
    let term = ctx.add(Term::TupleTy(telescope, None), origin);
    ctx.eval(term).unwrap_or(Value::var(lus_term::ids::Lvl(0)))
}

/// Fixes the kept part `kept` as the tuple of the tokens at `taken`, by
/// their types where the call stands, a field for each, named after the
/// token (`lang.md` 4.8). The call finds each field among its tokens.
fn kept_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    kept: &Value<'r>,
    taken: &[(lus_term::ids::Lvl, Vec<u32>)],
    origin: Origin,
) -> Elab<'r, ()> {
    let here = ctx.locals_len();
    let mut made_fields = Vec::with_capacity(taken.len());
    let mut made = Ok(());
    for (root, fields) in taken {
        let steps = match crate::tokens::steps_of(ctx, *root, fields) {
            Ok(steps) => steps,
            Err(error) => {
                made = Err(error);
                break;
            }
        };
        let (_, _, ty) = match crate::tokens::at_path(ctx, *root, &steps, origin) {
            Ok(found) => found,
            Err(error) => {
                made = Err(error);
                break;
            }
        };
        let mut text = ctx
            .local_at(*root)
            .map(|local| ctx.text_of(local.name))
            .unwrap_or_default();
        for (_, name) in &steps {
            text.push('_');
            text.push_str(&ctx.text_of(*name));
        }
        // A token that is a local gives the field its name; one at a path
        // into a local, the names along it.
        let name = match (steps.is_empty(), ctx.local_at(*root)) {
            (true, Some(local)) => local.name,
            _ => ctx.made_name(&text),
        };
        let written = match ctx.quote(&ty) {
            Ok(written) => written,
            Err(error) => {
                made = Err(error);
                break;
            }
        };
        // Each field is a token the call finds in its scope.
        let mut field = Binder::new(name, written, lus_term::term::Written::None, false);
        field.role = Role::Found;
        made_fields.push(field);
        ctx.push_bound(None, name, ty, None);
    }
    ctx.truncate_locals(here);
    made?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&made_fields);
    let term = ctx.add(Term::TupleTy(telescope, None), origin);
    let tuple = ctx.eval(term)?;
    ctx.unify(origin, kept, &tuple)
}

/// Opens the body with every parameter that is a pattern and not a name, the
/// leftmost outermost. A parameter whose address the body takes, and a
/// variable a pattern binds, is a cell from the start of the body
/// (`lang.md` 2.10): `first` is where the parameters start among the locals.
fn take_apart<'r>(
    ctx: &mut Ctx<'_, 'r>,
    opened: &[Opened<'r>],
    (at, first): (usize, usize),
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

/// LUS2054 for a lambda that lists the binders of its type as if the ones a
/// call writes, which do not run, were left out: it binds one of them by
/// name, or lists the others only. Each is then read as one declared `= _`,
/// as its class read it before a declaration said so, and the fix writes
/// that `= _` at its declaration (`lang.md` 2.3).
fn written_left_out<'r>(
    ctx: &mut Ctx<'_, 'r>,
    list: &mut [Binder],
    written: &[lus_syntax::ast::FieldPat],
    expr: ExprId,
) -> Elab<'r, ()> {
    if !list.iter().any(|binder| binder.role.is_written()) {
        return Ok(());
    }
    let plain = written
        .iter()
        .filter(|parameter| parameter.name.is_none())
        .count();
    let names_one = written
        .iter()
        .filter_map(|parameter| parameter.name)
        .any(|name| {
            let wanted = ctx.name(name.sym);
            list.iter()
                .any(|binder| binder.role.is_written() && binder.name == wanted)
        });
    let listed = list.iter().filter(|binder| !left_out(binder)).count();
    let without = list
        .iter()
        .filter(|binder| !left_out(binder) && !binder.role.is_written())
        .count();
    if (!names_one && listed == plain) || without != plain {
        return Ok(());
    }
    let declared: Vec<Binder> = list.to_vec();
    let mut missing = Vec::new();
    for (at, binder) in list.iter_mut().enumerate() {
        if binder.role.is_written() {
            crate::call::found_where_left_out(binder);
            missing.push(at);
        }
    }
    if ctx.is_made(expr) {
        return Ok(());
    }
    let loc = ctx.expr_loc(expr);
    let diagnostic = crate::call::left_out_written(
        ctx,
        &declared,
        &missing,
        (loc, crate::call::LeftOutBy::Lambda),
    );
    ctx.spell(diagnostic);
    Ok(())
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

/// LUS2055: one implicit binder bound twice: an entry is written once
/// (`lang.md` 2.3 and section 8).
fn given_twice<'r>(ctx: &Ctx<'_, 'r>, name: Ident) -> ElabError<'r> {
    let text = ctx.text(name.sym).to_string();
    let loc = ctx.loc_of_span(name.span);
    ElabError::of(
        Diagnostic::new(
            codes::ENTRY_MISSING_OR_TWICE,
            loc,
            format!("`{text}` is given twice: write it once"),
        )
        .with_data("entry", Data::str(text))
        .with_data("rule", Data::str("once")),
    )
}
