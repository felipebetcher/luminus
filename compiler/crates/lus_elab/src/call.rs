//! Calls and implicit arguments (m2.md B6).
//!
//! [`match_arguments`] is steps 2 and 4 on their own: a lambda, a tuple value
//! and a constructor match their fields to a telescope in the same way, so
//! wave B-2 calls it with a telescope of its own.

use lus_core::error::CoreError;
use lus_core::ids::{Mark, Origin, TelescopeId, TermId};
use lus_core::term::{Binder, Term};
use lus_core::value::{Closure, Env, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Arg, Expr, ExprId, Range};

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError};
use crate::expr::{check, infer};
use crate::inductive;
use crate::names::constructor_of;

/// What runs between step 2 and step 4 of a call: it is where the expected
/// type of a call meets the result type, before the arguments are checked.
pub type Between<'a> = &'a mut dyn FnMut(&mut Ctx, &[Value]) -> Elab<()>;

/// A list of binders and the environment their types are read in: what a
/// call, a lambda, a tuple value or a constructor matches its arguments to.
pub struct Binders {
    /// What the types of the binders stand on.
    pub env: Env,
    /// The binders.
    pub telescope: TelescopeId,
}

impl Binders {
    /// The binders of a function type or of a tuple type.
    pub fn of(closure: &Closure) -> Binders {
        Binders {
            env: closure.env.clone(),
            telescope: closure.telescope,
        }
    }
}

/// What matching the arguments to a telescope gave: one term and one value for
/// each binder, in declaration order.
pub struct Matched {
    /// The argument terms, the implicit ones too.
    pub terms: Vec<TermId>,
    /// The argument values, in the same order.
    pub values: Vec<Value>,
}

/// `callee(args)` in `infer` (m2.md B6).
pub fn infer_call(
    ctx: &mut Ctx,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
) -> Elab<(TermId, Value)> {
    call(ctx, expr, callee, args, None)
}

/// `callee(args)` in `check`: the expected type meets the result type before
/// the arguments are checked, so that what it fixes is known (m2.md B6 step 3).
pub fn check_call(
    ctx: &mut Ctx,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
    expected: &Value,
) -> Elab<TermId> {
    let (term, _) = call(ctx, expr, callee, args, Some(expected))?;
    Ok(term)
}

fn call(
    ctx: &mut Ctx,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
    expected: Option<&Value>,
) -> Elab<(TermId, Value)> {
    // 1. A bare name that the expected type makes a constructor is B10.
    if let Expr::Name(name) = ctx.expr(callee)
        && let Some(expected) = expected
        && let Some(ctor) = constructor_of(ctx, expected, name.sym)?
    {
        let term = inductive::check_constructor(ctx, expr, ctor, args, expected)?;
        return Ok((term, expected.clone()));
    }
    let origin = ctx.origin_of_expr(expr);
    let (fun, fun_ty) = infer(ctx, callee)?;
    let Value::Pi(closure) = ctx.force(&fun_ty)? else {
        return Err(not_a_function(ctx, callee, &fun_ty));
    };
    let written = ctx.args(args);
    let binders = Binders::of(&closure);
    let matched = match expected {
        // 3. The result type under the arguments, against the expected type.
        Some(expected) => {
            let expected = expected.clone();
            let closure = closure.clone();
            let mut between = |ctx: &mut Ctx, values: &[Value]| {
                let result = ctx.close(&closure, values)?;
                ctx.unify(origin, &result, &expected)
            };
            match_arguments(
                ctx,
                &binders,
                &written,
                origin,
                "this call",
                Some(&mut between),
            )?
        }
        None => match_arguments(ctx, &binders, &written, origin, "this call", None)?,
    };
    let result = match expected {
        Some(expected) => expected.clone(),
        None => ctx.close(&closure, &matched.values)?,
    };
    let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
    let term = ctx.add(Term::App(fun, range), origin);
    Ok((term, result))
}

/// Matches arguments to a telescope: m2.md B6 steps 2, 3b and 4.
///
/// Step 2 walks the binders left to right and gives every one of them a fresh
/// metavariable, named or not, implicit or explicit. `between` then runs,
/// which is where a call unifies its result type with the expected one and a
/// constructor its result indices. Step 3b checks the arguments by name, in
/// the order they were written, and step 4 the positional ones; each one is
/// made equal to the metavariable that stood for it.
///
/// The arguments are checked only after `between`, so that an argument that
/// takes its type from where it is used knows everything the expected type
/// can tell (m2.md B6 step 3b).
pub fn match_arguments(
    ctx: &mut Ctx,
    binders: &Binders,
    args: &[Arg],
    origin: Origin,
    what: &str,
    between: Option<Between<'_>>,
) -> Elab<Matched> {
    let list = ctx
        .cx()
        .store()
        .telescope(binders.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    // The arguments by name, in the order they were written, and the binder
    // each one goes to.
    let mut by_name: Vec<(usize, ExprId)> = Vec::new();
    let mut positional: Vec<ExprId> = Vec::new();
    for arg in args {
        let Some(name) = arg.name else {
            positional.push(arg.value);
            continue;
        };
        let wanted = ctx.name(name.sym);
        let at = list
            .iter()
            .position(|binder| binder.implicit && binder.name == wanted);
        let Some(at) = at else {
            let loc = ctx.loc_of_span(name.span);
            return Err(no_implicit(
                ctx,
                loc,
                ctx.text(name.sym),
                &list,
                "what is called",
            ));
        };
        if by_name.iter().any(|(taken, _)| *taken == at) {
            let loc = ctx.loc_of_span(name.span);
            return Err(given_twice(ctx, loc, ctx.text(name.sym), &list));
        }
        by_name.push((at, arg.value));
    }
    let explicit = list.iter().filter(|binder| !binder.implicit).count();
    if explicit != positional.len() {
        let loc = ctx.loc(origin);
        return Err(wrong_count(
            ctx,
            loc,
            &list,
            positional.len(),
            what,
            "arguments",
        ));
    }

    // Step 2: every binder takes a fresh metavariable, named or not. An
    // erased binder makes an `Erased` one, which is every implicit binder and
    // so every one an argument by name goes to.
    let mut values: Vec<Value> = Vec::with_capacity(list.len());
    let mut terms: Vec<Option<TermId>> = Vec::with_capacity(list.len());
    let mut metas: Vec<Value> = Vec::with_capacity(list.len());
    for binder in &list {
        let env = binders.env.extend(values.iter().cloned());
        let ty = ctx.eval_in(&env, binder.ty)?;
        let was = position_of(ctx, binder.mark);
        let (term, value) = ctx.fresh_meta(&ty, origin)?;
        ctx.set_position(was);
        terms.push(Some(term));
        metas.push(value.clone());
        values.push(value);
    }

    // Step 3 of a call.
    if let Some(between) = between {
        between(ctx, &values)?;
    }

    // Step 3b: the arguments by name, in the order they were written.
    for (at, arg) in by_name {
        let Some(binder) = list.get(at) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        given(ctx, binders, &metas, at, arg, &mut terms, *binder)?;
    }

    // Step 4: the positional arguments, left to right.
    let mut next = 0;
    for (at, binder) in list.iter().enumerate() {
        if binder.implicit {
            continue;
        }
        let Some(arg) = positional.get(next).copied() else {
            break;
        };
        next += 1;
        given(ctx, binders, &metas, at, arg, &mut terms, *binder)?;
    }
    let terms = terms.into_iter().flatten().collect::<Vec<TermId>>();
    if terms.len() != list.len() {
        return Err(ElabError::Core(CoreError::Arity));
    }
    Ok(Matched { terms, values })
}

/// One argument, by name or by position: it is checked against the type of
/// its binder, under the values of the binders before it, and made equal to
/// the metavariable that stood for it.
fn given(
    ctx: &mut Ctx,
    binders: &Binders,
    metas: &[Value],
    at: usize,
    arg: ExprId,
    terms: &mut [Option<TermId>],
    binder: Binder,
) -> Elab<()> {
    let before = metas.get(..at).unwrap_or_default().iter().cloned();
    let env = binders.env.extend(before);
    let ty = ctx.eval_in(&env, binder.ty)?;
    let was = position_of(ctx, binder.mark);
    let term = check(ctx, arg, &ty)?;
    let value = ctx.eval(term)?;
    ctx.set_position(was);
    if let Some(meta) = metas.get(at) {
        // The elaborator never solves a meta itself (m2.md B2): the argument
        // and what stood for it are one equation like any other, and the ones
        // that wait are tried again after it.
        let here = ctx.origin_of_expr(arg);
        ctx.unify(here, &value, meta)?;
    }
    if let Some(slot) = terms.get_mut(at) {
        *slot = Some(term);
    }
    Ok(())
}

/// An erased binder takes its argument in an erased position (m2.md B2). The
/// caller puts back what this gives.
fn position_of(ctx: &mut Ctx, mark: Mark) -> Position {
    match mark {
        Mark::Erased => ctx.set_position(Position::Erased),
        _ => ctx.position(),
    }
}

/// LUS2010: what is called is no function.
fn not_a_function(ctx: &mut Ctx, callee: ExprId, ty: &Value) -> ElabError {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let loc = ctx.expr_loc(callee);
    ElabError::of(
        Diagnostic::new(
            codes::NOT_A_FUNCTION,
            loc,
            format!("this is not a function: its type is `{text}`"),
        )
        .with_data("type", Data::str(text)),
    )
}

/// LUS2009: one implicit binder given twice. It shows the implicit names as
/// the other LUS2009 does (`lang.md` section 10).
fn given_twice(ctx: &Ctx, at: Loc, name: &str, list: &[Binder]) -> ElabError {
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            at,
            format!("`{name}` is given twice"),
        )
        .with_data("name", Data::str(name))
        .with_data("implicit", Data::List(implicit_names(ctx, list))),
    )
}

/// The names of the implicit binders of a telescope, in order.
fn implicit_names(ctx: &Ctx, list: &[Binder]) -> Vec<Data> {
    list.iter()
        .filter(|binder| binder.implicit)
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect()
}

/// LUS2009: a name that is no implicit binder of what it is given to. A call
/// and a lambda both raise it, so it takes the place and the words and no
/// node of the tree.
pub(crate) fn no_implicit(
    ctx: &Ctx,
    at: Loc,
    name: &str,
    list: &[Binder],
    what: &str,
) -> ElabError {
    ElabError::of(
        Diagnostic::new(
            codes::NO_IMPLICIT_PARAMETER,
            at,
            format!("`{name}` is no implicit parameter of {what}"),
        )
        .with_data("name", Data::str(name))
        .with_data("implicit", Data::List(implicit_names(ctx, list))),
    )
}

/// LUS2008: too few or too many of what comes by position. `places` is what
/// they are called where this is raised: the arguments of a call, the
/// parameters of a lambda, the fields of a tuple.
pub(crate) fn wrong_count(
    ctx: &Ctx,
    at: Loc,
    list: &[Binder],
    found: usize,
    what: &str,
    places: &str,
) -> ElabError {
    let explicit: Vec<Data> = list
        .iter()
        .filter(|binder| !binder.implicit)
        .map(|binder| Data::Str(ctx.text_of(binder.name)))
        .collect();
    let wanted = explicit.len();
    ElabError::of(
        Diagnostic::new(
            codes::WRONG_NUMBER_OF_ARGUMENTS,
            at,
            format!("{what} takes {wanted} {places} and got {found}"),
        )
        .with_data("parameters", Data::List(explicit))
        .with_data("found", Data::str(found.to_string())),
    )
}
