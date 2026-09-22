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

use crate::ctx::{Ctx, LocalKind, Position};
use crate::error::{Elab, ElabError};
use crate::expr::{check, infer};
use crate::inductive;
use crate::loops;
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
    // 1b. The name of the enclosing `loop` is only legal as a callee, and its
    // call owes the decrease of the measure, so it is M2.13's (m2c.md C4).
    if calls_a_loop(ctx, callee) {
        return loops::call_of_self(ctx, expr, callee, args, expected);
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

/// True when the callee is the name of the enclosing `loop`. No local is of
/// that kind until M2.13 makes one, so nothing goes this way yet.
fn calls_a_loop(ctx: &Ctx, callee: ExprId) -> bool {
    let Expr::Name(name) = ctx.expr(callee) else {
        return false;
    };
    let Some(at) = ctx.lookup_local(name.sym) else {
        return false;
    };
    ctx.local(at)
        .is_some_and(|local| matches!(local.kind, LocalKind::SelfLoop))
}

/// Matches arguments to a telescope: m2.md B6 steps 2, 3b, 4 and 4b.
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
/// can tell (m2.md B6 step 3b). One that would still have to guess there
/// waits for the others (step 4b, [`waits`]).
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
    // The arguments by name, in the order they were written, the binder each
    // one goes to, and where each argument stands in the source, which is the
    // order the ones that wait are checked in (m2.md B6 step 4b).
    let mut by_name: Vec<(usize, Written)> = Vec::new();
    let mut positional: Vec<Written> = Vec::new();
    for (place, arg) in args.iter().enumerate() {
        let written = Written {
            expr: arg.value,
            place,
        };
        let Some(name) = arg.name else {
            positional.push(written);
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
        by_name.push((at, written));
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

    // What step 4b holds back: an argument that would have to guess its type,
    // with the binder it goes to.
    let mut later: Vec<(usize, Written)> = Vec::new();

    // Step 3b: the arguments by name, in the order they were written.
    for (at, written) in by_name {
        let Some(binder) = list.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        if waits(ctx, binders, &metas, at, written.expr, binder)? {
            later.push((at, written));
            continue;
        }
        given(ctx, binders, &metas, at, written.expr, &mut terms, binder)?;
    }

    // Step 4: the positional arguments, left to right.
    let mut next = 0;
    for (at, binder) in list.iter().enumerate() {
        if binder.implicit {
            continue;
        }
        let Some(written) = positional.get(next).copied() else {
            break;
        };
        next += 1;
        if waits(ctx, binders, &metas, at, written.expr, *binder)? {
            later.push((at, written));
            continue;
        }
        given(ctx, binders, &metas, at, written.expr, &mut terms, *binder)?;
    }

    // Step 4b: the ones that waited, in the order they were written, against
    // the binder types as the other arguments left them. One whose type is
    // still unknown takes the ordinary path and gives what B3 and B4 give.
    later.sort_by_key(|(_, written)| written.place);
    for (at, written) in later {
        let Some(binder) = list.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        given(ctx, binders, &metas, at, written.expr, &mut terms, binder)?;
    }
    let terms = terms.into_iter().flatten().collect::<Vec<TermId>>();
    if terms.len() != list.len() {
        return Err(ElabError::Core(CoreError::Arity));
    }
    Ok(Matched { terms, values })
}

/// One argument as the source wrote it: what it is, and where it stands among
/// the arguments of the call.
#[derive(Clone, Copy)]
struct Written {
    /// The expression.
    expr: ExprId,
    /// Its place in the arguments, counting from the first one.
    place: usize,
}

/// Whether an argument waits for the others (m2.md B6 step 4b): it takes its
/// type from where it stands, and the type of its binder is not known yet.
///
/// The order in which a writer gives the arguments by name must not decide
/// whether a call checks (`lang.md` 2.3), so `f(item: uninit, T: CellState(T))`
/// and `f(T: CellState(T), item: uninit)` are one program.
fn waits(
    ctx: &mut Ctx,
    binders: &Binders,
    metas: &[Value],
    at: usize,
    arg: ExprId,
    binder: Binder,
) -> Elab<bool> {
    if !takes_its_type(ctx, arg) {
        return Ok(false);
    }
    let ty = binder_type(ctx, binders, metas, at, binder)?;
    Ok(matches!(ctx.force(&ty)?, Value::Flex(..)))
}

/// Whether an expression has no type of its own, so that it can only be
/// checked once the type of its place is known (m2.md B1 and B6 step 4b).
///
/// A bare name is one of these when some type in scope has a constructor of
/// that name, whether or not the name also reaches a local or an item: rule 1
/// of B3 gives the constructor when the type is known and the local or the
/// global when it is not, so a call that read the name before it knew the
/// type would let the order of the arguments decide which of the two the
/// writer gets, and say nothing (`lang.md` 2.3, and `half` of 2.3 is the
/// name that has both readings).
fn takes_its_type(ctx: &Ctx, expr: ExprId) -> bool {
    match ctx.expr(expr) {
        Expr::Number(_) | Expr::Lambda { .. } | Expr::Tuple { .. } => true,
        Expr::Name(name) => ctx
            .types_with_ctor(name.sym)
            .iter()
            .any(|(type_con, ctor)| ctx.ctor_is_visible(*type_con, *ctor)),
        _ => false,
    }
}

/// The type of one binder, under the values of the binders before it.
fn binder_type(
    ctx: &Ctx,
    binders: &Binders,
    metas: &[Value],
    at: usize,
    binder: Binder,
) -> Elab<Value> {
    let before = metas.get(..at).unwrap_or_default().iter().cloned();
    let env = binders.env.extend(before);
    ctx.eval_in(&env, binder.ty)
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
    let ty = binder_type(ctx, binders, metas, at, binder)?;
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
