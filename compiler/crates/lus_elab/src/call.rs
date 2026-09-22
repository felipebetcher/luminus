//! Calls and implicit arguments.
//!
//! [`match_arguments`] performs binder allocation and argument checking. A
//! lambda, a tuple value, and a constructor use the same telescope matching.

use lus_core::error::CoreError;
use lus_core::ids::{Mark, Origin, TelescopeId, TermId};
use lus_core::term::{Binder, Term};
use lus_core::value::{Closure, Env, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Arg, Expr, ExprId, Range};

use crate::ctx::{Ctx, LocalKind, Position};
use crate::equal_types::{self, Cast};
use crate::error::{CastFailure, Elab, ElabError};
use crate::expr::{check, infer};
use crate::inductive;
use crate::loops;
use crate::names::constructor_of;

/// What runs between binder allocation and argument checking: it is where the expected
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

/// `callee(args)` in `infer`.
pub fn infer_call(
    ctx: &mut Ctx,
    expr: ExprId,
    callee: ExprId,
    args: Range<Arg>,
) -> Elab<(TermId, Value)> {
    call(ctx, expr, callee, args, None)
}

/// `callee(args)` in `check`: the expected type meets the result type before
/// the arguments are checked, so that what it fixes is known.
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
    // 1. A bare name that the expected type makes a constructor.
    if let Expr::Name(name) = ctx.expr(callee)
        && let Some(expected) = expected
        && let Some(ctor) = constructor_of(ctx, expected, name.sym)?
    {
        let term = inductive::check_constructor(ctx, expr, ctor, args, expected)?;
        return Ok((term, expected.clone()));
    }
    // 1b. The name of the enclosing `loop` is only legal as a callee, and its
    // call owes the decrease of the measure (`lang.md` 2.8).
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

/// Puts in the casts of `lang.md` 3.4 that the arguments put off.
///
/// An argument whose type differed from the one its binder asked for waited
/// for the others, because one of them may be what fixes an unknown the two
/// types hold. They are all checked by now, so each waiting cast is looked at
/// again: the wrapped term replaces the argument's own and the equation
/// between the two types is taken back, since the cast is the answer to it.
///
/// A cast that still cannot be made leaves what it found: an equation that
/// waits is the unifier's and reports itself, and anything else is the
/// ordinary type mismatch.
fn drain_casts(ctx: &mut Ctx, from: usize, terms: &mut [Option<TermId>]) -> Elab<()> {
    let mut taken: Vec<usize> = Vec::new();
    for waiting in ctx.take_deferred_casts(from) {
        // An equation that no longer waits was found true while it was held,
        // so the two types are equal and there is nothing to cast.
        if let Some(mark) = waiting.waiting
            && !ctx.equation_waits(mark)
        {
            continue;
        }
        // The argument is found by the term it was checked to. Two arguments
        // that gave one and the same term take one cast each, in order. A cast
        // that stands at no argument of this call was made inside one of them,
        // and it waits for a call outside this one.
        let Some(at) = terms
            .iter()
            .enumerate()
            .find(|(at, term)| **term == Some(waiting.term) && !taken.contains(at))
            .map(|(at, _)| at)
        else {
            ctx.defer_cast(waiting);
            continue;
        };
        let found = ctx.force(&waiting.found)?;
        let expected = ctx.force(&waiting.expected)?;
        // The two types have to be fully known before 3.4 looks at them
        // (`lang.md` 3.4).
        if !equal_types::is_known(ctx, &found)? || !equal_types::is_known(ctx, &expected)? {
            // An argument of a call outside this one may still be what fixes
            // them, so the cast waits again and keeps holding its equation.
            match waiting.waiting {
                Some(_) => ctx.defer_cast(waiting),
                None => return Err(ElabError::Mismatch(waiting.mismatch)),
            }
            continue;
        }
        match equal_types::try_cast(
            ctx,
            waiting.origin,
            waiting.term,
            &found,
            &expected,
            &waiting.mismatch,
        )? {
            Cast::Made(made) => {
                taken.push(at);
                if let Some(slot) = terms.get_mut(at) {
                    *slot = Some(made);
                }
                // The value has the type its place asks for now, so the
                // equation between the type it had and that one owes nothing.
                if let Some(mark) = waiting.waiting {
                    ctx.forget_equation(mark);
                }
            }
            // No cast can be made: an equation that waited is the unifier's
            // own again, and it reports or solves it as it always would.
            Cast::Nothing => match waiting.waiting {
                Some(mark) => ctx.release_equation(mark),
                None => return Err(ElabError::Mismatch(waiting.mismatch)),
            },
            // The checker tried nothing else and says why, at the place of
            // the value (`lang.md` 3.4).
            Cast::Stops(why) => {
                if let Some(mark) = waiting.waiting {
                    ctx.forget_equation(mark);
                }
                return Err(ElabError::CastFailed(Box::new(CastFailure {
                    mismatch: waiting.mismatch,
                    hole: None,
                    notes: vec![why],
                })));
            }
        }
    }
    Ok(())
}

/// True when the callee is the name of the enclosing `loop`, which is the one
/// place that name may stand (`lang.md` 2.14).
fn calls_a_loop(ctx: &Ctx, callee: ExprId) -> bool {
    let Expr::Name(name) = ctx.expr(callee) else {
        return false;
    };
    let Some(at) = ctx.lookup_local(name.sym) else {
        return false;
    };
    ctx.local(at)
        .is_some_and(|local| matches!(local.kind, LocalKind::SelfLoop(_)))
}

/// Matches arguments to a telescope.
///
/// First, the binders are walked left to right and each gets a fresh
/// metavariable, named or not, implicit or explicit. `between` then runs,
/// which is where a call unifies its result type with the expected one and a
/// constructor its result indices. Named arguments are checked in the order
/// they were written, then positional ones; each one is
/// made equal to the metavariable that stood for it.
///
/// The arguments are checked only after `between`, so that an argument that
/// takes its type from where it is used knows everything the expected type
/// can tell. One that would still have to guess there waits for the others.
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
    // A cast of `lang.md` 3.4 that one of these arguments puts off is drained
    // at the end; the ones that waited before belong to what is outside this.
    let waiting = ctx.deferred_casts();
    // The arguments by name, in the order they were written, the binder each
    // one goes to, and where each argument stands in the source, which is the
    // order the ones that wait are checked in.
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
            "argument",
        ));
    }

    // Every binder takes a fresh metavariable, named or not. An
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

    // Unify the result with the expected type before checking arguments.
    if let Some(between) = between {
        between(ctx, &values)?;
    }

    // Hold back an argument that would have to guess its type,
    // with the binder it goes to.
    let mut later: Vec<(usize, Written)> = Vec::new();

    // Check named arguments in the order they were written.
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

    // Check positional arguments left to right.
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

    // Finally, check the ones that waited, in the order they were written, against
    // the binder types as the other arguments left them. One whose type is
    // still unknown takes the ordinary path and is checked normally.
    later.sort_by_key(|(_, written)| written.place);
    for (at, written) in later {
        let Some(binder) = list.get(at).copied() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        given(ctx, binders, &metas, at, written.expr, &mut terms, binder)?;
    }
    drain_casts(ctx, waiting, &mut terms)?;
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

/// Whether an argument waits for the others: it takes its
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
/// checked once the type of its place is known (`lang.md` 2.3).
///
/// A bare name is one of these when some type in scope has a constructor of
/// that name, whether or not the name also reaches a local or an item: rule 1
/// gives the constructor when the type is known and the local or the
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
        // The elaborator never solves a meta itself: the argument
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

/// An erased binder takes its argument in an erased position (`lang.md` 2.3). The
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
pub(crate) fn given_twice(ctx: &Ctx, at: Loc, name: &str, list: &[Binder]) -> ElabError {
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

/// LUS2008: too few or too many of what comes by position. `places` is what one
/// of them is called where this is raised: an argument of a call, a parameter
/// of a lambda, a field of a tuple.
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
    let wanted = crate::error::counted(explicit.len(), places);
    ElabError::of(
        Diagnostic::new(
            codes::WRONG_NUMBER_OF_ARGUMENTS,
            at,
            format!("{what} takes {wanted} and got {found}"),
        )
        .with_data("parameters", Data::List(explicit))
        .with_data("found", Data::str(found.to_string())),
    )
}
