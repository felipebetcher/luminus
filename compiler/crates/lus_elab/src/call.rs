//! Calls and implicit arguments.
//!
//! [`match_arguments`] performs binder allocation and argument checking. A
//! lambda, a tuple value, and a constructor use the same telescope matching.

use std::cell::Cell;

use lus_core::error::CoreError;
use lus_core::ids::{Origin, TelescopeId, TermId};
use lus_core::term::{Binder, Term};
use lus_core::value::{Closure, Env, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::{Arg, Expr, ExprId, Range};

use crate::ctx::{ClassCheck, Ctx, LocalKind, Position};
use crate::equal_types::{self, Settle, Settled};
use crate::error::{Elab, ElabError};
use crate::expr::{Owed, check, check_result, infer, owed_cast};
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
    // 1. `.Name(args)`: a constructor of the type the place asks for, and
    // nothing else (`lang.md` 2.3).
    if let Expr::Ctor(name) = ctx.expr(callee) {
        let Some(expected) = expected else {
            return Err(ElabError::cannot_infer(
                ctx.expr_loc(callee),
                "a constructor takes its type from where it is used",
            ));
        };
        let Some(ctor) = constructor_of(ctx, expected, name.sym)? else {
            return Err(crate::names::no_constructor(ctx, name, expected));
        };
        let term = inductive::check_constructor(ctx, expr, ctor, args, expected)?;
        return Ok((term, expected.clone()));
    }
    // A bare name that the expected type makes a constructor.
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
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        return Err(not_a_function(ctx, callee, &fun_ty));
    };
    let written = ctx.args(args);
    let binders = Binders::of(&closure);
    // Whether the result type differs from the one the place asks for at an
    // argument of one and the same former, which is a cast of `lang.md` 3.4
    // around the whole call.
    let differs = Cell::new(Owed::Nothing);
    let matched = match expected {
        // 3. The result type under the arguments, against the expected type.
        Some(expected) => {
            let expected = expected.clone();
            let closure = closure.clone();
            let mut between = |ctx: &mut Ctx, values: &[Value]| {
                let result = ctx.close(&closure, values)?;
                // 3.4 puts no condition on the form of the value, and the
                // whole call is what a cast wraps, so a result type that does
                // not fit is looked at again once the term is built.
                differs.set(check_result(ctx, origin, &result, &expected)?);
                Ok(())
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
    static_pointer(ctx, fun, &matched, origin);
    let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
    let mut term = ctx.add(Term::App(fun, range), origin);
    let result = match expected {
        Some(expected) => {
            if differs.get() != Owed::Nothing {
                let found = ctx.close(&closure, &matched.values)?;
                term = owed_cast(ctx, differs.get(), term, &found, expected, origin)?;
            }
            expected.clone()
        }
        None => ctx.close(&closure, &matched.values)?,
    };
    Ok((term, result))
}

/// Puts in the casts of `lang.md` 3.4 that the arguments put off.
///
/// An argument whose type differed from the one its binder asked for waited
/// for the others, because one of them may be what fixes an unknown the two
/// types hold. They are all checked by now, so each waiting cast is looked at
/// again, and the unknown that stood for the value is solved with the cast, or
/// with the value as it was written. One whose two types are still not known
/// waits for a call outside this one.
fn drain_casts(ctx: &mut Ctx, from: usize) -> Elab<()> {
    let mut again = Vec::new();
    let mut owed = None;
    for waiting in ctx.take_deferred_casts(from) {
        match equal_types::settle(ctx, waiting, Settle::Again) {
            Ok(Settled::Done) => {}
            Ok(Settled::Waits(cast)) => again.push(*cast),
            Err(error) => owed = owed.or(Some(error)),
        }
    }
    // The ones that wait again are put back in the order they were made, so
    // that a call outside this one sees them as this one did.
    for cast in again {
        ctx.defer_cast(cast);
    }
    match owed {
        Some(error) => Err(error),
        None => Ok(()),
    }
}

/// True when the callee is the name of the enclosing `loop`, which is the one
/// place that name may stand (`lang.md` 2.14).
fn calls_a_loop(ctx: &Ctx, callee: ExprId) -> bool {
    let found = match ctx.expr(callee) {
        Expr::Name(name) => ctx.lookup_local(name.sym),
        Expr::SelfFn => ctx.lookup_self(),
        _ => None,
    };
    let Some(at) = found else {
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
    // Where the argument of each binder is written, for the class check.
    let mut given_at: Vec<Option<ExprId>> = vec![None; list.len()];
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
        if let Some(slot) = given_at.get_mut(at) {
            *slot = Some(written.expr);
        }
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
        let was = position_of(ctx, *binder, &ty)?;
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
        if let Some(slot) = given_at.get_mut(at) {
            *slot = Some(written.expr);
        }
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
    drain_casts(ctx, waiting)?;
    note_class_checks(ctx, binders, &list, &metas, &terms, &given_at, origin)?;
    let terms = terms.into_iter().flatten().collect::<Vec<TermId>>();
    if terms.len() != list.len() {
        return Err(ElabError::Core(CoreError::Arity));
    }
    Ok(Matched { terms, values })
}

/// Notes every argument given to a binder of type `c Type` with a class, to
/// be checked by class once the holes of the definition are decided
/// (`lang.md` 1.3): until then the argument may be an unknown.
fn note_class_checks(
    ctx: &mut Ctx,
    binders: &Binders,
    list: &[Binder],
    metas: &[Value],
    terms: &[Option<TermId>],
    given_at: &[Option<ExprId>],
    origin: Origin,
) -> Elab<()> {
    for (at, binder) in list.iter().enumerate() {
        let ty = binder_type(ctx, binders, metas, at, *binder)?;
        let Value::Sort(_, sort) = ctx.force(&ty)? else {
            continue;
        };
        if sort == lus_core::term::SortClass::Any {
            continue;
        }
        let Some(arg) = terms.get(at).copied().flatten() else {
            continue;
        };
        let loc = match given_at.get(at).copied().flatten() {
            Some(expr) => ctx.expr_loc(expr),
            None => ctx.loc(origin),
        };
        let types = scope_types(ctx);
        let names = ctx.names().to_vec();
        ctx.note_class_check(ClassCheck {
            loc,
            arg,
            sort,
            types,
            names,
            when_static: None,
        });
    }
    Ok(())
}

/// `Ptr(T, static)` needs `T` of class `*`: a static cell is shared by every
/// mention (`lang.md` 2.10). The region may still be an unknown here, so the
/// check waits for the end of the definition with the rest.
fn static_pointer(ctx: &mut Ctx, fun: TermId, matched: &Matched, origin: Origin) {
    let ptr = ctx.cx().signature().builtins().ptr;
    let is_ptr = matches!(ctx.cx().store().term(fun), Some(Term::Global(id)) if Some(id) == ptr);
    if !is_ptr {
        return;
    }
    let (Some(pointee), Some(region)) = (matched.terms.first(), matched.terms.get(1)) else {
        return;
    };
    let loc = ctx.loc(origin);
    let types = scope_types(ctx);
    let names = ctx.names().to_vec();
    ctx.note_class_check(ClassCheck {
        loc,
        arg: *pointee,
        sort: lus_core::term::SortClass::Many,
        types,
        names,
        when_static: Some(*region),
    });
}

/// The types of the variables in scope, by level, as the class of a type
/// reads them.
fn scope_types(ctx: &Ctx) -> Vec<Value> {
    ctx.locals()
        .iter()
        .filter(|local| local.kind.binds())
        .map(|local| local.ty.clone())
        .collect()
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
        Expr::Number(_) | Expr::Lambda { .. } | Expr::Tuple(_) | Expr::Ctor(_) => true,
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
    let was = position_of(ctx, binder, &ty)?;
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

/// An erased binder takes its argument in an erased position (`lang.md` 2.3):
/// one written `0`, a key, and one whose type is of class `0` (`lang.md`
/// 1.1). The caller puts back what this gives.
fn position_of(ctx: &mut Ctx, binder: Binder, ty: &Value) -> Elab<Position> {
    let erased = binder.written == lus_core::term::Written::Ghost
        || binder.key
        || crate::roles::class_here(ctx, ty)? == lus_core::class::Class4::Zero;
    Ok(if erased {
        ctx.set_position(Position::Erased)
    } else {
        ctx.position()
    })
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
/// the other LUS2009 does (`lang.md` section 8).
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
