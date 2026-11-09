//! Equal types: the casts of `lang.md` 3.4.
//!
//! A value of type `A` used where `B` is expected, with `A` and `B` the same
//! type former applied to arguments that differ, is wrapped in `cast` of the
//! prelude, one argument at a time, left to right. The step for position `i`
//! takes the family `function (x) { F(b1, .., x, .., an); }` — the arguments
//! before `i` already replaced, the ones after not yet — and owes
//! `Equal(Ti, ai, bi)`, which the checker decides by 3.1 and 3.2.
//!
//! It runs only where `check` would report the ordinary type mismatch, and only
//! when both types are fully known: an unknown left in either is a type that
//! unification has not fixed, and an equation about it would be about the wrong
//! terms. Nothing runs either way: a `cast` compiles to its argument
//! (`lang.md` section 5).

use lus_core::check::typing::type_of;
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Elim, Env, Head, Spine, Value};
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, Ix, Lvl, Mark, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::{Binder, Term, Written};

use crate::ctx::{Ctx, DeferredCast};
use crate::error::{CastFailure, Elab, ElabError};
use crate::holes::AskedBy;
use crate::unify::Mismatch;

/// The type former two types share, when `lang.md` 3.4 lets a cast go between
/// them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Former {
    /// A `type`: an inductive type former.
    Inductive(TypeConId),
    /// A declared former: an `axiom` or an `external` whose type is a function
    /// type to `Type`, and a stuck call of one.
    Declared(GlobalId),
}

/// One type read as a former applied to its arguments.
struct Applied<'r> {
    former: Former,
    args: Vec<Value<'r>>,
    /// What the binders of the former are read in: at the levels of the
    /// mention (`lang.md` 1.4).
    base: Env<'r>,
}

/// What the binders of `former` are read in at the mention whose instance
/// is `levels` (`lang.md` 1.4).
fn base_of<'r>(ctx: &Ctx<'_, 'r>, former: Former, levels: lus_core::value::Levels<'r>) -> Env<'r> {
    match former {
        Former::Inductive(id) => lus_core::eval::former_env(ctx.cx(), id, levels),
        Former::Declared(id) => lus_core::eval::levels_env(ctx.cx(), id, levels),
    }
}

/// One step of `lang.md` 3.4, worked out before any of them is made: the
/// position, the type of the argument there, the two arguments, and the family.
struct Step<'r> {
    /// The type of the argument at the position, which is the type of the
    /// equation the step owes.
    ty: Value<'r>,
    /// The argument the value has there.
    from: Value<'r>,
    /// The argument its place asks for there.
    to: Value<'r>,
    /// The family `function (x) { F(b1, .., x, .., an); }` of the step.
    family: TermId,
    /// Set where the step is at the content of an access to an array, and
    /// both contents are full (`lang.md` 2.10).
    cells: Option<Cells<'r>>,
}

/// A step between two full contents of an array. The equation it owes is
/// the one between the lists the two hold, and the cast goes along the
/// equation between the two arrays.
struct Cells<'r> {
    /// `List(Content(T))`, the type of the two lists.
    list: Value<'r>,
    /// The list the value holds.
    from: Value<'r>,
    /// The list its place asks for.
    to: Value<'r>,
    /// The type of the value before the step.
    found: Value<'r>,
}

/// What 3.4 did with one value.
pub enum Cast {
    /// The value, wrapped in one `cast` for each argument that differs.
    Made(TermId),
    /// Nothing was made, and there is nothing to say: the two types are not
    /// one former applied to arguments, or no argument of them differs.
    Nothing,
    /// The checker tried nothing else, and this is why. The error is the
    /// ordinary type mismatch with this sentence under it (`lang.md` 3.4).
    Stops(String),
}

/// Whether anything can still fix the two types of a cast that waits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Settle {
    /// A call outside this one may still fix them, so a cast whose types are
    /// not known waits again.
    Again,
    /// Nothing comes after this, so a cast whose types are not known gives up.
    Last,
}

/// What settling a cast that waited left behind.
pub enum Settled<'r> {
    /// The cast was made, or given up on: the unknown that stood for the value
    /// is solved and nothing more is owed here.
    Done,
    /// The two types still hold an unknown, so the cast waits again.
    Waits(Box<DeferredCast<'r>>),
}

/// Looks again at a cast of `lang.md` 3.4 that waited for an unknown.
///
/// The unknown that stood for the value is solved either way: with the cast
/// when one was made, and with the value as it was written when none could be.
/// So nothing has to find the value in a term again, and a cast reaches every
/// place the value went.
///
/// A cast that still cannot be made leaves what it found: an equation that
/// waits is the unifier's and reports itself, and anything else is the
/// ordinary type mismatch.
///
/// # Cost
///
/// Puts the scope of the cast back and takes the scope that was, with
/// [`Ctx::enter_scope`] twice, each of which clones the whole vector of locals of
/// a scope. Then it forces both types, asks [`is_known`] of each (one walk of a
/// type for unsolved unknowns), and calls [`try_cast`] once. A cast that is
/// given up, or made, solves the unknown that stood for it with
/// [`Ctx::solve_for`], which builds an environment of one variable for each
/// local in scope and unifies once. So it costs the locals in scope, plus the
/// cost of [`try_cast`]; a cast that waits again costs only the first part, and
/// is asked again at the end of each call that may still fix its types.
///
/// # Invariants
///
/// The scope is put back on every path, on an error as on success, so the
/// context is as it was. The unknown that stood for the value is solved in every
/// case that gives [`Settled::Done`]. The equation the cast held is taken back
/// only where the cast was made: a cast that gives up, or stops with an error,
/// lets it go again.
///
/// # Called by
///
/// `crate::ctx::Ctx::settle_casts`, `crate::call::drain_casts`.
pub fn settle<'r>(
    ctx: &mut Ctx<'_, 'r>,
    mut cast: DeferredCast<'r>,
    when: Settle,
) -> Elab<'r, Settled<'r>> {
    // The term a cast wraps, the family it builds and the equation it owes all
    // stand where the value was written, so the scope goes back on first: at
    // the end of a definition it is gone.
    let was = ctx.enter_scope(cast.scope.clone());
    let named = std::mem::take(&mut cast.named);
    let stands_for = cast.stands_for;
    let made = match settle_in_scope(ctx, cast, when) {
        Ok(Settled::Waits(mut cast)) => {
            cast.named = named;
            Ok(Settled::Waits(cast))
        }
        Ok(Settled::Done) => name_settled(ctx, &stands_for, named).map(|()| Settled::Done),
        Err(error) => Err(error),
    };
    ctx.enter_scope(was);
    made
}

/// Makes each binder given the value equal to it, now that the value is in,
/// as the types after the binder name it: an array written out is the list
/// of the contents of its cells there (`lang.md` 2.10). The value is read
/// with every binding in scope read through, since a binding is
/// transparent (2.7) and the unknown of the binder stands under none.
fn name_settled<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: &Value<'r>,
    named: Vec<crate::ctx::NamedBy<'r>>,
) -> Elab<'r, ()> {
    if named.is_empty() {
        return Ok(());
    }
    let term = ctx.quote(value)?;
    let value = ctx.eval(term)?;
    for one in named {
        let value = crate::content::as_named(ctx, &one.ty, value)?;
        ctx.unify(one.origin, &value, &one.meta)?;
    }
    Ok(())
}

/// The same, with the scope of the value already in force.
fn settle_in_scope<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cast: DeferredCast<'r>,
    when: Settle,
) -> Elab<'r, Settled<'r>> {
    // An equation that no longer waits was found true while it was held, so
    // the two types are equal and there is nothing to cast.
    if let Some(mark) = cast.waiting
        && !ctx.equation_waits(mark)
    {
        stands_as_written(ctx, &cast)?;
        return Ok(Settled::Done);
    }
    // The two types are read again with what their unknowns were solved to,
    // and with no definition run: a call of a defined former is still that
    // former at its arguments, as it was where the cast was put off
    // (`lang.md` 3.4). Forcing would run a former that computes, as a
    // proposition by recursion does, into the `match` it is stuck on, which
    // is no former at all.
    let found = {
        let term = ctx.quote(&cast.found)?;
        ctx.eval(term)?
    };
    let expected = {
        let term = ctx.quote(&cast.expected)?;
        ctx.eval(term)?
    };
    // The two types have to be fully known before 3.4 looks at them
    // (`lang.md` 3.4).
    if !is_known(ctx, &found)? || !is_known(ctx, &expected)? {
        if when == Settle::Again {
            return Ok(Settled::Waits(Box::new(cast)));
        }
        stands_as_written(ctx, &cast)?;
        return match cast.waiting {
            Some(mark) => {
                ctx.release_equation(mark);
                Ok(Settled::Done)
            }
            None => Err(ElabError::Mismatch(cast.mismatch)),
        };
    }
    match try_cast(
        ctx,
        cast.origin,
        cast.term,
        &found,
        &expected,
        &cast.mismatch,
    )? {
        Cast::Made(made) => {
            ctx.solve_for(cast.origin, &cast.stands_for, made)?;
            // The value has the type its place asks for now, so the equation
            // between the type it had and that one owes nothing.
            if let Some(mark) = cast.waiting {
                ctx.forget_equation(mark);
            }
            Ok(Settled::Done)
        }
        // No cast can be made: an equation that waited is the unifier's own
        // again, and it reports or solves it as it always would.
        Cast::Nothing => {
            stands_as_written(ctx, &cast)?;
            match cast.waiting {
                Some(mark) => {
                    ctx.release_equation(mark);
                    Ok(Settled::Done)
                }
                None => Err(ElabError::Mismatch(cast.mismatch)),
            }
        }
        // The checker tried nothing else and says why, at the place of the
        // value (`lang.md` 3.4).
        Cast::Stops(why) => {
            stands_as_written(ctx, &cast)?;
            // No cast covers the equation, so it is the unifier's again, as
            // where nothing was made: only a cast that was made takes it
            // back.
            if let Some(mark) = cast.waiting {
                ctx.release_equation(mark);
            }
            Err(ElabError::CastFailed(Box::new(CastFailure {
                mismatch: cast.mismatch,
                hole: None,
                notes: vec![why],
            })))
        }
    }
}

/// The value stands as the source wrote it: the unknown that stood for it is
/// solved with the term that was inferred, and no cast goes around it.
fn stands_as_written<'r>(ctx: &mut Ctx<'_, 'r>, cast: &DeferredCast<'r>) -> Elab<'r, ()> {
    ctx.solve_for(cast.origin, &cast.stands_for, cast.term)
}

/// Wraps a term in the casts of `lang.md` 3.4, when the type it has and the
/// type its place asks for are the same former at arguments that differ.
///
/// Anything but [`Cast::Made`] means the checker tries nothing else and the
/// ordinary type mismatch is the error: the two types are not one former, an
/// argument that differs is a `Type`, a family is not a type by itself, or the
/// prelude has no `cast`.
///
/// # Cost
///
/// Reads both types as a former applied to arguments, forcing each. Then
/// `steps` works out every position before any equation is owed: one
/// [`lus_core::conv::convert`] for each pair of arguments, and for each position
/// that differs one evaluation of the type of its binder, one `depends_later` and
/// one `family`. `depends_later` evaluates and converts the type of every later
/// binder twice, so it is quadratic in the binders of a former when many
/// positions differ. `family` quotes every other argument and the type of the
/// position, and types the family with [`lus_core::check::typing::type_of`] over
/// a copy of every local in scope, so it costs the arguments and the locals once
/// for each position. After that, one [`Ctx::checkpoint`], which clones the
/// scope and the unifier, and for each step one [`Ctx::hole_asked_by`], the
/// search for the equation, which is the dominant cost, three [`Ctx::quote`] of
/// whole types and one call of `cast`. The cost is linear in the positions that
/// differ times the size of the arguments, plus the search for each equation.
///
/// # Invariants
///
/// Owes nothing until every position has a step: a position the walk gives up at
/// leaves the checker as it found it. If an equation cannot be stated over the
/// locals in scope, everything made since the checkpoint is rewound and the
/// answer is [`Cast::Nothing`].
///
/// # Called by
///
/// [`crate::equal_types::settle_in_scope`], [`crate::expr::check_against`].
pub fn try_cast<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    term: TermId,
    found: &Value<'r>,
    expected: &Value<'r>,
    mismatch: &Mismatch<'r>,
) -> Elab<'r, Cast> {
    let (Some(cast), Some(eq)) = (
        ctx.cx().signature().builtins().global(Known::PreludeCast),
        ctx.cx()
            .signature()
            .builtins()
            .type_con(Known::PreludeEqual),
    ) else {
        return Ok(Cast::Nothing);
    };
    let (Some(left), Some(right)) = applied_pair(ctx, found, expected)? else {
        return Ok(Cast::Nothing);
    };
    if left.former != right.former || left.args.len() != right.args.len() {
        return Ok(Cast::Nothing);
    }
    // Every position is worked out before any equation is owed: a hole made
    // for an early position and a later one the checker stops at would leave
    // an equation behind that no `cast` stands over, and refuting it would
    // report a cast that was never made.
    let steps = match steps(ctx, cast, &left, &right)? {
        Ok(steps) if steps.is_empty() => return Ok(Cast::Nothing),
        Ok(steps) => steps,
        Err(stopped) => return Ok(stopped),
    };
    let checkpoint = ctx.checkpoint();
    let mut made = term;
    // The mismatch the casts stand at, written down with the first equation,
    // so that one the checker cannot prove is the ordinary type mismatch again
    // with the equation as a note.
    let mut at = None;
    let mut checkpoint = Some(checkpoint);
    for step in steps {
        let stands_at = match at {
            Some(stands_at) => stands_at,
            None => *at.insert(ctx.add_cast(mismatch)),
        };
        let sides = match &step.cells {
            Some(cells) => vec![cells.list, cells.from, cells.to],
            None => vec![step.ty, step.from, step.to],
        };
        let goal = lus_core::make::type_con_value(ctx.cx(), eq, ctx.cx().region().run(sides));
        // An equation that cannot be stated over the locals in scope has no
        // cast, and the mismatch stands (`lang.md` 3.4).
        let (proof, _) = match ctx.hole_asked_by(&goal, origin, Some(AskedBy::Cast(stands_at))) {
            Ok(made) => made,
            Err(ElabError::Core(CoreError::BadId)) => {
                if let Some(checkpoint) = checkpoint.take() {
                    ctx.rewind(checkpoint);
                }
                return Ok(Cast::Nothing);
            }
            Err(error) => return Err(error),
        };
        if let Some(cells) = &step.cells {
            let along = crate::memory::Along::Cells(proof);
            let place = (CONTENT, &step.to);
            let (over, _) =
                crate::moves::cast_token(ctx, origin, made, &cells.found, place, along)?
                    .ok_or(ElabError::Core(CoreError::Malformed))?;
            made = over;
            continue;
        }
        let ty_term = ctx.quote(&step.ty)?;
        let from_term = ctx.quote(&step.from)?;
        let to_term = ctx.quote(&step.to)?;
        made = cast_call(
            ctx,
            cast,
            [ty_term, from_term, to_term, step.family, made, proof],
            origin,
        );
    }
    Ok(Cast::Made(made))
}

/// The type of the argument of a type former at a place, under the
/// arguments before it. `None` for a type that is no former applied to
/// arguments.
///
/// # Cost
///
/// One [`Ctx::force`] of the type, one copy of the telescope of its former, and
/// one [`Ctx::eval_in`] of the type of the binder at `place`, under the arguments
/// before it. Linear in the binders of the former.
///
/// # Called by
///
/// [`crate::cases::by_case`], `crate::tokens::access_answers`,
/// `crate::tokens::parted_answers`, `crate::tokens::same_argument`,
/// `crate::moves::piece`.
pub fn argument_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    place: usize,
) -> Elab<'r, Option<Value<'r>>> {
    let Some(found) = applied(ctx, ty)? else {
        return Ok(None);
    };
    let binders = binders_of(ctx, found.former)?;
    binder_type(ctx, found.base, &binders, &found.args, place)
}

/// One step of `lang.md` 3.4 along a proof that is in hand: a term of type
/// `found`, a former applied to arguments, as a term of that type with the
/// argument at `place` replaced by `to`, where `proof` proves the two
/// equal. It gives the term and its type. `None` where the checker makes no
/// cast: the prelude has no `cast`, or the family is no type by itself.
///
/// # Cost
///
/// One [`Ctx::force`] of `found`, a copy of the telescope of its former, the
/// evaluation of the type of the binder at `place`, `family` once (which quotes
/// the other arguments and types the family over a copy of every local in scope),
/// and three [`Ctx::quote`] of whole values for the call of `cast`. No search:
/// the proof is in hand. Linear in the arguments of the former and the locals in
/// scope.
///
/// # Called by
///
/// [`crate::moves::cast_token`], `crate::moves::cut`,
/// `crate::moves::open_content`, `crate::cases::cast_to`,
/// `crate::moves::piece_at`.
pub fn cast_along<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    term: TermId,
    found: &Value<'r>,
    (place, to): (usize, &Value<'r>),
    proof: TermId,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let Some(cast) = ctx.cx().signature().builtins().global(Known::PreludeCast) else {
        return Ok(None);
    };
    let Some(left) = applied(ctx, found)? else {
        return Ok(None);
    };
    let binders = binders_of(ctx, left.former)?;
    let Some(ty) = binder_type(ctx, left.base, &binders, &left.args, place)? else {
        return Ok(None);
    };
    let Some(from) = left.args.get(place).cloned() else {
        return Ok(None);
    };
    let here = Around {
        former: left.former,
        args: left.args.clone(),
        place,
    };
    let Some(family) = family(ctx, cast, &[], &here, &binders, &ty)? else {
        return Ok(None);
    };
    let mut args = left.args.clone();
    if let Some(slot) = args.get_mut(place) {
        *slot = *to;
    }
    let made_ty = formed(ctx, left.former, args);
    // A long index is written as the name it has, so the cast costs what
    // it says and not what the index holds (`lang.md` 4.2).
    let ty_term = ctx.quote_named(&ty)?;
    let from_term = ctx.quote_named(&from)?;
    let to_term = ctx.quote_named(to)?;
    let made = cast_call(
        ctx,
        cast,
        [ty_term, from_term, to_term, family, term, proof],
        origin,
    );
    Ok(Some((made, made_ty)))
}

/// `cast(T, from, to, family, value, equal)` of the prelude. The family is a
/// function to a type, which mentions anything of its scope (`lang.md` 2.5).
fn cast_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cast: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> TermId {
    let head = lus_core::make::add_global(ctx.cx_mut(), cast, origin);
    let args = ctx.cx_mut().store_mut().add_terms(&args);
    ctx.add(Term::App(head, args), origin)
}

/// A former applied to arguments.
fn formed<'r>(ctx: &Ctx<'_, 'r>, former: Former, args: Vec<Value<'r>>) -> Value<'r> {
    match former {
        Former::Inductive(id) => {
            lus_core::make::type_con_value(ctx.cx(), id, ctx.cx().region().run(args))
        }
        Former::Declared(id)
            if Some(id) == ctx.cx().signature().builtins().global(Known::PreludeArray) =>
        {
            match <[Value; 2]>::try_from(args) {
                Ok([of, count]) => Value::Array(ctx.cx().region().alloc((of, count))),
                Err(args) => Value::Rigid(
                    Head::Global(
                        id,
                        lus_core::make::levels(ctx.cx(), lus_core::make::Owner::Global(id)),
                    ),
                    Spine::one(Elim::App(ctx.cx().region().run(args))),
                ),
            }
        }
        Former::Declared(id) => Value::Rigid(
            Head::Global(
                id,
                lus_core::make::levels(ctx.cx(), lus_core::make::Owner::Global(id)),
            ),
            Spine::one(Elim::App(ctx.cx().region().run(args))),
        ),
    }
}

/// The place of the content among the arguments of `Access`.
const CONTENT: usize = 2;

/// A term of the type `family(from)` as a term of the type `family(to)`,
/// along a proof that the two are equal (`lang.md` 3.4): a call of `cast`
/// of the prelude, whose family is written here from what `family` gives
/// at a variable. It is the cast of a token along an equation that no one
/// argument of its type former holds: the length of an array stands in the
/// type of its cell and in its address at once. `None` where the prelude
/// has no `cast`.
///
/// # Cost
///
/// Three [`Ctx::quote`] of whole values for the call of `cast`, one local
/// pushed and dropped while `family` writes the body, and one more quote of the
/// body. Linear in the size of the three values and of the body the family
/// gives; the family function is run once.
///
/// # Invariants
///
/// The local it pushes for the body of the family is dropped before it returns,
/// on an error as on success.
///
/// # Called by
///
/// `crate::cases::token_in_case`, `crate::moves::cast_cells`.
pub fn cast_over<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    term: TermId,
    ty: &Value<'r>,
    (from, to): (&Value<'r>, &Value<'r>),
    family: &dyn Fn(&mut Ctx<'_, 'r>, &Value<'r>) -> Elab<'r, Value<'r>>,
    proof: TermId,
) -> Elab<'r, Option<TermId>> {
    let Some(cast) = ctx.cx().signature().builtins().global(Known::PreludeCast) else {
        return Ok(None);
    };
    let ty_term = ctx.quote(ty)?;
    let from_term = ctx.quote(from)?;
    let to_term = ctx.quote(to)?;
    // The body of the family stands under one binder more.
    let here = ctx.locals_len();
    let name = ctx.no_name();
    let level = ctx.push_bound(None, name, *ty, Some(Mark::Erased));
    let body = family(ctx, &Value::var(level)).and_then(|value| ctx.quote(&value));
    ctx.truncate_locals(here);
    let body = body?;
    let (mark, implicit) = family_binder(ctx, cast);
    let telescope = ctx.cx_mut().store_mut().add_telescope(&[Binder::new(
        name,
        ty_term,
        Written::from_mark(mark),
        implicit,
    )]);
    let family = ctx.add(Term::Lam(telescope, body), origin);
    Ok(Some(cast_call(
        ctx,
        cast,
        [ty_term, from_term, to_term, family, term, proof],
        origin,
    )))
}

/// A former that holds the position a step is at, in one of its `Type`
/// arguments: its arguments as the step sees them, and the place of that
/// argument (`lang.md` 3.4).
struct Around<'r> {
    former: Former,
    args: Vec<Value<'r>>,
    place: usize,
}

/// The step of each differing position, left to right, or what makes the
/// checker try nothing else at one of them.
///
/// It owes nothing: no equation is made here, so a position the walk gives up
/// at leaves the checker as it found it.
fn steps<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cast: GlobalId,
    left: &Applied<'r>,
    right: &Applied<'r>,
) -> Elab<'r, Result<Vec<Step<'r>>, Cast>> {
    let mut steps = Vec::new();
    let mut around = Vec::new();
    Ok(steps_under(ctx, cast, left, right, &mut around, &mut steps)?.map(|()| steps))
}

/// The steps of two types that are one former at arguments that differ,
/// which stand in a `Type` argument of each former of `around`, the
/// outermost first.
fn steps_under<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cast: GlobalId,
    left: &Applied<'r>,
    right: &Applied<'r>,
    around: &mut Vec<Around<'r>>,
    steps: &mut Vec<Step<'r>>,
) -> Elab<'r, Result<(), Cast>> {
    let binders = binders_of(ctx, left.former)?;
    if binders.len() != left.args.len() {
        return Ok(Err(Cast::Nothing));
    }
    let differ = differing_positions(ctx, &left.args, &right.args)?;
    // The arguments as each step sees them: the ones before the position are
    // already replaced, the ones after are not yet (`lang.md` 3.4).
    let mut args = left.args.clone();
    for place in differ {
        let Some(ty) = binder_type(ctx, left.base, &binders, &args, place)? else {
            return Ok(Err(Cast::Nothing));
        };
        let (Some(from), Some(to)) = (args.get(place).cloned(), right.args.get(place).cloned())
        else {
            return Ok(Err(Cast::Nothing));
        };
        if matches!(ctx.force(&ty)?, Value::Sort(..)) {
            // Two types that are one former again differ in its arguments,
            // and the steps are at those. Any other differing argument of
            // type `Type` takes no cast (`lang.md` 3.4).
            let inside = match applied_pair(ctx, &from, &to)? {
                (Some(one), Some(two))
                    if one.former == two.former
                        && one.args.len() == two.args.len()
                        && taken_apart(ctx, right.former) =>
                {
                    Some((one, two))
                }
                _ => None,
            };
            let Some((one, two)) = inside else {
                return Ok(Err(Cast::Stops(
                    "the argument that differs is a `Type`, and section 3.4 takes \
                     no cast there"
                        .to_string(),
                )));
            };
            if depends_later(ctx, left.base, &binders, &args, place)? {
                return Ok(Err(Cast::Stops(the_family_is_no_type(
                    ctx, &binders, place,
                ))));
            }
            around.push(Around {
                former: right.former,
                args: args.clone(),
                place,
            });
            let made = steps_under(ctx, cast, &one, &two, around, steps)?;
            around.pop();
            if let Err(stopped) = made {
                return Ok(Err(stopped));
            }
            if let Some(slot) = args.get_mut(place) {
                *slot = to;
            }
            continue;
        }
        if depends_later(ctx, left.base, &binders, &args, place)? {
            return Ok(Err(Cast::Stops(the_family_is_no_type(
                ctx, &binders, place,
            ))));
        }
        let here = Around {
            former: right.former,
            args: args.clone(),
            place,
        };
        let Some(family) = family(ctx, cast, around, &here, &binders, &ty)? else {
            return Ok(Err(Cast::Stops(the_family_is_no_type(
                ctx, &binders, place,
            ))));
        };
        let access = ctx.cx().signature().builtins().global(Known::MemoryAccess);
        let cells = match right.former {
            Former::Declared(id) if Some(id) == access && place == CONTENT && around.is_empty() => {
                crate::memory::cells_of_contents(ctx, &ty, &from, &to)?.map(|(list, from, to)| {
                    Cells {
                        list,
                        from,
                        to,
                        found: formed(ctx, right.former, args.clone()),
                    }
                })
            }
            _ => None,
        };
        if let Some(slot) = args.get_mut(place) {
            *slot = to;
        }
        steps.push(Step {
            ty,
            from,
            to,
            family,
            cells,
        });
    }
    Ok(Ok(()))
}

/// Whether two types of this former are the same type only at the same
/// arguments: a `type`, `Pointer` and `Array` (`lang.md` 3.4). Under one of
/// these a `Type` argument that differs is read argument by argument.
fn taken_apart<'r>(ctx: &Ctx<'_, 'r>, former: Former) -> bool {
    let builtins = ctx.cx().signature().builtins();
    match former {
        Former::Inductive(_) => true,
        Former::Declared(id) => {
            builtins.global(Known::MemoryPointer) == Some(id)
                || builtins.global(Known::PreludeArray) == Some(id)
        }
    }
}

/// Why the checker tries nothing else at a position: the family of 3.4 is no
/// type by itself, so the program writes the `cast` and its `Family`.
fn the_family_is_no_type<'r>(ctx: &Ctx<'_, 'r>, binders: &[Binder], place: usize) -> String {
    let name = binders
        .get(place)
        .map(|binder| ctx.text_of(binder.name))
        .unwrap_or_else(|| "_".to_string());
    format!(
        "the family of section 3.4 for `{name}` is no type by itself, because \
         the type of a later argument mentions it: write the `cast` and its \
         `Family`"
    )
}

/// Whether the two types are the same former applied to arguments, which is
/// what 3.4 needs before it looks at anything else. A type that holds an
/// unknown is not fixed yet, and the answer says so.
///
/// # Cost
///
/// Two [`Ctx::force`] of the types and a comparison of their formers: no walk of
/// the arguments.
///
/// # Called by
///
/// [`crate::expr::check_against`], [`crate::expr::check_result`].
pub fn same_former<'r>(
    ctx: &mut Ctx<'_, 'r>,
    found: &Value<'r>,
    expected: &Value<'r>,
) -> Elab<'r, bool> {
    let (Some(left), Some(right)) = applied_pair(ctx, found, expected)? else {
        return Ok(false);
    };
    Ok(left.former == right.former && left.args.len() == right.args.len())
}

/// Whether a type holds no unsolved unknown, which is what "fully known" of
/// `lang.md` 3.4 means.
///
/// # Cost
///
/// One walk of the whole type for unsolved unknowns, with
/// [`crate::unify::mentioned_metas`], which reads the term that `quote` would
/// write without writing it. It walks the type on every call; callers ask it of
/// both types of each cast, each time a cast waits.
///
/// # Called by
///
/// [`crate::equal_types::settle_in_scope`], [`crate::expr::check_against`],
/// [`crate::hypotheses::ScopeRead::of`], `crate::tokens::access_answers`,
/// `crate::tokens::same_argument`.
pub fn is_known<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let depth = ctx.depth();
    let (cx, _) = ctx.core_mut();
    Ok(crate::unify::mentioned_metas(cx, depth, ty)?.is_empty())
}

/// A type read as a former applied to its arguments, or `None` when it is
/// neither a `type`, a declared former, nor a stuck call of one. A tuple type
/// and a function type are compared as they are (`lang.md` 3.4).
fn applied<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Applied<'r>>> {
    let found = applied_forced(ctx, ty)?;
    if found.is_some() {
        return Ok(found);
    }
    // A call of a defined former whose body is stuck, on a `match` of an
    // argument: the call is the former at its arguments (`lang.md` 3.4).
    if let Value::Unfold(lus_core::value::UnfoldHead::Global(id, levels), spine, _) = ty
        && ends_in_a_type(ctx, *id)
        && let [Elim::App(args)] = spine.as_slice()
    {
        return Ok(Some(Applied {
            former: Former::Declared(*id),
            args: args.to_vec(),
            base: base_of(ctx, Former::Declared(*id), *levels),
        }));
    }
    Ok(None)
}

/// Two types read as formers at their arguments, to be compared: where both
/// are calls of one defined former, as they are, so that a call whose body
/// is stuck on one side and computes on the other is still that former at
/// its arguments (`lang.md` 3.4); otherwise each as [`applied`] reads it.
fn applied_pair<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &Value<'r>,
    other: &Value<'r>,
) -> Elab<'r, (Option<Applied<'r>>, Option<Applied<'r>>)> {
    let glued = |ty: &Value<'r>| match ty {
        Value::Unfold(lus_core::value::UnfoldHead::Global(id, levels), spine, _) => {
            match spine.as_slice() {
                [Elim::App(args)] => Some((*id, args.to_vec(), *levels)),
                _ => None,
            }
        }
        _ => None,
    };
    if let (Some((a, left, mine)), Some((b, right, theirs))) = (glued(one), glued(other))
        && a == b
        && ends_in_a_type(ctx, a)
    {
        let former = Former::Declared(a);
        return Ok((
            Some(Applied {
                former,
                args: left,
                base: base_of(ctx, former, mine),
            }),
            Some(Applied {
                former,
                args: right,
                base: base_of(ctx, former, theirs),
            }),
        ));
    }
    Ok((applied(ctx, one)?, applied(ctx, other)?))
}

/// [`applied`] of the type forced.
fn applied_forced<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Applied<'r>>> {
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, args, levels) => Some(Applied {
            former: Former::Inductive(id),
            args: args.to_vec(),
            base: base_of(ctx, Former::Inductive(id), levels),
        }),
        // A global is a former when its type ends in `Type`: an `axiom`, an
        // `external`, a definition of a function type to `Type`, or a forward
        // declaration of one. A global whose type ends in anything else gives
        // back a value, so a difference found in a call of it is a difference
        // of that value and not of a type former.
        Value::Rigid(Head::Global(id, levels), spine) if ends_in_a_type(ctx, id) => {
            match spine.as_slice() {
                [] => Some(Applied {
                    former: Former::Declared(id),
                    args: Vec::new(),
                    base: base_of(ctx, Former::Declared(id), levels),
                }),
                [Elim::App(args)] => Some(Applied {
                    former: Former::Declared(id),
                    args: args.to_vec(),
                    base: base_of(ctx, Former::Declared(id), levels),
                }),
                _ => None,
            }
        }
        // `Array(T, n)` is the former of the prelude at its two arguments.
        Value::Array(of) => ctx
            .cx()
            .signature()
            .builtins()
            .global(Known::PreludeArray)
            .map(|id| Applied {
                former: Former::Declared(id),
                args: vec![of.0, of.1],
                // An array as a value names no instance of `Array`.
                base: Env::empty(),
            }),
        _ => None,
    })
}

/// Whether the type of a global ends in `Type`, which is what makes it a type
/// former (`lang.md` 3.4). A forward declaration and the definition that fills
/// it are one global, and both read the same here.
fn ends_in_a_type<'r>(ctx: &Ctx<'_, 'r>, id: GlobalId) -> bool {
    let store = ctx.cx().store();
    let Some(decl) = ctx.cx().signature().global(id) else {
        return false;
    };
    let result = match store.term(decl.ty) {
        Some(Term::Pi(_, result, _)) => result,
        _ => decl.ty,
    };
    matches!(store.term(result), Some(Term::Sort(..)))
}

/// The binders a former takes, in order: the parameters and then the indices
/// of a `type`, or the telescope of a declared former. Their types stand under
/// the binders before them.
fn binders_of<'r>(ctx: &Ctx<'_, 'r>, former: Former) -> Elab<'r, Vec<Binder>> {
    let store = ctx.cx().store();
    Ok(match former {
        Former::Inductive(id) => {
            let Some(decl) = ctx.cx().signature().type_con(id) else {
                return Err(CoreError::BadId.into());
            };
            let mut binders = store.telescope(decl.own_params).unwrap_or(&[]).to_vec();
            binders.extend_from_slice(store.telescope(decl.own_indices).unwrap_or(&[]));
            binders
        }
        Former::Declared(id) => {
            let Some(decl) = ctx.cx().signature().global(id) else {
                return Err(CoreError::BadId.into());
            };
            match store.term(decl.ty) {
                Some(Term::Pi(telescope, _, _)) => {
                    store.telescope(telescope).unwrap_or(&[]).to_vec()
                }
                _ => Vec::new(),
            }
        }
    })
}

/// The positions where the two argument lists are not convertible, left to
/// right. Conversion solves nothing here: 3.4 runs where unification already
/// failed, and a solution found now would be one the equation did not make.
fn differing_positions<'r>(
    ctx: &mut Ctx<'_, 'r>,
    left: &[Value<'r>],
    right: &[Value<'r>],
) -> Elab<'r, Vec<usize>> {
    let at = ConvAt {
        depth: ctx.depth(),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let mut found = Vec::new();
    for place in 0..left.len() {
        let (Some(one), Some(two)) = (left.get(place).cloned(), right.get(place).cloned()) else {
            continue;
        };
        let (cx, levels) = ctx.core_mut();
        if !convert(cx, levels, at, &one, &two, &mut NoSolving)?.is_equal() {
            found.push(place);
        }
    }
    Ok(found)
}

/// The type of the binder at a place, under the arguments before it.
fn binder_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    base: Env<'r>,
    binders: &[Binder],
    args: &[Value<'r>],
    place: usize,
) -> Elab<'r, Option<Value<'r>>> {
    let Some(binder) = binders.get(place) else {
        return Ok(None);
    };
    // A former is closed, so its binders stand on nothing but each other.
    let env = base.extend(
        ctx.cx().region(),
        args.get(..place).unwrap_or_default().iter().cloned(),
    );
    Ok(Some(ctx.eval_in(&env, binder.ty)?))
}

/// Whether the type of a later binder depends on this one.
///
/// The family of `lang.md` 3.4 replaces the argument at this place and keeps
/// the ones after it, so a later type that mentions this place makes the family
/// no type at all, and the checker tries nothing else.
///
/// It is read by putting two variables of its own at the place and comparing:
/// a later type that is the same under both mentions neither.
fn depends_later<'r>(
    ctx: &mut Ctx<'_, 'r>,
    base: Env<'r>,
    binders: &[Binder],
    args: &[Value<'r>],
    place: usize,
) -> Elab<'r, bool> {
    let depth = ctx.depth();
    let one = Value::var(depth);
    let two = Value::var(Lvl(depth.0.saturating_add(1)));
    let at = ConvAt {
        depth: Lvl(depth.0.saturating_add(2)),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    for later in place.saturating_add(1)..binders.len() {
        let Some(binder) = binders.get(later) else {
            continue;
        };
        let before = args.get(..later).unwrap_or_default();
        let mut with_one: Vec<Value> = before.to_vec();
        let mut with_two: Vec<Value> = before.to_vec();
        if let (Some(a), Some(b)) = (with_one.get_mut(place), with_two.get_mut(place)) {
            *a = one;
            *b = two;
        }
        let first = ctx.eval_in(&base.extend(ctx.cx().region(), with_one), binder.ty)?;
        let second = ctx.eval_in(&base.extend(ctx.cx().region(), with_two), binder.ty)?;
        let (cx, levels) = ctx.core_mut();
        if !convert(cx, levels, at, &first, &second, &mut NoSolving)?.is_equal() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The family of one step: `function (x) { F(b1, .., x, .., an); }`, with the
/// arguments as this step holds them and `x` at the place
/// (`lang.md` 3.4). Where the step is inside a `Type` argument of other
/// formers, each of `around` is written around it, the outermost first:
/// `function (x) { Pointer(Array(T, x)); }`.
///
/// The body stands under one binder more than the context, so every argument is
/// written out again at that depth.
fn family<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cast: GlobalId,
    around: &[Around<'r>],
    here: &Around<'r>,
    binders: &[Binder],
    ty: &Value<'r>,
) -> Elab<'r, Option<TermId>> {
    let origin = Origin::CHECKER;
    let under = Lvl(ctx.depth().0.saturating_add(1));
    let mut body = ctx.add(Term::Var(Ix(0)), origin);
    // From the former that holds the position out to the type of the value.
    for level in std::iter::once(here).chain(around.iter().rev()) {
        let mut written = Vec::with_capacity(level.args.len());
        for (step, value) in level.args.iter().enumerate() {
            if step == level.place {
                written.push(body);
                continue;
            }
            let value = *value;
            written.push(quote(ctx.cx_mut(), under, &value, QuoteMode::Folded)?);
        }
        // `Array(T, n)` is a form of the core, as `formed` makes its value,
        // and no call of the extern of the prelude: the two would not
        // convert (`lang.md` 2.10).
        let array = ctx.cx().signature().builtins().global(Known::PreludeArray);
        if let (Former::Declared(id), [elem, len]) = (level.former, written.as_slice())
            && Some(id) == array
        {
            body = ctx.add(Term::Array(*elem, *len), origin);
            continue;
        }
        let head = match level.former {
            Former::Inductive(id) => ctx.add_mention(lus_core::make::Head::Former(id), origin),
            Former::Declared(id) => ctx.add_mention(lus_core::make::Head::Global(id), origin),
        };
        let range = ctx.cx_mut().store_mut().add_terms(&written);
        body = ctx.add(Term::App(head, range), origin);
    }
    let place = here.place;
    let binder_ty = ctx.quote(ty)?;
    // The name is the one the former gave the position, so that a dump reads
    // as the source does; the mark and the implicitness are read off `cast`
    // itself, so that the family it is given is the function type it declares.
    let name = binders
        .get(place)
        .map(|binder| binder.name)
        .unwrap_or_else(|| ctx.no_name());
    let (mark, implicit) = family_binder(ctx, cast);
    let telescope = ctx.cx_mut().store_mut().add_telescope(&[Binder::new(
        name,
        binder_ty,
        Written::from_mark(mark),
        implicit,
    )]);
    let made = ctx.add(Term::Lam(telescope, body), origin);
    // `cast` wants a family that is a type by itself: `function (x: Ti) ->
    // Type` (`lang.md` 3.4). So the body has to be a type under the binder,
    // which is what the core is asked here; a body it cannot read the type of,
    // or one whose type is not a `Type`, is no family, and then the checker
    // tries nothing else.
    let mut locals = ctx.scope_locals();
    locals.push_bound(*ty);
    let (cx, levels) = ctx.core_mut();
    let Ok(sort) = type_of(cx, levels, &mut locals, body) else {
        return Ok(None);
    };
    if !matches!(sort, Value::Sort(..)) {
        return Ok(None);
    }
    Ok(Some(made))
}

/// The mark and the implicitness of the binder of the family, read off the
/// `Family` parameter of `cast`. A family that does not match what `cast`
/// declares would be a term the core reads differently from the call.
fn family_binder<'r>(ctx: &Ctx<'_, 'r>, cast: GlobalId) -> (Mark, bool) {
    let fallback = (Mark::Many, false);
    let store = ctx.cx().store();
    let Some(decl) = ctx.cx().signature().global(cast) else {
        return fallback;
    };
    let Some(Term::Pi(telescope, _, _)) = store.term(decl.ty) else {
        return fallback;
    };
    // `cast(T, from, to, Family, value, equal)` of the prelude: the family is the
    // fourth parameter, and it is a function of one argument.
    let Some(shape) = store.telescope(telescope).and_then(|list| list.get(3)) else {
        return fallback;
    };
    let Some(Term::Pi(inner, _, _)) = store.term(shape.ty) else {
        return fallback;
    };
    match store.telescope(inner).and_then(|list| list.first()) {
        Some(binder) => (binder.mark_shim(), binder.is_implicit()),
        None => fallback,
    }
}
