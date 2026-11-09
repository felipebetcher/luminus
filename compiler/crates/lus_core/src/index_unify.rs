//! Index unification (`lang.md` 2.6): whether a constructor fits
//! the indices of a scrutinee's type, and what the branch learns when it does.
//!
//! It lives in the core because more than the elaborator asks the question:
//! rule 5 of `lang.md` 1.3, `NoSize`, and a future independent kernel that
//! re-checks the core all ask it of the same values. So it knows nothing of
//! `lus_elab`: it takes the context, the level graph, the depth the values
//! stand at, and a list of equations.
//!
//! The equations are taken left to right, each forced first, and each rule
//! answers one of three things. `Yes` leaves the definitions it made in force:
//! the caller elaborates the branch under them and pops them afterwards.
//! `No` and `Open` pop what they pushed before they return, so a failed
//! attempt leaves the stack as it found it.
//!
//! **A variable here** is a `Rigid(Var(l))` with an empty spine. `force` has
//! already replaced every variable that has a local definition, so what is
//! left is a variable nothing has defined, which is what the rule of 2.6
//! means.

use std::collections::VecDeque;

use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at, decided_goal};
use crate::count;
use crate::eval::{
    Cx, Unfolding, close_body, eval_at, force_at, force_at_with, force_keeping_lengths_with,
    open_telescope,
};
use crate::level::LevelGraph;
use crate::nat::{self, BigUint};
use crate::value::{Closure, Elim, Env, FormValue, Head, Spine, UnfoldHead, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{CtorId, Ix, Lvl, Origin, TypeConId};
use lus_term::library::Known;

/// What index unification says about one constructor.
#[derive(Clone, Debug)]
pub enum Indices<'r> {
    /// Every equation held. The definitions it made are in force, in the
    /// order it made them, and the caller pops them when the branch ends.
    Yes(Vec<(Lvl, Value<'r>)>),
    /// An equation cannot hold, so the constructor has no branch. The two
    /// values are the ones that clash, which LUS2003 shows.
    No {
        /// The left side of the equation that failed.
        left: Value<'r>,
        /// Its right side.
        right: Value<'r>,
    },
    /// No rule of `lang.md` 2.6 fits, so the answer is neither yes nor no.
    /// The two values are the equation that stops the unification, which the
    /// branch keeps as a hypothesis.
    Open {
        /// The left side of the equation that no rule fits.
        left: Value<'r>,
        /// Its right side.
        right: Value<'r>,
    },
}

/// One equation of indices: its two sides, and their type when the caller
/// knows it.
#[derive(Clone, Copy, Debug)]
pub struct Equation<'r> {
    /// The left side.
    pub left: Value<'r>,
    /// The right side.
    pub right: Value<'r>,
    /// The type of the two sides, read on the scrutinee's side. With it an
    /// equation of a type that has one value is dropped before any other
    /// rule reads it (`lang.md` 2.6), and so are the equations of the fields
    /// it splits into. `None` reads the two sides alone.
    pub ty: Option<Value<'r>>,
}

impl<'r> Equation<'r> {
    /// An equation whose type the caller does not know.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn untyped(left: Value<'r>, right: Value<'r>) -> Equation<'r> {
        Equation {
            left,
            right,
            ty: None,
        }
    }
}

/// Whether a type has one value, so that an equation between two of its
/// values says nothing (`lang.md` 1.5, 2.6): a claim, a token, a `type` of
/// one constructor with no field, or a tuple of those. `depth` is where the
/// type stands; a local is read at the type the context gives it.
///
/// # Cost
///
/// One [`crate::class::all_there_is`] of the type.
///
/// # Mirrors
///
/// `lus_kernel::claims::all_one` checks this again: the step of index
/// unification that drops such an equation.
///
/// # Called by
///
/// [`unify_indices_at`].
pub fn says_nothing<'r>(cx: &Cx<'r>, depth: Lvl, ty: &Value<'r>) -> Result<bool, CoreError> {
    let lookup = |level: Lvl| cx.local_type(level);
    crate::class::all_there_is(cx, crate::class::Locals::Lookup(depth, &lookup), ty)
}

/// The type of each index of `type_con` at these parameters and indices,
/// each read at the indices before it, as its telescope puts it.
///
/// # Cost
///
/// One evaluation of the type of each index.
///
/// # Called by
///
/// `crate::check::nosize::results_unify`, `lus_backend::lower::erase::fits`.
pub fn index_types<'r>(
    cx: &Cx<'r>,
    (type_con, levels): (TypeConId, crate::value::Levels<'r>),
    params: &[Value<'r>],
    indices: &[Value<'r>],
    rec: u32,
) -> Result<Vec<Value<'r>>, CoreError> {
    // The indices at the levels of the mention (`lang.md` 1.4).
    let read = crate::eval::read_former(cx, type_con, levels)?;
    let binders = cx
        .store()
        .telescope(read.indices)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = read.env.extend(cx.region(), params.iter().copied());
    let mut types = Vec::with_capacity(binders.len());
    for (binder, index) in binders.iter().zip(indices) {
        types.push(eval_at(cx, &env, binder.ty, rec)?);
        env = env.push(cx.region(), *index);
    }
    Ok(types)
}

/// Whether the equations hold, where `depth` says the values stand.
///
/// `origin` is the use that asked; it goes on the level edges that comparing
/// two sorts records. The definitions of a `Yes` are pushed on `cx` as they
/// are found, so an equation sees what the ones before it settled.
///
/// # Cost
///
/// Calls [`unify_indices_at`] once, with the depth count at zero.
///
/// # Called by
///
/// `lus_elab::matching::unify_in`.
pub fn unify_indices<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    origin: Origin,
    equations: &[Equation<'r>],
) -> Result<Indices<'r>, CoreError> {
    unify_indices_at(cx, levels, depth, origin, equations, 0)
}

/// The same, counting from a depth a caller already reached.
///
/// # Cost
///
/// Clones the equations into a queue, then takes each equation in turn. For each
/// one it forces both sides twice, once as written and once unfolded, and runs a
/// full conversion of the two sides with [`convert_at`]. When they differ and one
/// is a variable, it walks the other side whole with [`occurs`], and may walk it
/// again to read it as written. Fields of a constructor pair join the queue, so a
/// nest of constructors costs one equation for each field of it. The walk is
/// bounded by [`MAX_DEPTH`] steps; past that it is `TooDeep`. So the cost is the
/// size of the values in the equations, a few times over, plus the conversions;
/// it reads each value whole, not only its head.
///
/// # Invariants
///
/// On `No`, `Open` or an error it pops every definition it pushed on `cx`, so the
/// stack stands as it did. On `Yes` it leaves them in force, in the order made,
/// and the caller pops them.
///
/// # Mirrors
///
/// `lus_kernel::matching::unify` checks this again: index unification by the
/// six rules (`lang.md` 2.6).
///
/// # Called by
///
/// [`unify_indices`], `crate::check::typing::ctor_branch`,
/// `crate::check::nosize::results_unify`.
pub fn unify_indices_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    origin: Origin,
    equations: &[Equation<'r>],
    rec: u32,
) -> Result<Indices<'r>, CoreError> {
    let before = cx.def_count();
    let mut made: Vec<(Lvl, Value)> = Vec::new();
    let mut queue: VecDeque<Equation> = equations.iter().copied().collect();
    // The queue only ever grows by the fields of one constructor pair, and a
    // pair of values is finite, so this ends. The count is the same bound the
    // rest of the crate uses.
    let mut steps = rec;
    while let Some(equation) = queue.pop_front() {
        let Equation { left, right, .. } = equation;
        if steps >= MAX_DEPTH {
            cx.truncate_defs(before);
            return Err(CoreError::TooDeep);
        }
        steps = steps.saturating_add(1);
        // An error leaves the stack as it found it, as `No` and `Open` do:
        // the caller goes on to report something else and nothing of this
        // attempt may still be in force.
        let step = match one(cx, levels, depth, origin, &equation, rec) {
            Ok(step) => step,
            Err(error) => {
                cx.truncate_defs(before);
                return Err(error);
            }
        };
        match step {
            Step::Drop => {}
            Step::Define(level, value) => {
                cx.push_def(level, value);
                made.push((level, value));
            }
            Step::Fields(pairs) => {
                // The fields go where their equation was, so the whole list
                // stays in the order of `lang.md` 2.6: left to right.
                for pair in pairs.into_iter().rev() {
                    queue.push_front(pair);
                }
            }
            // The two values are the equation AS IT STOOD, before `force`
            // looked through anything: an error shows what the program wrote,
            // `zero = natural_sum(a, b)` and not the `match` that `natural_sum` unfolds to.
            Step::No => {
                cx.truncate_defs(before);
                return Ok(Indices::No { left, right });
            }
            Step::Open => {
                cx.truncate_defs(before);
                return Ok(Indices::Open { left, right });
            }
        }
    }
    Ok(Indices::Yes(made))
}

/// What one equation does to the list. `No` and `Open` carry nothing: the
/// caller has the two values as the queue held them.
enum Step<'r> {
    /// The two sides are already equal: the K rule of `lang.md` 2.6.
    Drop,
    /// A variable takes a definition, at once, so the equations after it see
    /// it.
    Define(Lvl, Value<'r>),
    /// Two applications of one constructor: one equation for each field, the
    /// parameters left out, each typed when the two applications were.
    Fields(Vec<Equation<'r>>),
    /// The equation cannot hold.
    No,
    /// No rule fits.
    Open,
}

/// One equation, with both sides forced first.
fn one<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    origin: Origin,
    equation: &Equation<'r>,
    rec: u32,
) -> Result<Step<'r>, CoreError> {
    // Two values of a type that has one value are that value, whatever is
    // written: such an equation never fails, and one no variable is solved
    // by is dropped. Read by its sides alone it could clash two proofs of
    // one claim (`lang.md` 1.5, 2.6).
    let one_value = match &equation.ty {
        Some(ty) => says_nothing(cx, depth, ty)?,
        None => false,
    };
    let step = by_sides(cx, levels, depth, origin, equation, rec)?;
    Ok(match step {
        Step::No | Step::Open if one_value => Step::Drop,
        step => step,
    })
}

/// [`one`] by the sides of the equation alone: the rules but the one of a
/// type that has one value.
fn by_sides<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    origin: Origin,
    equation: &Equation<'r>,
    rec: u32,
) -> Result<Step<'r>, CoreError> {
    let (left, right) = (&equation.left, &equation.right);
    // Each side as it was written: a call that does not compute is the
    // value a variable is defined as, and not the `match` it unfolds to.
    let left_written = force_keeping_lengths_with(cx, *left, rec, Unfolding::No)?;
    let right_written = force_keeping_lengths_with(cx, *right, rec, Unfolding::No)?;
    let left = force_at(cx, left_written, rec)?;
    let right = force_at(cx, right_written, rec)?;
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin,
    };
    // Both sides convertible: dropped. `NoSolving` means no metavariable is
    // touched here; an equation that meets one is `Stuck`, which falls
    // through to the rules below and ends as `Open`.
    if convert_at(cx, levels, at, &left, &right, &mut NoSolving, rec)?.is_equal() {
        return Ok(Step::Drop);
    }
    if let Some(level) = variable(&left) {
        return against_variable(cx, level, (&right, &right_written), depth, rec);
    }
    if let Some(level) = variable(&right) {
        return against_variable(cx, level, (&left, &left_written), depth, rec);
    }
    constructors(cx, &left, &right, equation.ty.is_some(), rec)
}

/// The level of a variable, or `None` when the value is something else. A
/// variable that has a local definition is not one: `force` replaced it
/// already.
fn variable<'r>(value: &Value<'r>) -> Option<Lvl> {
    match value {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(*level),
        _ => None,
    }
}

/// A variable against a value: a definition, or `No` when the value has the
/// variable under a constructor, or `Open` when it is somewhere no rule reads.
///
/// The value comes computed and as it was written. The definition is the
/// written one, so that a call that does not compute stays the call
/// (`lang.md` 3.2), unless what it wrote mentions the variable where what it
/// computes to does not.
fn against_variable<'r>(
    cx: &Cx<'r>,
    level: Lvl,
    (other, written): (&Value<'r>, &Value<'r>),
    depth: Lvl,
    rec: u32,
) -> Result<Step<'r>, CoreError> {
    // Two variables: the one bound later takes the definition, so that what a
    // branch learns is written in terms of what was in scope before it.
    if let Some(theirs) = variable(other) {
        return Ok(if level.0 >= theirs.0 {
            Step::Define(level, *other)
        } else {
            Step::Define(theirs, Value::var(level))
        });
    }
    match occurs(cx, level, depth, other, true, rec)? {
        Occurs::Absent => {
            let kept = match written {
                Value::Unfold(UnfoldHead::Global(..), ..)
                    if written_without(cx, level, written, rec)? =>
                {
                    written
                }
                // A list given for an array keeps the proof of its length,
                // which the types that name the variable name too (`lang.md`
                // 2.10).
                Value::Rigid(Head::Form(form), spine)
                    if spine.is_empty()
                        && let FormValue::Sized(_, proof) = &**form
                        && occurs(cx, level, depth, proof, false, rec)? == Occurs::Absent =>
                {
                    written
                }
                _ => other,
            };
            Ok(Step::Define(level, *kept))
        }
        Occurs::UnderCtor => Ok(Step::No),
        Occurs::Elsewhere => Ok(Step::Open),
    }
}

/// Whether a value, read as it was written, names `level` nowhere: a call of
/// a definition is read by its arguments and never unfolded. Only variables,
/// calls, constructors, type formers and literals are read. Anything else
/// counts as naming it, which keeps the computed value as the definition.
fn written_without<'r>(
    cx: &Cx<'r>,
    level: Lvl,
    value: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let all = |values: &[Value<'r>]| -> Result<bool, CoreError> {
        for value in values {
            if !written_without(cx, level, value, next)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    let spine_without = |spine: &Spine<'r>| -> Result<bool, CoreError> {
        for elim in spine {
            let clear = match elim {
                Elim::App(args) | Elim::Scope(args) => all(args)?,
                Elim::Proj(_, _) => true,
                Elim::Match(..) => false,
            };
            if !clear {
                return Ok(false);
            }
        }
        Ok(true)
    };
    match force_at_with(cx, *value, next, Unfolding::No)? {
        Value::Rigid(Head::Var(found), spine) => Ok(found != level && spine_without(&spine)?),
        Value::Rigid(Head::Global(..), spine) | Value::Unfold(UnfoldHead::Global(..), spine, _) => {
            spine_without(&spine)
        }
        Value::Ctor(_, held, ..) | Value::TypeCon(_, held, ..) => all(&held),
        Value::Nat(_) | Value::Integer(..) | Value::Str(_) => Ok(true),
        _ => Ok(false),
    }
}

/// Two values that are neither convertible nor a variable: the rule for
/// constructors, and `Open` for anything else.
fn constructors<'r>(
    cx: &Cx<'r>,
    left: &Value<'r>,
    right: &Value<'r>,
    typed: bool,
    rec: u32,
) -> Result<Step<'r>, CoreError> {
    // Two closed numbers are compared as numbers, in one step. Peeling them
    // one `successor` at a time would count `20000` against `10001` down until the
    // depth ran out.
    if let (Value::Nat(one), Value::Nat(other)) = (left, right) {
        return Ok(if one == other { Step::Drop } else { Step::No });
    }
    let Some(one) = as_constructor(cx, left) else {
        return Ok(Step::Open);
    };
    let Some(other) = as_constructor(cx, right) else {
        return Ok(Step::Open);
    };
    if one.ctor != other.ctor {
        return Ok(Step::No);
    }
    // Two classes that are equal have related values, not equal ones: the
    // equation stays (`lang.md` 1.5).
    if crate::quotient::is_class(cx.signature(), one.ctor) {
        return Ok(Step::Open);
    }
    // The same constructor holds the same number of fields, so this cannot
    // differ; a declaration the checker never made could, and `Open` is the
    // answer that rules nothing out.
    if one.fields.len() != other.fields.len() {
        return Ok(Step::Open);
    }
    let types = match typed {
        true => field_types(cx, left, &one, rec)?,
        false => None,
    };
    let mut types = types.map(Vec::into_iter);
    Ok(Step::Fields(
        one.fields
            .into_iter()
            .zip(other.fields)
            .map(|(left, right)| Equation {
                left,
                right,
                ty: types.as_mut().and_then(Iterator::next),
            })
            .collect(),
    ))
}

/// The type of each field of the constructor application `value`, read at
/// its parameters and the fields before it; `None` where the parameters
/// cannot be read off it. The two sides of an equation of one type have one
/// constructor and the same parameters, so the left side types both.
fn field_types<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    applied: &Applied<'r>,
    rec: u32,
) -> Result<Option<Vec<Value<'r>>>, CoreError> {
    let decl = cx.signature().ctor(applied.ctor).ok_or(CoreError::BadId)?;
    let owner = cx
        .signature()
        .type_con(decl.type_con)
        .ok_or(CoreError::BadId)?;
    let params = cx.store().telescope_len(owner.own_params) as usize;
    let (given, levels): (Vec<Value<'r>>, crate::value::Levels<'r>) = match value {
        Value::Ctor(_, args, levels) => (args.iter().take(params).copied().collect(), *levels),
        // A closed number is `zero` or `successor`, whose type has no
        // parameter.
        _ => (Vec::new(), crate::value::Levels::empty()),
    };
    if given.len() != params {
        return Ok(None);
    }
    // The fields at the levels of the mention (`lang.md` 1.4).
    let read = crate::eval::read_ctor(cx, applied.ctor, levels)?;
    let binders = cx
        .store()
        .telescope(read.fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = read.env.extend(cx.region(), given);
    let mut types = Vec::with_capacity(binders.len());
    for (binder, field) in binders.iter().zip(&applied.fields) {
        types.push(eval_at(cx, &env, binder.ty, rec)?);
        env = env.push(cx.region(), *field);
    }
    Ok(Some(types))
}

/// A constructor application: which constructor, and its fields with the
/// parameters of its type left out.
///
/// # Invariants
///
/// `fields` leaves out the parameters of the type of `ctor` and holds exactly
/// its fields, in order.
///
/// # Called by
///
/// [`as_constructor`].
pub(crate) struct Applied<'r> {
    /// The constructor.
    pub(crate) ctor: CtorId,
    /// Its fields, with the parameters of its type left out.
    pub(crate) fields: Vec<Value<'r>>,
}

/// The constructor a value is, if it is one. A closed number counts as `zero`
/// or as `successor` of the number before it (`lang.md` 2.11), which needs the two
/// builtins; with neither set no number is a constructor here.
///
/// A value that does not hold every parameter and every field is no
/// constructor to these rules: `None` here means the caller answers `Open`,
/// which rules nothing out. A value that holds more is a term that cannot be.
///
/// # Cost
///
/// Constant time for a constructor: two lookups in the signature and the store,
/// and a clone of its fields. For a closed number, one [`crate::nat::pred`],
/// which is linear in the digits, and one number cloned.
///
/// # Called by
///
/// `crate::class::Walk::may_unify`, `crate::class::Walk::equal`,
/// `crate::check::nosize::Matcher::pattern`.
pub(crate) fn as_constructor<'r>(cx: &Cx<'r>, value: &Value<'r>) -> Option<Applied<'r>> {
    match value {
        Value::Ctor(ctor, args, ..) => {
            let decl = cx.signature().ctor(*ctor)?;
            let owner = cx.signature().type_con(decl.type_con)?;
            let params = cx.store().telescope_len(owner.own_params);
            let fields = cx.store().telescope_len(decl.own_fields);
            if count(args.len()) != params.saturating_add(fields) {
                return None;
            }
            Some(Applied {
                ctor: *ctor,
                fields: args.iter().skip(params as usize).cloned().collect(),
            })
        }
        Value::Nat(number) => nat_constructor(cx, number),
        _ => None,
    }
}

/// `zero` or `successor(n - 1)` for a closed number.
fn nat_constructor<'r>(cx: &Cx<'r>, number: &BigUint) -> Option<Applied<'r>> {
    let builtins = cx.signature().builtins();
    match nat::pred(number) {
        None => Some(Applied {
            ctor: builtins.ctor(Known::PreludeNaturalZero)?,
            fields: Vec::new(),
        }),
        Some(before) => Some(Applied {
            ctor: builtins.ctor(Known::PreludeNaturalSuccessor)?,
            fields: vec![Value::Nat(cx.region().nat(before))],
        }),
    }
}

// ---- the occurs test on values ----------------------------------------------

/// Where a variable stands inside a value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Occurs {
    /// It is not in the value at all.
    Absent,
    /// It is under a constructor, so `variable = value` cannot hold: no term
    /// is a proper part of itself.
    UnderCtor,
    /// It is somewhere the rules of 2.6 cannot read through: under a stuck
    /// call, under a binder, inside a type former, or beside an unsolved
    /// metavariable. The answer is then neither yes nor no.
    Elsewhere,
}

impl Occurs {
    /// The answer for a value made of several parts. `UnderCtor` wins: one
    /// occurrence under a constructor already rules the equation out,
    /// whatever the other parts say.
    fn and(self, other: Occurs) -> Occurs {
        match (self, other) {
            (Occurs::UnderCtor, _) | (_, Occurs::UnderCtor) => Occurs::UnderCtor,
            (Occurs::Elsewhere, _) | (_, Occurs::Elsewhere) => Occurs::Elsewhere,
            _ => Occurs::Absent,
        }
    }
}

/// Where `level` stands inside `value`.
///
/// `rigid` is true while every step from the top has been an argument of a
/// constructor, which is the path that makes an occurrence cyclic. Going
/// through anything else — a call, a binder, a type former — clears it for
/// good, because nothing below can be read back out.
///
/// # Cost
///
/// Walks `value` once, node by node, forcing each part with [`force_at`] and
/// reading every argument, spine and environment it holds. It keeps no table of
/// what it has seen, so a value that shares a part many times is walked once for
/// each way to reach it. Under a binder it opens a fresh body with
/// [`close_body`] and walks that as well. A decided hole is read through its
/// goal. The walk is bounded by [`MAX_DEPTH`].
///
/// # Mirrors
///
/// `lus_kernel::matching::mentions` checks this again: a variable occurs in a
/// term (`lang.md` 2.6).
///
/// # Called by
///
/// [`unify_indices_at`], `crate::class::Walk::may_unify`,
/// `crate::check::nosize::Matcher::mentions_an_unknown`.
pub(crate) fn occurs<'r>(
    cx: &Cx<'r>,
    level: Lvl,
    depth: Lvl,
    value: &Value<'r>,
    rigid: bool,
    rec: u32,
) -> Result<Occurs, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    // A repeat of a closed count is `.Nil` of its type, or `.Prepend` of its
    // copy and a shorter repeat: it holds what its type and its copy hold,
    // under a constructor, and is not unfolded (`lang.md` 2.11).
    if let Some((elem, count, item)) = crate::eval::repeat_of(cx, value, next)? {
        let held = match count == BigUint::ZERO {
            true => vec![elem],
            false => vec![elem, item],
        };
        return in_values(cx, level, depth, &held, rigid, next);
    }
    match force_at(cx, *value, next)? {
        Value::Rigid(Head::Var(found), spine) => {
            if found == level {
                // The variable applied to something is no longer the variable
                // itself, and nothing reads it back out.
                let here = if rigid && spine.is_empty() {
                    Occurs::UnderCtor
                } else {
                    Occurs::Elsewhere
                };
                return Ok(here.and(in_spine(cx, level, depth, &spine, next)?));
            }
            in_spine(cx, level, depth, &spine, next)
        }
        // A decided hole is what it proves (`lang.md` 3.1): two are the same
        // when their goals are, whatever each is applied to. So it mentions
        // the variables its goal has at its arguments. The binders the goal
        // was closed over and does not read are no part of the term the
        // program wrote, and a variable that stands only there is solved
        // (`lang.md` 2.6).
        Value::Rigid(Head::Decided(id, env), spine) => {
            match decided_goal(cx, (id, &env), &spine, next)? {
                Some(goal) => occurs(cx, level, depth, &goal, false, next),
                None => in_spine(cx, level, depth, &spine, next),
            }
        }
        Value::Rigid(Head::Global(..), spine) => in_spine(cx, level, depth, &spine, next),
        Value::Rigid(Head::Fix(_, env) | Head::Bound(_, env), spine) => {
            let captured = in_values(cx, level, depth, &values_of(&env), false, next)?;
            Ok(captured.and(in_spine(cx, level, depth, &spine, next)?))
        }
        // A local function that waits for its arguments: `force` stops there.
        Value::Unfold(head, spine, _) => {
            let captured = match head {
                UnfoldHead::Fix(_, env) => {
                    in_values(cx, level, depth, &values_of(&env), false, next)?
                }
                // `force` reads a binding through, so none is met here.
                UnfoldHead::Global(..) | UnfoldHead::Local(_) => Occurs::Absent,
            };
            Ok(captured.and(in_spine(cx, level, depth, &spine, next)?))
        }
        // An unsolved metavariable may be solved with anything, so nothing
        // below it can be read.
        Value::Flex(_, _) => Ok(Occurs::Elsewhere),
        Value::Ctor(_, args, ..) => in_values(cx, level, depth, &args, rigid, next),
        // A tuple is injective in its fields, as a constructor is; its type
        // is not part of the value that conversion compares.
        Value::Tuple(_, fields) => in_values(cx, level, depth, &fields, rigid, next),
        Value::TypeCon(_, args, ..) => in_values(cx, level, depth, &args, false, next),
        Value::Pi(closure, _) | Value::Lam(closure) => {
            let fresh = fresh_variables(cx, &closure, depth)?;
            let under = Lvl(depth.0.saturating_add(count(fresh.len())));
            let mut answer = in_closure(cx, level, depth, &closure, &fresh, next)?;
            let body = close_body(cx, &closure, &fresh, next)?;
            answer = answer.and(occurs(cx, level, under, &body, false, next)?);
            Ok(answer)
        }
        // A tuple type has no body of its own: its binders are all there is.
        Value::TupleTy(closure, _) => {
            let fresh = fresh_variables(cx, &closure, depth)?;
            in_closure(cx, level, depth, &closure, &fresh, next)
        }
        Value::Sort(..) | Value::Nat(_) | Value::Integer(..) | Value::Str(_) => Ok(Occurs::Absent),
        // A cast that does not compute holds its parts, and nothing reads
        // them back out of it.
        Value::Rigid(Head::Cast(cast), spine) => {
            let parts = [cast.from, cast.to, cast.value];
            let held = in_values(cx, level, depth, &parts, false, next)?;
            Ok(held.and(in_spine(cx, level, depth, &spine, next)?))
        }
        Value::Rigid(Head::Ap(ap), spine) => {
            let parts = [ap.family, ap.left, ap.right];
            let held = in_values(cx, level, depth, &parts, false, next)?;
            Ok(held.and(in_spine(cx, level, depth, &spine, next)?))
        }
        // A built-in form of memory holds its parts, and nothing reads them
        // back out of it.
        Value::Rigid(Head::Form(form), spine) => {
            let held = in_values(cx, level, depth, &form.values(), false, next)?;
            Ok(held.and(in_spine(cx, level, depth, &spine, next)?))
        }
        // The array type is a type former: an occurrence in the type of
        // its cells or in its length is one nothing reads back out, and a
        // variable that is in neither is not in it (`lang.md` 2.6).
        Value::Array(parts) => {
            let parts = [parts.0, parts.1];
            in_values(cx, level, depth, &parts, false, next)
        }
    }
}

/// The types of the binders of a closure, under fresh variables.
fn in_closure<'r>(
    cx: &Cx<'r>,
    level: Lvl,
    depth: Lvl,
    closure: &Closure<'r>,
    fresh: &[Value<'r>],
    rec: u32,
) -> Result<Occurs, CoreError> {
    let mut answer = Occurs::Absent;
    let open = open_telescope(cx, closure, fresh, rec)?;
    for (at, binder) in open.iter().enumerate() {
        let under = Lvl(depth.0.saturating_add(count(at)));
        answer = answer.and(occurs(cx, level, under, &binder.ty, false, rec)?);
    }
    Ok(answer)
}

/// One fresh variable for each binder of a closure, so that its body can be
/// looked at.
fn fresh_variables<'r>(
    cx: &Cx<'r>,
    closure: &Closure<'r>,
    depth: Lvl,
) -> Result<Vec<Value<'r>>, CoreError> {
    let arity = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .len();
    Ok((0..arity)
        .map(|at| Value::var(Lvl(depth.0.saturating_add(count(at)))))
        .collect())
}

/// Where the variable stands in a list of values.
fn in_values<'r>(
    cx: &Cx<'r>,
    level: Lvl,
    depth: Lvl,
    values: &[Value<'r>],
    rigid: bool,
    rec: u32,
) -> Result<Occurs, CoreError> {
    let mut answer = Occurs::Absent;
    for value in values {
        answer = answer.and(occurs(cx, level, depth, value, rigid, rec)?);
    }
    Ok(answer)
}

/// Where the variable stands in what waits on a stuck value. Nothing on a
/// spine is under a constructor.
fn in_spine<'r>(
    cx: &Cx<'r>,
    level: Lvl,
    depth: Lvl,
    spine: &Spine<'r>,
    rec: u32,
) -> Result<Occurs, CoreError> {
    let mut answer = Occurs::Absent;
    for elim in spine {
        answer = match elim {
            Elim::App(args) | Elim::Scope(args) => {
                answer.and(in_values(cx, level, depth, args, false, rec)?)
            }
            Elim::Proj(_, _) => answer,
            // The branches of a stuck `match` are terms, not values, and the
            // environment it waits with is what could hold the variable: the
            // entries its terms name, and no other.
            Elim::Match(id, env) => {
                let named = crate::strict::match_reads(cx, *id, env.level())?;
                let read: Vec<Value> = named
                    .keys()
                    .filter_map(|ix| env.lookup(Ix(*ix)).cloned())
                    .collect();
                answer.and(in_values(cx, level, depth, &read, false, rec)?)
            }
        };
    }
    Ok(answer)
}

/// The values of an environment, outermost first.
fn values_of<'r>(env: &Env<'r>) -> Vec<Value<'r>> {
    let mut found = Vec::new();
    for at in 0..env.len() {
        if let Some(value) = env.lookup(Ix(at)) {
            found.push(*value);
        }
    }
    found.reverse();
    found
}
