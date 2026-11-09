//! Index unification (`lang.md` 2.6): whether a constructor fits
//! the indices of a scrutinee's type, and what the branch learns when it does.
//!
//! It lives in the core because more than the elaborator asks the question:
//! rule 5 of `lang.md` 1.3, `NoSize`, the tags of 3.3 and the backend all ask
//! it of the same values. So it knows nothing of `lus_elab`: it takes the
//! context, the level graph, the depth the values stand at, and a list of
//! equations.
//!
//! The equations are numbered, the indices first, left to right, and the
//! equations of the fields of an `Inject` after the last. Each step takes the
//! first equation a rule fits, applies the rule and writes it to the trace
//! the kernel replays; unification ends when no rule fits any equation left.
//! A `Clash` or a `Cycle` anywhere omits the constructor. `Yes` leaves the
//! definitions it made in force: the caller elaborates the branch under them
//! and pops them afterwards. `No` pops what it pushed before it returns, so a
//! failed attempt leaves the stack as it found it.
//!
//! **A variable here** is a `Rigid(Var(l))` with an empty spine. `force` has
//! already replaced every variable that has a local definition, so what is
//! left is a variable nothing has defined, which is what the rule of 2.6
//! means.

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
use lus_term::term::{Range, Side, Step};

/// What index unification says about one constructor.
#[derive(Clone, Debug)]
pub enum Indices<'r> {
    /// No equation clashes. The definitions it made are in force, in the
    /// order it made them, and the caller pops them when the branch ends.
    Yes {
        /// What each solved variable is defined as.
        made: Vec<(Lvl, Value<'r>)>,
        /// The steps, which the kernel replays.
        trace: Vec<Step>,
        /// The equations no rule fits, in the order of their numbers. Each
        /// one whose two sides have one type is a hypothesis of the branch.
        open: Vec<Open<'r>>,
    },
    /// An equation cannot hold, so the constructor has no branch. The two
    /// values are the ones that clash, which LUS2003 shows.
    No {
        /// The left side of the equation that failed.
        left: Value<'r>,
        /// Its right side.
        right: Value<'r>,
        /// The steps, the last of which is the `Clash` or the `Cycle`.
        trace: Vec<Step>,
    },
}

impl<'r> Indices<'r> {
    /// The trace, whatever the answer.
    pub fn trace(&self) -> &[Step] {
        match self {
            Indices::Yes { trace, .. } | Indices::No { trace, .. } => trace,
        }
    }
}

/// An equation no rule fits at the end of unification.
#[derive(Clone, Copy, Debug)]
pub struct Open<'r> {
    /// The equation as the list held it.
    pub equation: Equation<'r>,
    /// Whether its two sides have one type, so that it is a hypothesis of
    /// the branch (`lang.md` 2.6). An untyped equation counts as one type.
    pub one_type: bool,
}

/// One equation of indices: its two sides, and the type of each side when
/// the caller knows them. The left side is the scrutinee's, the right the
/// constructor's, as the kernel reads a trace.
#[derive(Clone, Copy, Debug)]
pub struct Equation<'r> {
    /// The left side.
    pub left: Value<'r>,
    /// The right side.
    pub right: Value<'r>,
    /// The type of each side, each read where its own telescope puts it:
    /// once an equation stays open, a later one whose type mentions it can
    /// have two sides of two types (`lang.md` 2.6). With them an equation of
    /// a type that has one value is dropped before any other rule reads it,
    /// a variable is solved only at its own type, and the equations of
    /// fields are typed too. `None` reads the two sides alone.
    pub types: Option<(Value<'r>, Value<'r>)>,
}

impl<'r> Equation<'r> {
    /// An equation whose types the caller does not know.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn untyped(left: Value<'r>, right: Value<'r>) -> Equation<'r> {
        Equation {
            left,
            right,
            types: None,
        }
    }

    /// An equation whose two sides have one type.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn of_type(left: Value<'r>, right: Value<'r>, ty: Value<'r>) -> Equation<'r> {
        Equation {
            left,
            right,
            types: Some((ty, ty)),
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
/// [`ctor_equations`], `crate::check::nosize::results_unify`.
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

/// The equations of `ctor` against a scrutinee of the former `type_con` at
/// these levels, parameters and indices: one for each index, the
/// scrutinee's index on the left and the constructor's result index, read at
/// `fields`, on the right, each typed on its own side.
///
/// # Cost
///
/// One evaluation of each result index of the constructor and of the type of
/// each index on both sides.
///
/// # Called by
///
/// [`unify_ctor_at`], `lus_elab::matching::index_answer`.
pub fn ctor_equations<'r>(
    cx: &Cx<'r>,
    (type_con, levels): (TypeConId, crate::value::Levels<'r>),
    (params, indices): (&[Value<'r>], &[Value<'r>]),
    ctor: CtorId,
    fields: &[Value<'r>],
    rec: u32,
) -> Result<Vec<Equation<'r>>, CoreError> {
    let read = crate::eval::read_ctor(cx, ctor, levels)?;
    let written = cx.store().terms(read.result_indices).to_vec();
    if written.len() != indices.len() {
        return Err(CoreError::Malformed);
    }
    let env = read
        .env
        .extend(cx.region(), params.iter().copied())
        .extend(cx.region(), fields.iter().copied());
    let mut results = Vec::with_capacity(written.len());
    for term in &written {
        results.push(eval_at(cx, &env, *term, rec)?);
    }
    let left = index_types(cx, (type_con, levels), params, indices, rec)?;
    let right = index_types(cx, (type_con, levels), params, &results, rec)?;
    Ok(indices
        .iter()
        .zip(results)
        .zip(left.into_iter().zip(right))
        .map(|((index, result), types)| Equation {
            left: *index,
            right: result,
            types: Some(types),
        })
        .collect())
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
/// Each step takes the first equation, by number, that a rule fits, and
/// applies the rule (`lang.md` 2.6). An equation no rule fits is passed over
/// and tried again once a later solution has defined a variable, since a
/// definition is the only step that changes what an equation reads.
///
/// # Cost
///
/// For each equation it reads, it forces both sides twice, once as written and
/// once unfolded, and runs a full conversion of the two sides with
/// [`convert_at`]. When one side is a variable, it walks the other side whole
/// with [`occurs`] and converts the two types. Fields of a constructor pair
/// join the list, so a nest of constructors costs one equation for each
/// field of it. An equation left open is read again once for each definition
/// made after it, so k equations cost at most k² readings. The count of
/// readings is bounded by [`MAX_DEPTH`]; past that it is `TooDeep`.
///
/// # Invariants
///
/// On `No` or an error it pops every definition it pushed on `cx`, so the
/// stack stands as it did. On `Yes` it leaves them in force, in the order
/// made, and the caller pops them. The trace names equations by the
/// numbering above, so the kernel reads it against the same list.
///
/// # Mirrors
///
/// `lus_kernel::matching::replay_ctor`, `lus_kernel::matching::replay_steps`
/// and `lus_kernel::matching::unify` check the trace again, step by step
/// (`lang.md` 2.6).
///
/// # Called by
///
/// [`unify_indices`], [`unify_ctor_at`], `crate::check::typing::ctor_branch`,
/// `crate::check::nosize::results_unify`.
pub fn unify_indices_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    origin: Origin,
    equations: &[Equation<'r>],
    rec: u32,
) -> Result<Indices<'r>, CoreError> {
    // A definition known ahead of the `match` that teaches it is not read:
    // the trace shows the kernel what this unification teaches.
    if let Some(read) = cx.defs_unification_reads() {
        let saved = cx.swap_defs_only(read);
        let found = run(cx, levels, depth, origin, equations, rec);
        cx.swap_defs_only(saved);
        // A variable known ahead keeps that definition, as the program
        // wrote it: the solution is the same value.
        if let Ok(Indices::Yes { made, .. }) = &found {
            for (level, value) in made {
                if cx.def(*level).is_none() {
                    cx.push_def(*level, *value);
                }
            }
        }
        return found;
    }
    let before = cx.def_count();
    let found = run(cx, levels, depth, origin, equations, rec);
    match &found {
        Ok(Indices::Yes { .. }) => {}
        _ => cx.truncate_defs(before),
    }
    found
}

/// One equation of the list, and the count of definitions when it was last
/// found open: it is not read again until a new one is made.
struct Entry<'r> {
    equation: Equation<'r>,
    open_at: Option<usize>,
}

/// The loop of [`unify_indices_at`], which leaves the definitions it pushed
/// to its caller to pop.
fn run<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    origin: Origin,
    equations: &[Equation<'r>],
    rec: u32,
) -> Result<Indices<'r>, CoreError> {
    let mut list: Vec<Option<Entry<'r>>> = equations
        .iter()
        .map(|equation| {
            Some(Entry {
                equation: *equation,
                open_at: None,
            })
        })
        .collect();
    let mut made: Vec<(Lvl, Value<'r>)> = Vec::new();
    let mut trace: Vec<Step> = Vec::new();
    let mut steps = rec;
    'steps: loop {
        let defined = made.len();
        for number in 0..list.len() {
            let Some(entry) = &list[number] else {
                continue;
            };
            if entry.open_at == Some(defined) {
                continue;
            }
            if steps >= MAX_DEPTH {
                return Err(CoreError::TooDeep);
            }
            steps = steps.saturating_add(1);
            let equation = entry.equation;
            let at = count(number);
            match one(cx, levels, depth, origin, &equation, rec)? {
                Rule::Open => {
                    if let Some(entry) = &mut list[number] {
                        entry.open_at = Some(defined);
                    }
                    continue;
                }
                Rule::Irrelevant => trace.push(Step::Irrelevant(at)),
                Rule::Delete => trace.push(Step::Delete(at)),
                Rule::Solve(side, level, value) => {
                    cx.push_def(level, value);
                    made.push((level, value));
                    trace.push(Step::Solve(at, side));
                }
                Rule::Inject(pairs) => {
                    trace.push(Step::Inject(at));
                    list.extend(pairs.into_iter().map(|equation| {
                        Some(Entry {
                            equation,
                            open_at: None,
                        })
                    }));
                }
                // The two values are the equation AS IT STOOD, before
                // `force` looked through anything: an error shows what the
                // program wrote, `zero = natural_sum(a, b)` and not the
                // `match` that `natural_sum` unfolds to.
                Rule::Clash => {
                    trace.push(Step::Clash(at));
                    return Ok(Indices::No {
                        left: equation.left,
                        right: equation.right,
                        trace,
                    });
                }
                Rule::Cycle(side) => {
                    trace.push(Step::Cycle(at, side));
                    return Ok(Indices::No {
                        left: equation.left,
                        right: equation.right,
                        trace,
                    });
                }
            }
            list[number] = None;
            continue 'steps;
        }
        break;
    }
    let mut open = Vec::new();
    for entry in list.into_iter().flatten() {
        let one_type = match &entry.equation.types {
            Some((left, right)) => same_type(cx, levels, depth, origin, (left, right), rec)?,
            None => true,
        };
        open.push(Open {
            equation: entry.equation,
            one_type,
        });
    }
    Ok(Indices::Yes { made, trace, open })
}

/// Whether two types convert, with no metavariable solved by the question.
fn same_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    origin: Origin,
    (left, right): (&Value<'r>, &Value<'r>),
    rec: u32,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin,
    };
    Ok(convert_at(cx, levels, at, left, right, &mut NoSolving, rec)?.is_equal())
}

/// The unification of `ctor` against a scrutinee of the type `ty`, a type
/// former applied to its parameters and indices at `depth`, with the fields
/// of the constructor as fresh variables at the levels right after `depth`.
/// The definitions of a `Yes` are popped before it returns: the caller reads
/// the answer and the trace, not the definitions.
///
/// # Cost
///
/// One [`ctor_equations`] and one [`unify_indices_at`].
///
/// # Called by
///
/// [`traces_at`].
pub fn unify_ctor_at<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    (type_con, at, args): (TypeConId, crate::value::Levels<'r>, &[Value<'r>]),
    ctor: CtorId,
    rec: u32,
) -> Result<Indices<'r>, CoreError> {
    let decl = cx.signature().type_con(type_con).ok_or(CoreError::BadId)?;
    let params = cx.store().telescope_len(decl.own_params) as usize;
    let ctor_decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    let fields = cx.store().telescope_len(ctor_decl.own_fields);
    let (Some(given), Some(indices)) = (args.get(..params), args.get(params..)) else {
        return Err(CoreError::Malformed);
    };
    let fresh: Vec<Value<'r>> = (0..fields)
        .map(|at| Value::var(Lvl(depth.0.saturating_add(at))))
        .collect();
    let equations = ctor_equations(cx, (type_con, at), (given, indices), ctor, &fresh, rec)?;
    let above = Lvl(depth.0.saturating_add(fields));
    let before = cx.def_count();
    let answer = unify_indices_at(cx, levels, above, Origin::CHECKER, &equations, rec);
    cx.truncate_defs(before);
    answer
}

/// The traces of a `match` the checker writes itself on a value of the type
/// `ty` at `depth`: one for each constructor of `taken`, in order, and the
/// run of the constructors it omits, `Step::Omits` and the trace of each
/// other constructor whose indices clash (`lang.md` 2.6). A constructor of
/// `taken` that the unification omits gets its trace too, and the kernel
/// refuses the branch.
///
/// The question is the checker's own, so the level edges a comparison of
/// sorts records go to a graph of their own: what is checked is the trace,
/// and the kernel checks it.
///
/// # Cost
///
/// One [`unify_ctor_at`] for each constructor of the type.
///
/// # Called by
///
/// `lus_elab::holes::Decide::constructor_step`,
/// `lus_elab::holes::Decide::split_stuck`, `lus_elab::holes::OpenTag::split`,
/// each building a match no pattern wrote.
pub fn traces_at<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    ty: &Value<'r>,
    taken: &[CtorId],
) -> Result<(Vec<Range<Step>>, Range<Step>), CoreError> {
    let Value::TypeCon(type_con, args, at) = force_at(cx, *ty, 0)? else {
        return Ok((vec![Range::empty(); taken.len()], Range::empty()));
    };
    let ctors = cx
        .signature()
        .type_con(type_con)
        .ok_or(CoreError::BadId)?
        .ctors
        .clone();
    // The term stands where nothing defines a local of its scope but its
    // own `match`es: a definition in force here is the checker's, which the
    // kernel does not read.
    let saved = cx.save_defs();
    cx.truncate_defs(0);
    let found = traces_without_defs(cx, depth, (type_con, at, &args), &ctors, taken);
    cx.swap_defs_only(saved);
    found
}

/// [`traces_at`] with no local definition in force.
fn traces_without_defs<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    (type_con, at, args): (TypeConId, crate::value::Levels<'r>, &[Value<'r>]),
    ctors: &[CtorId],
    taken: &[CtorId],
) -> Result<(Vec<Range<Step>>, Range<Step>), CoreError> {
    let mut levels = LevelGraph::new();
    let mut branches = Vec::with_capacity(taken.len());
    for ctor in taken {
        let answer = unify_ctor_at(cx, &mut levels, depth, (type_con, at, args), *ctor, 0)?;
        branches.push(cx.store_mut().add_steps(answer.trace()));
    }
    let mut omitted = Vec::new();
    for ctor in ctors.iter().filter(|ctor| !taken.contains(ctor)) {
        if let Indices::No { trace, .. } =
            unify_ctor_at(cx, &mut levels, depth, (type_con, at, args), *ctor, 0)?
        {
            omitted.push(Step::Omits(*ctor));
            omitted.extend(trace);
        }
    }
    Ok((branches, cx.store_mut().add_steps(&omitted)))
}

/// The traces of the pairs of constructors of the former `type_con`
/// (`lang.md` 3.3): for each pair `(i, j)`, `i < j`, in order, the
/// unification of the result indices of the two, with the parameters and
/// the fields of both as variables at the levels from `base` on. A trace
/// that ends in a `Clash` or a `Cycle` says the two are apart. Empty for a
/// former with no index. `base` is above every local in scope, so no
/// definition and no type of the scope is read for these variables.
///
/// # Cost
///
/// One unification for each pair of constructors: quadratic in their
/// number, once for the declaration.
///
/// # Mirrors
///
/// `lus_kernel::size::check_tags` checks the table again (`lang.md` 3.3).
///
/// # Called by
///
/// `lus_elab::inductive::type_body`, after the constructors are added.
pub fn pair_traces<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    base: Lvl,
    type_con: TypeConId,
) -> Result<Vec<Vec<Step>>, CoreError> {
    let decl = cx.signature().type_con(type_con).ok_or(CoreError::BadId)?;
    let ctors = decl.ctors.clone();
    let (own_params, own_indices) = (decl.own_params, decl.own_indices);
    if cx.store().telescope_len(own_indices) == 0 {
        return Ok(Vec::new());
    }
    let at = crate::value::Levels::empty();
    let params = cx.store().telescope_len(own_params);
    let given: Vec<Value<'r>> = (0..params)
        .map(|at| Value::var(Lvl(base.0.saturating_add(at))))
        .collect();
    let above_params = Lvl(base.0.saturating_add(params));
    let mut table = Vec::new();
    for (place, first) in ctors.iter().enumerate() {
        for second in ctors.iter().skip(place + 1) {
            let (one, one_count) = results_at(cx, *first, &given, above_params)?;
            let start = Lvl(above_params.0.saturating_add(one_count));
            let (other, other_count) = results_at(cx, *second, &given, start)?;
            let left = index_types(cx, (type_con, at), &given, &one, 0)?;
            let right = index_types(cx, (type_con, at), &given, &other, 0)?;
            let equations: Vec<Equation<'r>> = one
                .into_iter()
                .zip(other)
                .zip(left.into_iter().zip(right))
                .map(|((left, right), types)| Equation {
                    left,
                    right,
                    types: Some(types),
                })
                .collect();
            let depth = Lvl(start.0.saturating_add(other_count));
            let before = cx.def_count();
            let answer = unify_indices_at(cx, levels, depth, Origin::CHECKER, &equations, 0);
            cx.truncate_defs(before);
            table.push(answer?.trace().to_vec());
        }
    }
    Ok(table)
}

/// The result indices of `ctor` at the parameters `given`, with its fields
/// as fresh variables from `from` on, and how many fields it has.
fn results_at<'r>(
    cx: &Cx<'r>,
    ctor: CtorId,
    given: &[Value<'r>],
    from: Lvl,
) -> Result<(Vec<Value<'r>>, u32), CoreError> {
    let read = crate::eval::read_ctor(cx, ctor, crate::value::Levels::empty())?;
    let fields = cx.store().telescope_len(read.fields);
    let env = read.env.extend(cx.region(), given.iter().copied()).extend(
        cx.region(),
        (0..fields).map(|at| Value::var(Lvl(from.0.saturating_add(at)))),
    );
    let written = cx.store().terms(read.result_indices).to_vec();
    let mut results = Vec::with_capacity(written.len());
    for term in written {
        results.push(eval_at(cx, &env, term, 0)?);
    }
    Ok((results, fields))
}

/// What one rule does to the list.
enum Rule<'r> {
    /// The equation's type has one value.
    Irrelevant,
    /// The two sides convert: the K rule of `lang.md` 2.6.
    Delete,
    /// The variable on this side takes a definition, at once, so the
    /// equations after it see it.
    Solve(Side, Lvl, Value<'r>),
    /// Two applications of one constructor, or two tuples: one equation for
    /// each field, the parameters left out, each typed when the two sides
    /// were.
    Inject(Vec<Equation<'r>>),
    /// Two different constructors of one type.
    Clash,
    /// The variable on this side stands under constructors only in the
    /// other.
    Cycle(Side),
    /// No rule fits.
    Open,
}

/// The rule that fits one equation, with both sides forced first.
fn one<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    origin: Origin,
    equation: &Equation<'r>,
    rec: u32,
) -> Result<Rule<'r>, CoreError> {
    let (left, right) = (&equation.left, &equation.right);
    // Each side as it was written: a call that does not compute is the
    // value a variable is defined as, and not the `match` it unfolds to.
    let left_written = force_keeping_lengths_with(cx, *left, rec, Unfolding::No)?;
    let right_written = force_keeping_lengths_with(cx, *right, rec, Unfolding::No)?;
    let left = force_at(cx, left_written, rec)?;
    let right = force_at(cx, right_written, rec)?;
    // Two tuples are split field by field: the core's tuple carries its
    // type, so its conversion skips a field of one value, which the kernel's
    // conversion of the bare fields does not; each field is then read by the
    // rules, the one of a type of one value among them.
    if let (Value::Tuple(_, mine), Value::Tuple(_, theirs)) = (&left, &right)
        && mine.len() == theirs.len()
    {
        return constructors(cx, &left, &right, equation.types.as_ref(), rec);
    }
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin,
    };
    // Both sides convertible: dropped. `NoSolving` means no metavariable is
    // touched here; an equation that meets one is `Stuck`, which falls
    // through to the rules below and ends as `Open`.
    if convert_at(cx, levels, at, &left, &right, &mut NoSolving, rec)?.is_equal() {
        // Two proofs of one claim convert by their type, which the kernel's
        // step does not read: such an equation is dropped as one of a type
        // that has one value.
        if let Some((ty, _)) = &equation.types
            && says_nothing(cx, depth, ty)?
        {
            return Ok(Rule::Irrelevant);
        }
        return Ok(Rule::Delete);
    }
    // A variable is solved only at its own type: a definition equates two
    // values of one type (`lang.md` 2.6).
    let homogeneous = match &equation.types {
        Some((one, other)) => same_type(cx, levels, depth, origin, (one, other), rec)?,
        None => true,
    };
    let sides = [
        (Side::Left, &left, (&right, &right_written)),
        (Side::Right, &right, (&left, &left_written)),
    ];
    let mut cycle = None;
    for (side, var, other) in sides {
        let Some(level) = variable(var) else {
            continue;
        };
        match against_variable(cx, level, other, depth, rec)? {
            Against::Define(solved, value) if homogeneous => {
                // Two variables: the one bound later takes the definition.
                if solved != level {
                    let other_side = match side {
                        Side::Left => Side::Right,
                        Side::Right => Side::Left,
                    };
                    return Ok(Rule::Solve(other_side, solved, value));
                }
                // The other side as the caller gave it, where it names the
                // variable nowhere as written: the definition is what the
                // program wrote, not what it computes to.
                let given = match side {
                    Side::Left => equation.right,
                    Side::Right => equation.left,
                };
                let value = match written_without(cx, level, &given, rec)? {
                    true => given,
                    false => value,
                };
                return Ok(Rule::Solve(side, level, value));
            }
            Against::Define(..) | Against::Elsewhere => {}
            // The other side is a constructor that holds the variable under
            // constructors only: it is of a `type`, so the equation's type is
            // a type former applied, as the rule asks.
            Against::UnderCtor => {
                if as_constructor(cx, other.0).is_some() {
                    cycle = cycle.or(Some(side));
                }
            }
        }
    }
    // Two values of a type that has one value are that value, whatever is
    // written: such an equation says nothing. It comes after the solution
    // of a variable, which the branch learns from, and before any rule that
    // reads the two sides apart: read by its sides alone it could clash two
    // proofs of one claim (`lang.md` 1.5, 2.6).
    if let Some((ty, _)) = &equation.types
        && says_nothing(cx, depth, ty)?
    {
        return Ok(Rule::Irrelevant);
    }
    // A proof of a claim is every proof of it, so a variable under
    // constructors in another is no cycle there: this rule reads the type
    // first.
    if let Some(side) = cycle {
        return Ok(Rule::Cycle(side));
    }
    constructors(cx, &left, &right, equation.types.as_ref(), rec)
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

/// What a variable against a value gives.
enum Against<'r> {
    /// The variable, or the other one when both sides are variables, takes
    /// this definition.
    Define(Lvl, Value<'r>),
    /// The value holds the variable under constructors only.
    UnderCtor,
    /// The value holds it somewhere no rule reads.
    Elsewhere,
}

/// A variable against a value: a definition, or `UnderCtor` when the value
/// has the variable under a constructor, or `Elsewhere` when it is somewhere
/// no rule reads.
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
) -> Result<Against<'r>, CoreError> {
    // Two variables: the one bound later takes the definition, so that what a
    // branch learns is written in terms of what was in scope before it.
    if let Some(theirs) = variable(other) {
        return Ok(if level.0 >= theirs.0 {
            Against::Define(level, *other)
        } else {
            Against::Define(theirs, Value::var(level))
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
            Ok(Against::Define(level, *kept))
        }
        Occurs::UnderCtor => Ok(Against::UnderCtor),
        Occurs::Elsewhere => Ok(Against::Elsewhere),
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

/// Two values that are neither convertible nor a variable: the rules for
/// constructors and tuples, and `Open` for anything else.
fn constructors<'r>(
    cx: &Cx<'r>,
    left: &Value<'r>,
    right: &Value<'r>,
    types: Option<&(Value<'r>, Value<'r>)>,
    rec: u32,
) -> Result<Rule<'r>, CoreError> {
    // Two closed numbers are compared as numbers, in one step. Peeling them
    // one `successor` at a time would count `20000` against `10001` down until the
    // depth ran out. Two that are equal converted already.
    if let (Value::Nat(_), Value::Nat(_)) = (left, right) {
        return Ok(Rule::Clash);
    }
    if let (Value::Tuple(_, mine), Value::Tuple(_, theirs)) = (left, right)
        && mine.len() == theirs.len()
    {
        let typed = match types {
            Some((left_ty, right_ty)) => match (
                tuple_types(cx, left_ty, mine, rec)?,
                tuple_types(cx, right_ty, theirs, rec)?,
            ) {
                (Some(one), Some(other)) => Some((one, other)),
                _ => None,
            },
            None => None,
        };
        return Ok(Rule::Inject(pairs(mine, theirs, typed)));
    }
    let Some(one) = as_constructor(cx, left) else {
        return Ok(Rule::Open);
    };
    let Some(other) = as_constructor(cx, right) else {
        return Ok(Rule::Open);
    };
    if one.ctor != other.ctor {
        // Two constructors of one former are apart, whatever lies open
        // before them; two of two formers are two types, and an equation
        // between them says nothing of either (Cockx and Devriese, JFP
        // 2018, Example 41).
        let owner = |ctor| cx.signature().ctor(ctor).map(|decl| decl.type_con);
        return Ok(match owner(one.ctor) == owner(other.ctor) {
            true => Rule::Clash,
            false => Rule::Open,
        });
    }
    // Two classes that are equal have related values, not equal ones: the
    // equation stays (`lang.md` 1.5).
    if crate::quotient::is_class(cx.signature(), one.ctor) {
        return Ok(Rule::Open);
    }
    // The same constructor holds the same number of fields, so this cannot
    // differ; a declaration the checker never made could, and `Open` is the
    // answer that rules nothing out.
    if one.fields.len() != other.fields.len() {
        return Ok(Rule::Open);
    }
    let typed = match types {
        Some(_) => match (
            field_types(cx, left, &one, rec)?,
            field_types(cx, right, &other, rec)?,
        ) {
            (Some(mine), Some(theirs)) => Some((mine, theirs)),
            _ => None,
        },
        None => None,
    };
    Ok(Rule::Inject(pairs(&one.fields, &other.fields, typed)))
}

/// The equations of two lists of fields, each pair typed when both lists of
/// types are known.
fn pairs<'r>(
    lefts: &[Value<'r>],
    rights: &[Value<'r>],
    types: Option<(Vec<Value<'r>>, Vec<Value<'r>>)>,
) -> Vec<Equation<'r>> {
    let mut types = types.map(|(mine, theirs)| mine.into_iter().zip(theirs));
    lefts
        .iter()
        .zip(rights)
        .map(|(left, right)| Equation {
            left: *left,
            right: *right,
            types: types.as_mut().and_then(Iterator::next),
        })
        .collect()
}

/// The type of each field of the tuple `fields` of type `ty`, each read at
/// the fields before it; `None` when `ty` is not a tuple type of that many
/// fields.
fn tuple_types<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    fields: &[Value<'r>],
    rec: u32,
) -> Result<Option<Vec<Value<'r>>>, CoreError> {
    let Value::TupleTy(closure, _) = force_at(cx, *ty, rec)? else {
        return Ok(None);
    };
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    if binders.len() != fields.len() {
        return Ok(None);
    }
    let mut env = closure.env;
    let mut types = Vec::with_capacity(binders.len());
    for (binder, field) in binders.iter().zip(fields) {
        types.push(eval_at(cx, &env, binder.ty, rec)?);
        env = env.push(cx.region(), *field);
    }
    Ok(Some(types))
}

/// The type of each field of the constructor application `value`, read at
/// its own parameters and the fields before it; `None` where the parameters
/// cannot be read off it. Each side of an equation is typed by its own
/// parameters, as its own telescope puts them.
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
/// [`unify_indices_at`], `crate::check::nosize::Matcher::mentions_an_unknown`.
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
