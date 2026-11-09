//! `match` (`lang.md` 2.6): which constructors fit the scrutinee's indices,
//! found by a first-order unification of their result indices, and the check
//! of each branch under the definitions that unification learned. A
//! constructor that does not fit has no branch, and every other one has one.
//!
//! The unification is also the one `lang.md` 3.3 asks whether two
//! constructors have result types that unify, so `size.rs` calls it with the
//! fields of both constructors as the only variables it may solve.
//!
//! Every branch stands under its hypotheses, erased binders after its fields
//! (`lang.md` 2.6): the `Equal` between the scrutinee and the constructor it
//! took, or, where the unification stopped, the equation that stopped it and
//! every one after it, up to the first whose two sides have types that do
//! not convert. The kernel checks that they are exactly those.

use lus_term::store::Terms;
use std::collections::{BTreeMap, BTreeSet};

use lus_term::ids::{Class, CtorId, Ix, Lvl, MatchId, Origin, TelescopeId, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::{Binder, BranchData, MatchData, Side, SortClass, Step, Term, Written};
use num_bigint::BigUint;

use crate::bound::Bound;
use crate::eval::{self, binders, ctor_shape, enter, eval, fresh, leave, whnf};
use crate::fx::FxSet;
use crate::typing::{self, Closedness, Context, Local, Position};
use crate::value::Few;
use crate::value::few;
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, class};

/// Whether a constructor fits the indices of a scrutinee's type, as a
/// replayed trace says.
#[derive(Clone, Debug)]
pub enum Fit {
    /// It fits. Each pair is a variable the trace bound, by level (a local
    /// of the context, or a field of the constructor at the levels after
    /// it), and what it was bound to. A branch defines them for its extent.
    Fits(Vec<(Lvl, Value)>),
    /// The trace ends in a clash or a cycle.
    NoFit,
}

/// Whether the constructor `ctor` fits a scrutinee of type `ty` in `cx`, by
/// the replay of `trace` (`lang.md` 2.6). `ty` is in weak head normal form.
/// A step of the trace that does not hold is a refusal.
///
/// # Cost
///
/// One [`replay_ctor`].
///
/// # Called by
///
/// Tests of the replay.
pub fn fits<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    ctor: CtorId,
    trace: &[Step],
) -> Result<Fit, Refusal> {
    Ok(
        match replay_ctor(kernel, cx, ty, ctor, trace, Origin::CHECKER)? {
            Some(solution) => Fit::Fits(solution.bindings),
            None => Fit::NoFit,
        },
    )
}

/// What the unification of a constructor that fits leaves.
///
/// # Invariants
///
/// The substitution is idempotent: each value of `bindings` has every later
/// binding applied to it, so none mentions a variable the list binds, and the
/// list is in the order the variables were bound. `open` holds the first
/// equation no rule decided and every one after it, in order, with the bindings
/// applied to both sides and to the types; nothing after the first is read.
#[derive(Clone, Debug, Default)]
pub(crate) struct Solution {
    /// Each variable the unification bound, by level, and what it was bound
    /// to, as [`Fit::Fits`] gives them.
    pub(crate) bindings: Vec<(Lvl, Value)>,
    /// The first equation no rule decided and every equation after it, in
    /// order, each as the scrutinee's side and then the constructor's, with
    /// the bindings applied. Empty when every equation was decided.
    pub(crate) open: Vec<Equation>,
    /// How many equations the list of a replay held at its end, the ones an
    /// `Inject` gave included: the number the next equation would take.
    pub(crate) listed: usize,
}

/// One equation of the unification: the scrutinee's side, the constructor's
/// side, and the type of each side when the caller knows them.
#[derive(Clone, Debug)]
pub(crate) struct Equation {
    pub(crate) left: Value,
    pub(crate) right: Value,
    /// The type of `left` and the type of `right`. An index read after an
    /// index still open may have a type on each side that mentions a
    /// different value of that index (`lang.md` 2.6).
    pub(crate) types: Option<(Value, Value)>,
}

/// The replay of the trace the checker wrote for `ctor` against a scrutinee
/// of type `ty` (`lang.md` 2.6): what the unification leaves where the
/// constructor fits, and `None` where the trace ends in a `Clash` or a
/// `Cycle`. `ty` is in weak head normal form: the type former applied to
/// its parameters and indices. The fields of the constructor are the
/// variables at the levels right after the context, as a branch binds
/// them, and every local of `cx` may be solved too.
///
/// # Cost
///
/// One evaluation of each result index of the constructor and of the type of
/// each index on both sides, then one [`replay_steps`].
///
/// # Mirrors
///
/// `lus_core::index_unify::unify_indices_at`, which wrote the trace.
///
/// # Called by
///
/// [`ctor_match`], [`branch_scope`].
pub(crate) fn replay_ctor<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    ctor: CtorId,
    trace: &[Step],
    at: Origin,
) -> Result<Option<Solution>, Refusal> {
    // A local the context defines is its definition, as the checker read it
    // (`lang.md` 2.6): a variable here is one nothing defines.
    let defined: BTreeMap<Lvl, Value> = cx
        .locals()
        .enumerate()
        .filter_map(|(level, local)| {
            let level = Lvl(u32::try_from(level).ok()?);
            Some((level, local.definition.clone()?))
        })
        .collect();
    let ty = match defined.is_empty() {
        true => ty.clone(),
        false => {
            let ty = eval::substitute(kernel, ty, &defined)?;
            whnf(kernel, &ty)?
        }
    };
    let ValueKind::TypeCon(type_con, args, instance) = ty.kind() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let shape = Shape::of(kernel, *type_con, args, ctor, at)?;
    let depth = cx.depth();
    let fields = fresh(depth, shape.fields);
    let results = result_indices(kernel, ctor, instance, &shape.params, &fields)?;
    // Each index is typed on its own side: the scrutinee's at the indices of
    // its type, the constructor's at its result indices.
    let left_types = index_types(kernel, *type_con, &shape.params, &shape.indices)?;
    let right_types = index_types(kernel, *type_con, &shape.params, &results)?;
    if left_types.len() != shape.indices.len() || right_types.len() != results.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let equations: Vec<Equation> = shape
        .indices
        .iter()
        .cloned()
        .zip(results)
        .zip(left_types.into_iter().zip(right_types))
        .map(|((left, right), types)| Equation {
            left,
            right,
            types: Some(types),
        })
        .collect();
    let limit = depth.0.saturating_add(count(shape.fields));
    let solvable = |lvl: Lvl| lvl.0 < limit && !defined.contains_key(&lvl);
    let refused = Why::Coverage(ctor);
    match replay_steps(
        kernel,
        Lvl(limit),
        equations,
        &solvable,
        trace,
        (at, refused),
    )? {
        Replayed::Solved(solution) => Ok(Some(solution)),
        Replayed::Omitted => Ok(None),
    }
}

/// The constructors a `match` omits, each with its trace, read off the run
/// of `Step::Omits` and the steps after each.
fn omitted_of(steps: &[Step]) -> Option<Vec<(CtorId, &[Step])>> {
    let mut found: Vec<(CtorId, &[Step])> = Vec::new();
    let mut at = 0;
    while at < steps.len() {
        let Step::Omits(ctor) = steps[at] else {
            return None;
        };
        let end = steps[at + 1..]
            .iter()
            .position(|step| matches!(step, Step::Omits(_)))
            .map_or(steps.len(), |next| at + 1 + next);
        found.push((ctor, &steps[at + 1..end]));
        at = end;
    }
    Some(found)
}

/// The type of each index of `type_con` at these parameters and indices,
/// each read at the indices before it.
///
/// # Cost
///
/// One `eval` of the type of each index: linear in the indices of `type_con`,
/// times what evaluating each type costs.
pub(crate) fn index_types<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    type_con: TypeConId,
    params: &[Value],
    indices: &[Value],
) -> Result<Vec<Value>, Refusal> {
    let store = kernel.store;
    let Some(list) = kernel
        .signature
        .type_con(type_con)
        .and_then(|decl| store.telescope(decl.own_indices))
    else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let mut env = Env::new().extend(params);
    let mut types = Vec::with_capacity(list.len());
    for (binder, index) in list.iter().zip(indices) {
        types.push(eval(kernel, &env, binder.ty)?);
        env = env.push(index.clone());
    }
    Ok(types)
}

/// The type of each field of a constructor applied to the parameters of its
/// type and all its fields, each read at the fields before it; `None` when
/// it is not applied to all of them.
fn field_types<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ctor: CtorId,
    args: &[Value],
) -> Result<Option<Vec<Value>>, Refusal> {
    let store = kernel.store;
    let Some((params, fields)) = ctor_shape(kernel, ctor) else {
        return Ok(None);
    };
    let list = kernel
        .signature
        .ctor(ctor)
        .and_then(|decl| store.telescope(decl.own_fields));
    let (Some(list), Some(before), Some(after)) = (list, args.get(..params), args.get(params..))
    else {
        return Ok(None);
    };
    if after.len() != fields || list.len() != fields {
        return Ok(None);
    }
    let mut env = Env::new().extend(before);
    let mut types = Vec::with_capacity(fields);
    for (binder, field) in list.iter().zip(after) {
        types.push(eval(kernel, &env, binder.ty)?);
        env = env.push(field.clone());
    }
    Ok(Some(types))
}

/// The type of the `match` `id` in `cx`, whose scrutinee has the type
/// `scrutinee_ty`: the motive at the scrutinee, once the branches are exactly
/// the constructors that fit, in constructor order and each once
/// (`Why::Coverage` else), and each branch checks against the motive at its
/// constructor. A refusal that belongs to the whole `match` stands at `at`.
///
/// # Cost
///
/// Evaluates the scrutinee and the motive once, and takes the `whnf` of the
/// type. For a type former it then unifies every constructor of the type, fits
/// or not, and checks the branches against them by scans over constructors and
/// branches, so coverage costs the number of constructors times the number of
/// branches. Each branch then costs: the pieces it takes apart (the parameters
/// and the fields substituted), two rebuilds of the whole context ([`refine`],
/// once for the context the body stands in and once for the one the hypotheses
/// are read in, each reading the type and the definition of every local), one
/// class read and one check of erasure for each field, a typing of each
/// hypothesis with up to three conversions, and then the check of the body by
/// [`crate::typing::check`], whose cost is the body's. So a `match` of `b`
/// branches under `n` locals costs `b` times `2n` substitutions before any body
/// is read, and a body that holds `m` matches costs `m` times that again, each
/// nested one rebuilding the context its own branch stands in.
///
/// # Invariants
///
/// Reads the table `kernel.sorts_asked` for the sort the `match` stands for.
/// Writes `kernel.refinements` for each branch, under the global being
/// checked, keeping the first answer for a body typed twice at one depth.
///
/// # Mirrors
///
/// `lus_elab::matching::inductive`, which finds the constructors that fit, the
/// branches in source order and the constructors that have none, `lang.md` 2.6.
///
/// # Called by
///
/// `crate::typing::match_type`.
pub fn type_of_match<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    id: MatchId,
    scrutinee_ty: &Value,
    at: Origin,
) -> Result<Value, Refusal> {
    let Some(data) = kernel.store.match_data(id) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let scrutinee = eval(kernel, cx.env(), data.scrutinee)?;
    let ty = whnf(kernel, scrutinee_ty)?;
    claimed(kernel, cx, &data, &ty, at)?;
    crate::quotient::respected(kernel, cx, &data, &ty, at)?;
    let asked = kernel.sorts_asked.get(&id).copied();
    match data.type_con {
        None => tuple_match(kernel, cx, &data, &scrutinee, &ty, asked, at)?,
        Some(_) => ctor_match(kernel, cx, &data, &scrutinee, &ty, asked, at)?,
    }
    eval(kernel, &cx.env().push(scrutinee), data.motive)
}

/// Checks the type of the scrutinee a `match` writes: a `match` on a proof,
/// or on a value of a type of one constructor with no field, reads from it
/// the indices it takes apart, since such a value says nothing by itself
/// (`lang.md` 1.5, 2.3, 2.6). It is a type, in the scope of the `match`,
/// that converts with `ty`, the type of the scrutinee in weak head normal
/// form. On a value of any other type it is malformed. A `match` on a proof
/// that writes none takes apart a constructor only, and waits on any other
/// proof.
fn claimed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    ty: &Value,
    at: Origin,
) -> Result<(), Refusal> {
    let Some(of) = data.of else {
        return Ok(());
    };
    let fieldless = match data.type_con {
        Some(id) => crate::claims::one_value(kernel, id),
        None => false,
    };
    if !fieldless && !crate::claims::is_claim(kernel, cx, ty)? {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    typing::is_type(kernel, &cx.erased(), of)?;
    let written = eval(kernel, cx.env(), of)?;
    if !crate::conv::conv_in(kernel, cx, &written, ty)? {
        return Err(kernel.refuse_at(of, Why::Mismatch));
    }
    Ok(())
}

// ---- the branches ---------------------------------------------------------------

/// A `match` on a value of an inductive type: the branches against the
/// constructors that fit, then each branch and the catch-all.
fn ctor_match<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    scrutinee: &Value,
    ty: &Value,
    asked: Option<SortClass>,
    at: Origin,
) -> Result<(), Refusal> {
    let Some(type_con) = data.type_con else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let ValueKind::TypeCon(found, args, ..) = ty.kind() else {
        return Err(kernel.refuse_at(data.scrutinee, Why::Mismatch));
    };
    if *found != type_con {
        return Err(kernel.refuse_at(data.scrutinee, Why::Mismatch));
    }
    let Some(ctors) = kernel
        .signature
        .type_con(type_con)
        .map(|decl| decl.ctors.clone())
    else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    claim_taken(kernel, cx, data, ty, type_con, &ctors)?;
    let branches = kernel.store.branches(data.branches).to_vec();
    let order = |ctor: CtorId| ctors.iter().position(|&each| each == ctor);
    // Each constructor the `match` omits is refuted by its trace, which
    // ends in a clash or a cycle (`lang.md` 2.6).
    let steps = kernel.store.steps(data.omitted).to_vec();
    let Some(omitted) = omitted_of(&steps) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let mut gone: Vec<CtorId> = Vec::with_capacity(omitted.len());
    for (ctor, trace) in omitted {
        if order(ctor).is_none() || gone.contains(&ctor) {
            return Err(kernel.refuse(at, Why::Coverage(ctor)));
        }
        if replay_ctor(kernel, cx, ty, ctor, trace, at)?.is_some() {
            return Err(kernel.refuse(at, Why::Coverage(ctor)));
        }
        gone.push(ctor);
    }
    // The branches name constructors the `match` does not omit, in the
    // order the type declares them, each once, and each one's trace leaves
    // it fitting.
    let mut last: Option<usize> = None;
    let mut solutions: Vec<Solution> = Vec::with_capacity(branches.len());
    for branch in &branches {
        let Some(ctor) = branch.ctor else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        let Some(place) = order(ctor) else {
            return Err(kernel.refuse(at, Why::Coverage(ctor)));
        };
        if last.is_some_and(|last| place <= last) || gone.contains(&ctor) {
            return Err(kernel.refuse(at, Why::Coverage(ctor)));
        }
        let trace = kernel.store.steps(branch.trace).to_vec();
        let Some(solution) = replay_ctor(kernel, cx, ty, ctor, &trace, at)? else {
            return Err(kernel.refuse(at, Why::Coverage(ctor)));
        };
        solutions.push(solution);
        last = Some(place);
    }
    // A constructor neither omitted nor a branch is the catch-all's; with
    // none, a catch-all can never be taken, which is an error (`lang.md`
    // 2.6). It names the last constructor that has a branch, after which the
    // catch-all stands, or the first of the type when none has one.
    let rest = ctors
        .iter()
        .find(|ctor| !gone.contains(ctor) && !branches.iter().any(|b| b.ctor == Some(**ctor)))
        .copied();
    match (rest, data.default) {
        (Some(missing), None) => return Err(kernel.refuse(at, Why::Coverage(missing))),
        (None, Some(_)) => {
            let named = branches
                .last()
                .and_then(|branch| branch.ctor)
                .or_else(|| ctors.first().copied());
            let why = named.map_or(Why::Malformed, Why::Coverage);
            return Err(kernel.refuse(at, why));
        }
        _ => {}
    }
    let params: Vec<Value> = match kernel.signature.type_con(type_con) {
        Some(decl) => {
            let count = kernel.store.telescope_len(decl.own_params) as usize;
            args.iter().take(count).cloned().collect()
        }
        None => return Err(kernel.refuse(at, Why::Malformed)),
    };
    for (branch, solution) in branches.iter().zip(solutions) {
        let taking = Taking {
            params: &params,
            scrutinee,
            ty,
            asked,
        };
        ctor_branch(kernel, cx, data, branch, &taking, solution, at)?;
    }
    if let Some(default) = data.default {
        // The catch-all takes the scrutinee as it is and refines nothing
        // (`lang.md` 2.6).
        let expected = eval(kernel, &cx.env().push(scrutinee.clone()), data.motive)?;
        let expected = asked_sort(kernel, asked, expected)?;
        typing::check(kernel, cx, default, &expected)?;
    }
    Ok(())
}

/// Rule 4 of `lang.md` 1.3: which constructor proved a claim is no data. A
/// `match` with a branch on a proof of a claim gives a claim, unless the
/// claim has at most one constructor whose fields are claims that do not
/// name it: such a proof is taken apart wherever any value is expected,
/// `Empty` refuting. `ty` is the type of the scrutinee in weak head normal
/// form, an application of `type_con`, whose constructors are `constructors`.
fn claim_taken<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    ty: &Value,
    type_con: TypeConId,
    ctors: &[CtorId],
) -> Result<(), Refusal> {
    if (data.branches.is_empty() && data.default.is_none())
        || !crate::claims::is_claim(kernel, cx, ty)?
        || anywhere(kernel, cx, ty, type_con, ctors)?
    {
        return Ok(());
    }
    let inner = cx.push(Local {
        ty: ty.clone(),
        definition: None,
    });
    let motive = eval(kernel, inner.env(), data.motive)?;
    if crate::claims::is_claim(kernel, &inner, &motive)? {
        return Ok(());
    }
    Err(kernel.refuse_at(data.scrutinee, Why::Claim))
}

/// True when a proof of `ty`, an application of `type_con`, is taken apart
/// wherever any value is expected: `type_con` has at most one constructor,
/// and each field of it is a claim, or a value an index of the result fixes,
/// whose type does not name `type_con` (rule 4 of `lang.md` 1.3).
fn anywhere<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    type_con: TypeConId,
    ctors: &[CtorId],
) -> Result<bool, Refusal> {
    let [only] = ctors else {
        return Ok(ctors.is_empty());
    };
    let (Some(decl), Some(owner)) = (
        kernel.signature.ctor(*only),
        kernel.signature.type_con(type_con),
    ) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let ValueKind::TypeCon(_, args, instance) = ty.kind() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let base = crate::eval::former_env(kernel, type_con, instance);
    let params = kernel.store.telescope_len(owner.own_params) as usize;
    let Some(params) = args.get(..params) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let Some(list) = kernel.store.telescope(decl.own_fields) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if list.iter().any(|binder| names(kernel, binder.ty, type_con)) {
        return Ok(false);
    }
    // A field an index of the result is, as written, is that index.
    let count = list.len();
    let indices = kernel.store.terms(decl.own_result_indices).to_vec();
    let fixed = |place: usize| {
        let ix = u32::try_from(count.saturating_sub(place.saturating_add(1))).unwrap_or(u32::MAX);
        indices
            .iter()
            .any(|index| kernel.store.term(*index) == Some(Term::Var(Ix(ix))))
    };
    let fixed: Vec<bool> = (0..count).map(fixed).collect();
    let fields = Telescope::of_term(base.extend(params), decl.own_fields);
    let list = binders(kernel, &fields, Origin::CHECKER)?;
    let mut inner = cx.clone();
    let mut vars = Vec::with_capacity(list.len());
    for (place, binder) in list.iter().enumerate() {
        let field = eval::binder_type(kernel, &fields, binder, &vars)?;
        if !fixed.get(place).copied().unwrap_or(false)
            && !crate::claims::is_claim(kernel, &inner, &field)?
        {
            return Ok(false);
        }
        vars.push(Value::var(inner.depth()));
        inner = inner.push(Local {
            ty: field,
            definition: None,
        });
    }
    Ok(true)
}

/// True when the term `term`, as written, names the former `type_con`.
fn names<S: Terms>(kernel: &Kernel<'_, S>, term: TermId, type_con: TypeConId) -> bool {
    let mut seen = FxSet::default();
    let mut stack = vec![term];
    while let Some(at) = stack.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(node) = kernel.store.term(at) else {
            continue;
        };
        if matches!(node, Term::TypeCon(id, _) if id == type_con) {
            return true;
        }
        if let Ok(parts) = lus_term::children::children(kernel.store, kernel.signature, node) {
            stack.extend(parts.iter().map(|part| part.term));
        }
    }
    false
}

/// The type a branch of a `match` is checked against: `expected`, its motive
/// at what the branch takes. Where the `match` stands for a sort with a
/// class, `c Type`, and its motive is a sort, the branch is checked against
/// that sort (`lang.md` 1.3, rule 2): the type it gives is of a class the
/// sort holds, whatever the other branches give.
fn asked_sort<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    asked: Option<SortClass>,
    expected: Value,
) -> Result<Value, Refusal> {
    let Some(asked) = asked else {
        return Ok(expected);
    };
    let normal = whnf(kernel, &expected)?;
    Ok(match normal.kind() {
        ValueKind::Sort(level, _) => Value::new(ValueKind::Sort(*level, asked)),
        _ => expected,
    })
}

/// What every branch of one `match` on a constructor takes apart.
struct Taking<'t> {
    /// The parameters of the scrutinee's type.
    params: &'t [Value],
    /// The scrutinee, in the context of the `match`.
    scrutinee: &'t Value,
    /// Its type in weak head normal form.
    ty: &'t Value,
    /// The class of the sort the `match` stands for, where one is asked.
    asked: Option<SortClass>,
}

/// One branch of a constructor: its body, under the fields and its
/// hypotheses, with the context refined by what the unification bound,
/// against the motive at the constructor applied to the parameters and the
/// fields. Where the unification stopped at an open equation, the scrutinee
/// is not refined to the constructor, and the body has the motive at the
/// scrutinee (`lang.md` 2.6).
fn ctor_branch<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    branch: &BranchData,
    taking: &Taking<'_>,
    solution: Solution,
    at: Origin,
) -> Result<(), Refusal> {
    let Taking {
        params,
        scrutinee,
        ty,
        asked,
    } = *taking;
    let Some(ctor) = branch.ctor else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let instance = match ty.kind() {
        ValueKind::TypeCon(_, _, instance) => instance.clone(),
        _ => None,
    };
    let (piece, list) = ctor_piece(kernel, ctor, (params, &instance), solution, at)?;
    // A branch may name fewer fields than the constructor has, and the
    // declared names stand in; it never names more.
    if branch.names.len() as usize > list.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let depth = cx.depth();
    let Parted {
        outer,
        list,
        fields,
        map,
        before,
        scope_fields,
        taken,
        open,
        bound,
    } = part(kernel, cx, data, scrutinee, piece, list, at)?;
    let stuck = !open.is_empty();
    let bound = bound.map(|forms| Bound {
        forms,
        taken: taken.clone(),
        depth,
    });
    learned(kernel, branch.body, depth, &map);
    let scrutinee_now = eval::substitute(kernel, scrutinee, &map)?;
    let at_motive = if stuck {
        scrutinee_now.clone()
    } else {
        taken.clone()
    };
    let expected = eval(kernel, &outer.env().push(at_motive), data.motive)?;
    // The hypotheses are read before the branch refines the scrutinee, so
    // one that names it speaks of the value it had (`lang.md` 2.6).
    let scope = refine(kernel, cx, &before)?;
    let scope = bind_fields(kernel, cx, data, scrutinee, scope, &list, scope_fields)?;
    let had = eval::substitute(kernel, scrutinee, &before)?;
    let inner = bind_fields(kernel, cx, data, scrutinee, outer, &list, fields)?;
    let owed: Vec<Owed> = if stuck {
        // A hypothesis equates two values of one type, so an equation left
        // whose two sides have types that do not convert is dropped
        // (`lang.md` 2.6).
        let top = Lvl(depth.0.saturating_add(count(list.len())));
        let mut owed = Vec::with_capacity(open.len());
        for equation in open {
            if let Some((left_ty, right_ty)) = &equation.types
                && !crate::conv::conv(kernel, top, left_ty, right_ty)?
            {
                continue;
            }
            owed.push(Owed {
                ty: None,
                left: equation.left,
                right: equation.right,
            });
        }
        owed
    } else {
        vec![Owed {
            ty: Some(eval::substitute(kernel, ty, &before)?),
            left: had,
            right: taken,
        }]
    };
    let inner = hypotheses(kernel, &scope, &inner, branch.hypotheses, owed, at)?;
    let expected = asked_sort(kernel, asked, expected)?;
    check_body(kernel, &inner, branch.body, &expected, bound)
}

/// Checks the body of a branch against `expected`, with the value of the
/// binding it defines, if any, read as its constructor while it does
/// (`lang.md` 2.6, 2.7).
fn check_body<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    inner: &Context,
    body: TermId,
    expected: &Value,
    bound: Option<Bound>,
) -> Result<(), Refusal> {
    let Some(bound) = bound else {
        return typing::check(kernel, inner, body, expected);
    };
    kernel.cache.bound_values.push(bound);
    let checked = typing::check(kernel, inner, body, expected);
    kernel.cache.bound_values.pop();
    checked
}

/// One hypothesis a branch owes: `Equal(ty, left, right)`. An index equation
/// leaves the type out; its sides decide it, since such a hypothesis is
/// typed.
struct Owed {
    ty: Option<Value>,
    left: Value,
    right: Value,
}

/// The context `cx` of a branch's body with its hypotheses bound after it,
/// erased binders with no definition, once each is exactly the `Equal` the
/// branch owes, in order (`lang.md` 2.6). Each is read in `scope`, the scope
/// of the `match` with the fields of the branch, before the branch refines
/// the scrutinee, so a binding it names is the value the binding had there;
/// the levels of the two contexts are the same. In the body it is read as
/// every type there is, under what the branch defines, so a binding the
/// branch refines is its constructor in it too. A hypothesis that owes
/// `Equal(e, .C(fields))` has `e` typed as written and the rest read by its
/// value: the type of `e` and `.C` at the fields were found with the
/// `match`. An index equation states a type no part of the `match` gives,
/// so it is typed whole. A hypothesis of another type is `Why::Mismatch` at
/// its type; one too many or too few is `Why::Malformed` at `at`.
fn hypotheses<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    scope: &Context,
    cx: &Context,
    telescope: TelescopeId,
    owed: Vec<Owed>,
    at: Origin,
) -> Result<Context, Refusal> {
    let Some(list) = kernel.store.telescope(telescope) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let list = list.to_vec();
    // With no `Equal` in the program no hypothesis can be stated, and a branch
    // owes none.
    let Some(eq) = kernel.signature.builtins().type_con(Known::PreludeEqual) else {
        if list.is_empty() {
            return Ok(cx.clone());
        }
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if list.len() != owed.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let mut inner = cx.clone();
    let mut read = scope.clone();
    for (binder, owed) in list.iter().zip(owed) {
        // The side the scrutinee stands on is typed as written: a call that
        // is no term evaluates to a call as a term does, and only its typing
        // refuses it in a type (rule 6 of `lang.md` 1.3). The rest is read
        // by its value, which converts with what the `match` typed.
        match (&owed.ty, scrutinee_side(kernel, binder.ty, eq)) {
            (Some(expected), Some(side)) => typing::check(kernel, &read.erased(), side, expected)?,
            _ => {
                typing::is_type(kernel, &read.erased(), binder.ty)?;
            }
        }
        let ty = eval(kernel, read.env(), binder.ty)?;
        let normal = whnf(kernel, &ty)?;
        let depth = read.depth();
        let holds = match normal.kind() {
            ValueKind::TypeCon(id, args, ..) if *id == eq => match args.as_slice() {
                [of, left, right] => {
                    let same_type = match &owed.ty {
                        Some(expected) => crate::conv::conv(kernel, depth, of, expected)?,
                        None => true,
                    };
                    same_type
                        && crate::conv::conv(kernel, depth, left, &owed.left)?
                        && crate::conv::conv(kernel, depth, right, &owed.right)?
                }
                _ => false,
            },
            _ => false,
        };
        if !holds {
            return Err(kernel.refuse_at(binder.ty, Why::Mismatch));
        }
        let in_body = eval(kernel, inner.env(), binder.ty)?;
        read = read.push(Local {
            ty,
            definition: None,
        });
        inner = inner.push(Local {
            ty: in_body,
            definition: None,
        });
    }
    Ok(inner)
}

/// The term `e` of a hypothesis written `Equal(T, e, c)`, or `None` when the
/// hypothesis is written as anything else.
fn scrutinee_side<S: Terms>(
    kernel: &Kernel<'_, S>,
    hypothesis: TermId,
    eq: TypeConId,
) -> Option<TermId> {
    let store = kernel.store;
    let Some(Term::App(head, args)) = store.term(hypothesis) else {
        return None;
    };
    match (store.term(head), store.terms(args)) {
        (Some(Term::TypeCon(id, ..)), &[_, side, _]) if id == eq => Some(side),
        _ => None,
    }
}

/// The proofs a branch taken on a constructor gives its hypotheses, under
/// `env`, the environment of the `match` with the fields after it: each is
/// `refl`, since a value that reduced to the constructor is equal to it,
/// and its type's indices are the constructor's. A hypothesis whose type is
/// not an `Equal` is `Why::Malformed` at `at`.
///
/// # Cost
///
/// Linear in the hypotheses: for each, one evaluation of its type under the
/// proofs before it and one `whnf`. Nothing is kept.
///
/// # Mirrors
///
/// `lus_core::eval::branch_proofs`, the proofs a branch taken on a
/// constructor gives its hypotheses, each the only constructor of its equality
/// type, `lang.md` 2.6.
///
/// # Called by
///
/// [`crate::eval::take_apart`], `crate::strict::Machine::take_apart`.
pub(crate) fn proofs<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    env: &Env,
    telescope: TelescopeId,
    at: Origin,
) -> Result<Vec<Value>, Refusal> {
    let store = kernel.store;
    let Some(list) = store.telescope(telescope) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    if list.is_empty() {
        return Ok(Vec::new());
    }
    let eq = kernel.signature.builtins().type_con(Known::PreludeEqual);
    let refl = eq
        .and_then(|eq| kernel.signature.type_con(eq))
        .and_then(|decl| decl.ctors.first().copied());
    let (Some(eq), Some(refl)) = (eq, refl) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    // `refl` takes the type and the left side, its two parameters, and no
    // field.
    if ctor_shape(kernel, refl) != Some((2, 0)) {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let mut env = env.clone();
    let mut out = Vec::with_capacity(list.len());
    for binder in list {
        let ty = eval(kernel, &env, binder.ty)?;
        let ty = whnf(kernel, &ty)?;
        let proof = match ty.kind() {
            ValueKind::TypeCon(id, args, ..) if *id == eq => match args.as_slice() {
                [of, left, _] => Value::new(ValueKind::ctor(refl, few![of.clone(), left.clone()])),
                _ => return Err(kernel.refuse(at, Why::Malformed)),
            },
            _ => return Err(kernel.refuse(at, Why::Malformed)),
        };
        env = env.push(proof.clone());
        out.push(proof);
    }
    Ok(out)
}

/// True when the scrutinee is a name, or a path of one, that is no value in
/// hand: a name held at `ghost` or `tracked`, or a field of one that is not in
/// the program. Nothing a pattern binds from it is in the program (rule 5 of
/// `lang.md` 1.3), so each field it binds is held at `ghost` and is no value in
/// hand either (2.10). Any other scrutinee is read by its fields alone.
fn held_at_zero<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    scrutinee: &Value,
) -> Result<bool, Refusal> {
    let normal = whnf(kernel, scrutinee)?;
    let ValueKind::Var(_, spine) = normal.kind() else {
        return Ok(false);
    };
    if !spine.iter().all(|elim| matches!(elim, Elim::Proj(_))) {
        return Ok(false);
    }
    Ok(!crate::cells::in_hand(kernel, cx, &normal)?)
}

/// A `match` on a tuple: one branch, which binds every field, checked against
/// the motive at the tuple of its fields.
fn tuple_match<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    scrutinee: &Value,
    ty: &Value,
    asked: Option<SortClass>,
    at: Origin,
) -> Result<(), Refusal> {
    let ValueKind::TupleTy(telescope, _) = ty.kind() else {
        return Err(kernel.refuse_at(data.scrutinee, Why::Mismatch));
    };
    let branches = kernel.store.branches(data.branches).to_vec();
    // A catch-all takes the tuple as it is, binds no field and refines
    // nothing (`lang.md` 2.6).
    if let ([], Some(default)) = (branches.as_slice(), data.default) {
        let expected = eval(kernel, &cx.env().push(scrutinee.clone()), data.motive)?;
        let expected = asked_sort(kernel, asked, expected)?;
        return typing::check(kernel, cx, default, &expected);
    }
    let ([branch], None) = (branches.as_slice(), data.default) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let list = binders(kernel, telescope, at)?;
    // The body stands under one variable for each name, so the names are
    // exactly the fields of the tuple.
    if branch.ctor.is_some() || branch.names.len() as usize != list.len() {
        return Err(kernel.refuse(at, Why::Malformed));
    }
    let depth = cx.depth();
    let piece = Piece::Tuple(telescope);
    let Parted {
        outer,
        list,
        fields,
        map,
        before,
        scope_fields,
        taken: tuple,
        bound,
        ..
    } = part(kernel, cx, data, scrutinee, piece, list, at)?;
    let bound = bound.map(|forms| Bound {
        forms,
        taken: tuple.clone(),
        depth,
    });
    learned(kernel, branch.body, depth, &map);
    let expected = eval(kernel, &outer.env().push(tuple.clone()), data.motive)?;
    // The hypothesis is read before the branch refines the scrutinee
    // (`lang.md` 2.6).
    let owed = vec![Owed {
        ty: Some(eval::substitute(kernel, ty, &before)?),
        left: eval::substitute(kernel, scrutinee, &before)?,
        right: tuple,
    }];
    let scope = refine(kernel, cx, &before)?;
    let scope = bind_fields(kernel, cx, data, scrutinee, scope, &list, scope_fields)?;
    let inner = bind_fields(kernel, cx, data, scrutinee, outer, &list, fields)?;
    let inner = hypotheses(kernel, &scope, &inner, branch.hypotheses, owed, at)?;
    let expected = asked_sort(kernel, asked, expected)?;
    check_body(kernel, &inner, branch.body, &expected, bound)
}

/// What a branch takes the scrutinee apart into.
enum Piece<'t> {
    /// A constructor: the parameters of the scrutinee's type, the telescope
    /// of the constructor's fields, and what the unification of its indices
    /// left.
    Ctor {
        ctor: CtorId,
        params: &'t [Value],
        fields: TelescopeId,
        solution: Solution,
        /// The instance of the scrutinee's type: the fields stand at its
        /// levels (`lang.md` 1.4).
        instance: crate::value::Instance,
    },
    /// The fields of a tuple, by the telescope of its type.
    Tuple(&'t Telescope),
}

/// What a branch that takes the scrutinee apart binds and defines, before
/// its fields stand in the context.
struct TakenApart {
    /// The telescope of the fields: a constructor's under the parameters as
    /// the branch reads them, or the tuple type's.
    telescope: Telescope,
    /// Each field: what the unification bound it to, or the variable at its
    /// level right after the context.
    fields: Vec<Value>,
    /// What the branch defines: the locals and the fields the unification
    /// bound, the fields of a binding, and the scrutinee.
    map: BTreeMap<Lvl, Value>,
    /// The same, but for the scrutinee: the scope the hypotheses of the
    /// branch are read in (`lang.md` 2.6).
    before: BTreeMap<Lvl, Value>,
    /// The constructor applied to the parameters and the fields, or the
    /// tuple of the fields.
    taken: Value,
    /// The equations the unification of the indices left open, in order.
    /// Where one is, the scrutinee is not refined.
    open: Vec<Equation>,
    /// The value of a binding the branch defines as its constructor, where
    /// that value computes to no constructor: as evaluated, and in weak head
    /// normal form.
    bound: Option<[Value; 2]>,
}

/// What a branch that takes the scrutinee apart into `piece`, of `length`
/// fields, binds and defines (`lang.md` 2.6, 2.7). Typing and every walk
/// over a checked body read a branch by it, so they read it alike.
fn take_apart<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    scrutinee: &Value,
    piece: Piece<'_>,
    length: usize,
    at: Origin,
) -> Result<TakenApart, Refusal> {
    let depth = cx.depth();
    let level = |number: usize| Lvl(depth.0.saturating_add(count(number)));
    let mut map: BTreeMap<Lvl, Value> = BTreeMap::new();
    let tuple = matches!(piece, Piece::Tuple(_));
    let (telescope, fields, mut taken, open) = match piece {
        Piece::Ctor {
            ctor,
            params,
            fields: field_telescope,
            solution,
            instance,
        } => {
            map.extend(solution.bindings);
            let fields: Vec<Value> = fresh(depth, length)
                .into_iter()
                .enumerate()
                .map(|(number, var)| map.get(&level(number)).cloned().unwrap_or(var))
                .collect();
            let mut params_now = Vec::with_capacity(params.len());
            for param in params {
                params_now.push(eval::substitute(kernel, param, &map)?);
            }
            let Some(former) = kernel.signature.ctor(ctor).map(|decl| decl.type_con) else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            let base = eval::former_env(kernel, former, &instance);
            let telescope = Telescope::of_term(base.extend(&params_now), field_telescope);
            let mut args = params_now;
            args.extend(fields.iter().cloned());
            let head = Value::new(ValueKind::Ctor(ctor, Few::new(), instance));
            let taken = eval::apply(kernel, &head, args, at)?;
            (telescope, fields, taken, solution.open)
        }
        Piece::Tuple(telescope) => {
            let fields = fresh(depth, length);
            let taken = Value::new(ValueKind::Tuple(fields.clone().into()));
            (telescope.clone(), fields, taken, Vec::new())
        }
    };
    let stuck = !open.is_empty();
    // A scrutinee that is a binding of a constructor application or of a
    // tuple (`lang.md` 2.7) is not defined again: the branch takes its
    // fields to be the parts of that value. A name an enclosing branch
    // refined reduces to a constructor too, but there the fields stay free
    // (`lang.md` 2.6). Where the pattern is another constructor the branch
    // cannot run, and the scrutinee is defined as below.
    let mut known = false;
    let binding = !stuck && is_binding(kernel, cx, data);
    let mut bound = None;
    if binding {
        let value = whnf(kernel, scrutinee)?;
        // The value of a binding is read as the constructor, whether the
        // program named it or the checker bound a scrutinee that is no name
        // (`lang.md` 2.6).
        bound = Some([scrutinee.clone(), value.clone()]);
        if tuple {
            if let ValueKind::Tuple(elements) = value.kind()
                && elements.len() == length
            {
                known = true;
                for (number, element) in elements.iter().enumerate() {
                    bind(kernel, &mut map, level(number), element.clone())?;
                }
                taken = eval::substitute(kernel, &taken, &map)?;
            }
        } else {
            let limit = level(length);
            let solvable = |lvl: Lvl| lvl >= depth && lvl < limit;
            let value = eval::substitute(kernel, &value, &map)?;
            if let Unified::Solved(found) =
                unify(kernel, limit, vec![(value, taken.clone())], &solvable)?
                && found.open.is_empty()
            {
                known = true;
                for (lvl, value) in found.bindings {
                    bind(kernel, &mut map, lvl, value)?;
                }
                taken = eval::substitute(kernel, &taken, &map)?;
            }
        }
    }
    // The scrutinee is what the branch takes for the extent of the branch,
    // when it is a variable of the context: a binding teaches the checker
    // that `v` is its constructor applied to its fields (`lang.md` 2.10).
    // Not where an equation stayed open: the two have types with different
    // indices.
    let before = map.clone();
    if !stuck && !known {
        define_scrutinee(kernel, cx, data, scrutinee, &taken, &mut map)?;
    }
    Ok(TakenApart {
        telescope,
        fields,
        map,
        before,
        taken,
        open,
        bound: bound.filter(|_| !known),
    })
}

/// The piece a branch of the constructor `ctor` takes apart, of a type with
/// the parameters `params`, and the binders of its fields.
fn ctor_piece<'t, S: Terms>(
    kernel: &Kernel<'_, S>,
    ctor: CtorId,
    (params, instance): (&'t [Value], &crate::value::Instance),
    solution: Solution,
    at: Origin,
) -> Result<(Piece<'t>, Vec<Binder>), Refusal> {
    let Some(fields) = kernel.signature.ctor(ctor).map(|decl| decl.own_fields) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let list = binders(kernel, &Telescope::of_term(Env::new(), fields), at)?;
    let piece = Piece::Ctor {
        ctor,
        params,
        fields,
        solution,
        instance: instance.clone(),
    };
    Ok((piece, list))
}

/// A branch that takes the scrutinee apart: the context around the `match`
/// as the branch reads it, and the fields it binds after it.
struct Parted {
    /// The context around the `match`, refined by what the branch defines.
    outer: Context,
    /// The binders of the fields, as the constructor or the tuple type
    /// declares them.
    list: Vec<Binder>,
    /// Each field, typed in the branch.
    fields: Vec<BranchField>,
    /// What the branch defines, as [`TakenApart`] says.
    map: BTreeMap<Lvl, Value>,
    /// What it defines before it refines the scrutinee, and each field typed
    /// there: the scope of the hypotheses of the branch (`lang.md` 2.6).
    before: BTreeMap<Lvl, Value>,
    scope_fields: Vec<BranchField>,
    /// The constructor applied to the parameters and the fields, or the
    /// tuple of the fields.
    taken: Value,
    /// The equations the unification of the indices left open, in order.
    open: Vec<Equation>,
    /// The value of a binding the branch defines, as [`TakenApart`] says.
    bound: Option<[Value; 2]>,
}

/// What a branch that takes the scrutinee apart into `piece`, whose fields
/// are bound by `list`, stands under (`lang.md` 2.6, 2.7): the context
/// refined by what it defines, and the type and the value of each field
/// there. Typing and every walk over a checked body read a branch by it.
fn part<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    scrutinee: &Value,
    piece: Piece<'_>,
    list: Vec<Binder>,
    at: Origin,
) -> Result<Parted, Refusal> {
    let TakenApart {
        telescope,
        fields: values,
        map,
        before,
        taken,
        open,
        bound,
    } = take_apart(kernel, cx, data, scrutinee, piece, list.len(), at)?;
    let outer = refine(kernel, cx, &map)?;
    let depth = cx.depth();
    let mut fields = Vec::with_capacity(list.len());
    let mut scope_fields = Vec::with_capacity(list.len());
    for (number, binder) in list.iter().enumerate() {
        let earlier = values.get(..number).unwrap_or(&[]);
        let ty = eval::binder_type(kernel, &telescope, binder, earlier)?;
        let lvl = Lvl(depth.0.saturating_add(count(number)));
        fields.push(BranchField {
            written: binder.written,
            ty: eval::substitute(kernel, &ty, &map)?,
            definition: map.get(&lvl).cloned(),
        });
        scope_fields.push(BranchField {
            written: binder.written,
            ty: eval::substitute(kernel, &ty, &before)?,
            definition: before.get(&lvl).cloned(),
        });
    }
    Ok(Parted {
        outer,
        list,
        fields,
        map,
        before,
        scope_fields,
        taken,
        open,
        bound,
    })
}

/// The context of a branch that typing checks: `outer`, then each field of
/// `fields`, bound by `list`, refined where the branch knows its value.
fn bind_fields<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    scrutinee: &Value,
    outer: Context,
    list: &[Binder],
    fields: Vec<BranchField>,
) -> Result<Context, Refusal> {
    let depth = cx.depth();
    let whole = holding(kernel, cx, scrutinee)?;
    let mut inner = outer;
    for (binder, field) in list.iter().zip(fields) {
        // A field is held as the table of `lang.md` 2.4 says for the class of
        // the value it is read off. A name of a field that is erased, of a
        // match that is, or of a value held at `ghost` is held at `ghost`: it names
        // no value in hand (2.10, rule 5 of 1.3). In a value held `tracked`
        // a field of class `free` is only mentioned, held at `ghost`, and one of
        // class `linear` is held `tracked` in its turn.
        let (zero, tracked) = match whole {
            Class::Zero => (true, false),
            Class::Tracked => {
                match class::field_held(kernel, &inner, Class::Tracked, binder.written, &field.ty)?
                {
                    Class::Tracked => (false, true),
                    Class::Zero | Class::One | Class::Many => (true, false),
                }
            }
            Class::One | Class::Many => (
                crate::size::is_erased(kernel, &inner, binder, &field.ty)?,
                false,
            ),
        };
        let lvl = inner.depth();
        let defined = field.definition.is_some();
        let local = Local {
            ty: field.ty,
            definition: field.definition,
        };
        // A pattern on a closed value binds closed names (`lang.md` 2.15).
        inner = inner.push_as(local, Closedness::As(data.scrutinee, depth));
        if zero {
            inner = inner.last_held_at_zero();
        }
        if tracked {
            inner = inner.last_held_tracked();
        }
        if defined {
            inner = inner.with_refined([lvl]);
        }
    }
    Ok(inner)
}

/// The class the scrutinee `scrutinee` of a `match` in `cx` is held at, as
/// the table of `lang.md` 2.4 reads it: `ghost` in an erased position or where
/// it names no value in hand, `tracked` in a tracked position or where it
/// is read off a local held `tracked`, and in the program otherwise.
fn holding<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    scrutinee: &Value,
) -> Result<Class, Refusal> {
    match cx.position() {
        Position::Erased => return Ok(Class::Zero),
        Position::Tracked => return Ok(Class::Tracked),
        Position::Runtime => {}
    }
    let normal = whnf(kernel, scrutinee)?;
    if let ValueKind::Var(lvl, spine) = normal.kind()
        && cx.tracked_at(*lvl)
        && spine.iter().all(|elim| matches!(elim, Elim::Proj(_)))
    {
        return Ok(Class::Tracked);
    }
    if held_at_zero(kernel, cx, scrutinee)? {
        return Ok(Class::Zero);
    }
    Ok(Class::One)
}

/// True when the scrutinee is a local that a binding gave its value, and no
/// branch refined: the one `match` where the fields of a pattern are the
/// parts of that value (`lang.md` 2.7). A name a branch refined has a value
/// too, and there the fields stay free (`lang.md` 2.6).
fn is_binding<S: Terms>(kernel: &Kernel<'_, S>, cx: &Context, data: &MatchData) -> bool {
    let Some(Term::Var(ix)) = kernel.store.term(data.scrutinee) else {
        return false;
    };
    let Some(lvl) = Lvl::of_index(cx.depth(), ix) else {
        return false;
    };
    !cx.refined(lvl)
        && cx
            .at_level(lvl)
            .is_some_and(|local| local.definition.is_some())
}

/// Keeps what a branch defines, for the rules of recursion: a variable made
/// equal to a piece of a parameter is a piece of it (`lang.md` 2.6, 2.8).
/// A branch typed twice at one depth keeps what it learned first.
fn learned<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    body: TermId,
    depth: Lvl,
    map: &BTreeMap<Lvl, Value>,
) {
    if map.is_empty() {
        return;
    }
    let found = map
        .iter()
        .map(|(lvl, value)| (*lvl, value.clone()))
        .collect();
    kernel
        .refinements
        .entry((kernel.global, body, depth))
        .or_insert(found);
}

/// Adds to `map` the definition of the scrutinee as `taken`, when the
/// scrutinee is a local of the context that no enclosing branch defined: a
/// variable, or a binding, such as the one with no name that a scrutinee
/// which is not a name becomes (`lang.md` 2.6). Each branch refines it to the
/// constructor it takes.
fn define_scrutinee<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    scrutinee: &Value,
    taken: &Value,
    map: &mut BTreeMap<Lvl, Value>,
) -> Result<(), Refusal> {
    let named = match kernel.store.term(data.scrutinee) {
        Some(Term::Var(ix)) => Lvl::of_index(cx.depth(), ix),
        _ => None,
    };
    // A local an enclosing branch defined stands for that value in the whole
    // context, so a second `match` on it defines nothing: the hypothesis of
    // the branch speaks of the value it had (`lang.md` 2.6). Defining it
    // again would make it one value in the terms read after and another in
    // the types read before.
    if named.is_some_and(|lvl| cx.refined(lvl)) {
        return Ok(());
    }
    let bare = match scrutinee.kind() {
        ValueKind::Var(lvl, spine) if spine.is_empty() => Some(*lvl),
        _ => None,
    };
    let Some(lvl) = named.or(bare) else {
        return Ok(());
    };
    if lvl >= cx.depth() || map.contains_key(&lvl) {
        return Ok(());
    }
    let taken = eval::substitute(kernel, taken, map)?;
    bind(kernel, map, lvl, taken)
}

/// The context `cx` with the locals of `map` defined to what it gives them,
/// and every other type and definition read again under those definitions.
///
/// # Cost
///
/// One substitution of the type and the definition of every local, which
/// skips a value that mentions no local of `map`. The locals before the
/// first one that changes are shared with `cx`; each one from there on is
/// pushed again.
fn refine<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    map: &BTreeMap<Lvl, Value>,
) -> Result<Context, Refusal> {
    let depth = cx.depth();
    // A local that an earlier branch defined may mention variables bound
    // after it (its fields), so every local is read again, not only the ones
    // after the lowest bound level.
    if !map.keys().any(|lvl| *lvl < depth) {
        return Ok(cx.clone());
    }
    // One substitution reads every local, so what two locals share is read
    // once and they share it after. The locals before the first one it
    // changes are those of `cx`, and are kept as they are, untracked as a
    // local pushed again is.
    let mut under = eval::Substituting::new(map);
    let mut refined: Option<Context> = None;
    for level in 0..depth.0 {
        let Some(local) = cx.at_level(Lvl(level)).cloned() else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let ty = under.value(kernel, &local.ty)?;
        let definition = match (map.get(&Lvl(level)), &local.definition) {
            (Some(value), _) => Some(value.clone()),
            (None, Some(value)) => Some(under.value(kernel, value)?),
            (None, None) => None,
        };
        let same = !map.contains_key(&Lvl(level))
            && ty.same(&local.ty)
            && match (&definition, &local.definition) {
                (Some(now), Some(before)) => now.same(before),
                (None, None) => true,
                _ => false,
            };
        refined = Some(match refined {
            Some(made) => made.push(Local { ty, definition }),
            None if same => continue,
            None => {
                let mut kept = cx.first_locals(Lvl(level));
                for below in 0..level {
                    kept = kept.untracked(Lvl(below));
                }
                kept.push(Local { ty, definition })
            }
        });
    }
    let refined = refined.unwrap_or_else(|| {
        (0..depth.0).fold(cx.first_locals(depth), |kept, below| {
            kept.untracked(Lvl(below))
        })
    });
    // What an enclosing branch defined stays defined, and what this one
    // defines joins it.
    let defined = (0..depth.0)
        .map(Lvl)
        .filter(|lvl| cx.refined(*lvl) || map.contains_key(lvl));
    Ok(refined.closedness_of(cx).with_refined(defined))
}

/// What a branch that takes the scrutinee apart stands under, for a walk
/// of a term that typing accepted.
///
/// # Invariants
///
/// `outer` stands at the depth of the context around the `match`; the fields
/// are at the levels after it, in the order the constructor or tuple type
/// declares them, and each field's type is read in `outer`.
pub struct BranchScope {
    /// The context around the `match`, as the branch reads it.
    pub outer: Context,
    /// The fields the branch binds after it, in order.
    pub fields: Vec<BranchField>,
}

/// One field a branch binds: the mark written on it, its type in the
/// branch, and its value when the branch knows it.
pub struct BranchField {
    /// The mark the constructor or the tuple type writes on it.
    pub written: Written,
    /// Its type in the branch.
    pub ty: Value,
    /// Its value, where the branch knows it.
    pub definition: Option<Value>,
}

/// The scope of a branch that takes the scrutinee apart (`lang.md` 2.6).
/// The equalities between the indices of the scrutinee's type and the ones
/// of the constructor are applied to the whole context, and the scrutinee,
/// when it is a local, is the constructor of its fields there: a type that
/// is a `match` on it computes. Where an equation stayed open the scrutinee
/// is not refined. A local that a binding gave a value of that constructor
/// is not defined again: the fields are the parts of that value (2.7).
/// `ty` is the scrutinee's type in weak head normal form, and `taking` the
/// constructor with the parameters of its type, or `None` for a tuple.
///
/// # Cost
///
/// Evaluates the scrutinee, unifies the constructor once (see [`fits`]), takes
/// the scrutinee apart, and rebuilds the context with [`refine`], reading the
/// type and the definition of every local of `cx` once and pushing again those
/// from the first one the branch changes. It then reads the
/// type of each field twice, under the bindings of the branch and before them.
/// Nothing is kept, so every walk that opens a branch pays this again.
///
/// # Mirrors
///
/// `lus_core::check::typing::enter_branch_at`, the scope of a branch that
/// takes the scrutinee apart: its fields, what the unification of the indices
/// defines, and the definition of the scrutinee, `lang.md` 2.6. The core pushes
/// the definitions on a stack and pops them when the branch ends; this builds a
/// new context.
///
/// # Called by
///
/// [`open_branch`].
pub(crate) fn branch_scope<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    ty: &Value,
    (taking, trace): (Option<(CtorId, &[Value])>, &[Step]),
    at: Origin,
) -> Result<BranchScope, Refusal> {
    let scrutinee = eval(kernel, cx.env(), data.scrutinee)?;
    let (piece, list) = match (taking, ty.kind()) {
        (Some((ctor, params)), ValueKind::TypeCon(_, _, instance)) => {
            let Some(solution) = replay_ctor(kernel, cx, ty, ctor, trace, at)? else {
                return Err(kernel.refuse(at, Why::Malformed));
            };
            ctor_piece(kernel, ctor, (params, instance), solution, at)?
        }
        (None, ValueKind::TupleTy(telescope, _)) => {
            (Piece::Tuple(telescope), binders(kernel, telescope, at)?)
        }
        _ => return Err(kernel.refuse(at, Why::Malformed)),
    };
    let Parted { outer, fields, .. } = part(kernel, cx, data, &scrutinee, piece, list, at)?;
    Ok(BranchScope { outer, fields })
}

/// The trace the checker wrote for the branch of `ctor` in `data`.
fn stored_trace<S: Terms>(
    kernel: &Kernel<'_, S>,
    data: &MatchData,
    taking: Option<(CtorId, &[Value])>,
    at: Origin,
) -> Result<Vec<Step>, Refusal> {
    let Some((ctor, _)) = taking else {
        return Ok(Vec::new());
    };
    kernel
        .store
        .branches(data.branches)
        .iter()
        .find(|branch| branch.ctor == Some(ctor))
        .map(|branch| kernel.store.steps(branch.trace).to_vec())
        .ok_or_else(|| kernel.refuse(at, Why::Malformed))
}

/// The scope of a branch of a checked `match`, read again where the context
/// knows more than the body that was checked: at an instance, where a key or
/// a `Type` binder is defined as its value (`lang.md` 2.15). `trace` is a
/// trace of the constructor against `ty` in this context, which the caller
/// wrote: the one the checker wrote was read where those locals were
/// variables, and a step that solves one no longer holds. `None` when the
/// trace ends in a `Clash` or a `Cycle`, so no value takes the branch. `ty`
/// and `taking` are as [`branch_scope`] reads them.
///
/// # Cost
///
/// One replay of `trace`, then one [`branch_scope`], which replays it again.
///
/// # Called by
///
/// `lus_backend::lower::erase::Scope::enter_branch`.
pub fn enter_branch<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    ty: &Value,
    (taking, trace): (Option<(CtorId, &[Value])>, &[Step]),
    at: Origin,
) -> Result<Option<BranchScope>, Refusal> {
    if let (Some((ctor, _)), ValueKind::TypeCon(..)) = (taking, ty.kind())
        && replay_ctor(kernel, cx, ty, ctor, trace, at)?.is_none()
    {
        return Ok(None);
    }
    branch_scope(kernel, cx, data, ty, (taking, trace), at).map(Some)
}

/// How many equations the list holds once `trace` is replayed for `ctor`
/// against `ty` in `cx`, the ones an `Inject` gave included; `None` where
/// the trace omits the constructor. A step that does not hold is a refusal.
/// A caller that writes a trace step by step reads here the numbers the
/// equations of its last `Inject` took.
///
/// # Cost
///
/// One [`replay_ctor`].
pub fn listed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    ctor: CtorId,
    trace: &[Step],
) -> Result<Option<usize>, Refusal> {
    Ok(replay_ctor(kernel, cx, ty, ctor, trace, Origin::CHECKER)?.map(|solution| solution.listed))
}

/// What a walk reads of one field a branch binds, in the context before it:
/// how the field is closed there, and what the walk keeps of it.
pub(crate) type FieldReader<'f, T, S> =
    dyn FnMut(&mut Kernel<'_, S>, &Context, &BranchField) -> Result<(Closedness, T), Refusal> + 'f;

/// The context of a branch that takes the scrutinee apart, for a walk over
/// a checked body: the one `branch_scope` gives, then each field, refined
/// where the branch knows its value. `each` reads a field in the context
/// before it, and says how the field is closed there and what the walk
/// keeps of it.
///
/// # Cost
///
/// One [`branch_scope`], with its rebuild of the whole context, then a call of
/// `each` and one push of a local for each field. Called once for each branch
/// of each `match` by every walk that opens branches, so a body with `m`
/// matches of `b` branches under `n` locals costs `m` times `b` times `n` in
/// each of those walks.
///
/// # Mirrors
///
/// `lus_core::check::typing::enter_branch_at`, the scope a walk over a
/// checked body reads a branch in, `lang.md` 2.6.
///
/// # Called by
///
/// `crate::atomic::Walk::branch`, `crate::marks::Walk::open_branch`.
pub(crate) fn open_branch<T, S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    data: &MatchData,
    ty: &Value,
    taking: Option<(CtorId, &[Value])>,
    at: Origin,
    each: &mut FieldReader<'_, T, S>,
) -> Result<(Context, Vec<T>), Refusal> {
    let trace = stored_trace(kernel, data, taking, at)?;
    let branch = branch_scope(kernel, cx, data, ty, (taking, &trace), at)?;
    let mut inner = branch.outer;
    let mut kept = Vec::with_capacity(branch.fields.len());
    for field in branch.fields {
        let (closedness, keep) = each(kernel, &inner, &field)?;
        kept.push(keep);
        let lvl = inner.depth();
        let defined = field.definition.is_some();
        let local = Local {
            ty: field.ty,
            definition: field.definition,
        };
        inner = inner.push_as(local, closedness);
        if defined {
            inner = inner.with_refined([lvl]);
        }
    }
    Ok((inner, kept))
}

/// What `reached` gives.
///
/// # Invariants
///
/// `constructors` is in the order the type declares its constructors, each at most
/// once. `params` are the first arguments of the type, as many as the former
/// has parameters.
pub(crate) struct Reached {
    /// Each constructor reached, with whether it has a branch of its own.
    pub(crate) ctors: Vec<(CtorId, bool)>,
    /// The parameters of the type.
    pub(crate) params: Vec<Value>,
}

/// The constructors a `match` on a value of type `ty` reaches, in the order
/// of the type, each with whether it has a branch of its own: one that
/// does, and one the catch-all stands for that fits the type. With them,
/// the parameters of the type. `ty` is in weak head normal form, a type
/// former applied.
///
/// # Cost
///
/// For each constructor of the type, a scan of the branches and of the run of
/// omitted constructors. No unification: the traces were replayed where the
/// `match` was checked.
///
/// # Mirrors
///
/// `lus_elab::matching::fits`, which constructors a pattern match reaches:
/// those with a branch and those the catch-all stands for that the match
/// does not omit, rule 5 of `lang.md` 1.3 and 2.6.
///
/// # Called by
///
/// `crate::atomic::Walk::matched`, `crate::marks::Walk::count_match`.
pub(crate) fn reached<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    data: &MatchData,
    ty: &Value,
    at: Origin,
) -> Result<Reached, Refusal> {
    let store = kernel.store;
    let ValueKind::TypeCon(type_con, args, ..) = ty.kind() else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let Some(decl) = kernel.signature.type_con(*type_con) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let count = store.telescope_len(decl.own_params) as usize;
    let params: Vec<Value> = args.iter().take(count).cloned().collect();
    let branches = store.branches(data.branches);
    // The constructors the `match` omits were refuted where it was checked
    // (`ctor_match`), so a constructor the catch-all stands for is one it
    // does not omit.
    let Some(omitted) = omitted_of(store.steps(data.omitted)) else {
        return Err(kernel.refuse(at, Why::Malformed));
    };
    let mut out = Vec::new();
    for &ctor in &decl.ctors {
        let has_branch = branches.iter().any(|branch| branch.ctor == Some(ctor));
        let fitting = has_branch
            || (data.default.is_some() && !omitted.iter().any(|(gone, _)| *gone == ctor));
        if fitting {
            out.push((ctor, has_branch));
        }
    }
    Ok(Reached { ctors: out, params })
}

// ---- the unification ------------------------------------------------------------

/// What a unification of indices ends with.
#[derive(Clone, Debug)]
pub(crate) enum Unified {
    /// No equation clashed before the first open one, if any. The variables
    /// bound before that point, each with its value; an equation no rule
    /// decides binds nothing, and it and the ones after it are kept as they
    /// are, not read.
    Solved(Solution),
    /// Two different constructors met, or a variable met a term that holds it
    /// under constructors: the two sides can never be equal.
    Clash,
}

/// Unifies each pair of `equations`, left to right, by the five rules of
/// `lang.md` 2.6: a variable that `solvable` accepts, against a term that
/// does not mention it, is solved, on either side; two applications of one
/// constructor give an equation for each pair of fields; two different
/// constructors clash; a variable against a term that has it under
/// constructors clashes; two equal sides are dropped. A closed `Natural` counts as
/// `zero` or `successor`. An equation no rule fits is left open, and the
/// unification stops there with "may unify": a clash after it is not read
/// (`lang.md` 2.6, 3.3), and it and the equations after it are what a branch
/// has as hypotheses. `depth` is above every variable the values mention,
/// for the conversions it asks.
///
/// # Cost
///
/// Takes the equations from a stack, one at a time, at most the kernel's step
/// limit. Each one substitutes both sides whole with the bindings so far, takes
/// the `whnf` of both, runs a full [`crate::conv::conv`], and when one side is
/// a variable that may be solved, an occurrence check over the other with
/// [`mentions`] and, if it holds there, [`crate::forms::occurring`]. Two
/// applications of one constructor give one equation for each field. Each
/// binding is applied again to every earlier one, so `b` bindings cost `b`
/// squared substitutions. The equations after an open one are only substituted.
///
/// # Invariants
///
/// Never writes the context. Only variables that `solvable` accepts are bound.
///
/// # Mirrors
///
/// `lus_core::index_unify::unify_indices_at`, the unification of the five
/// rules of `lang.md` 2.6: solve a variable, split two applications of one
/// constructor, clash two different ones, and stop at an equation no rule fits.
///
/// # Called by
///
/// [`take_apart`].
pub(crate) fn unify<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    equations: Vec<(Value, Value)>,
    solvable: &dyn Fn(Lvl) -> bool,
) -> Result<Unified, Refusal> {
    let equations = equations
        .into_iter()
        .map(|(left, right)| Equation {
            left,
            right,
            types: None,
        })
        .collect();
    unify_typed(kernel, depth, equations, solvable)
}

/// [`unify`] of equations that may carry the type of each side. The
/// equations that two constructors or two tuples give carry the types of
/// their fields when their own carried types, so that every equation left
/// open says what its two sides are.
fn unify_typed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    equations: Vec<Equation>,
    solvable: &dyn Fn(Lvl) -> bool,
) -> Result<Unified, Refusal> {
    let mut map: BTreeMap<Lvl, Value> = BTreeMap::new();
    let mut order: Vec<Lvl> = Vec::new();
    // A stack whose top is the next equation, so the equations that two
    // constructors give are taken before the ones after them.
    let mut work: Vec<Equation> = equations.into_iter().rev().collect();
    let mut steps: u64 = 0;
    let mut open: Vec<Equation> = Vec::new();
    while let Some(Equation { left, right, types }) = work.pop() {
        steps += 1;
        if steps > eval::MAX_STEPS {
            return Err(kernel.refuse(Origin::CHECKER, Why::Limit));
        }
        let left = eval::substitute(kernel, &left, &map)?;
        let right = eval::substitute(kernel, &right, &map)?;
        let left = whnf(kernel, &left)?;
        let right = whnf(kernel, &right)?;
        if crate::conv::conv(kernel, depth, &left, &right)? {
            continue;
        }
        // Two values of a claim, or of a type that is all there is of its
        // values, are one: the equation holds, and is dropped as the K rule
        // drops any equation between equal terms (`lang.md` 1.5, 2.6).
        if let Some((left_ty, _)) = &types
            && {
                let cx = crate::claims::unknowns(kernel, depth);
                crate::claims::all_one(kernel, &cx, left_ty)?
            }
        {
            continue;
        }
        let mut decided = false;
        for (var, term) in [(&right, &left), (&left, &right)] {
            let Some(lvl) = variable(var, solvable) else {
                continue;
            };
            if !read_in(kernel, term, lvl, depth)? {
                bind(kernel, &mut map, lvl, term.clone())?;
                order.push(lvl);
                decided = true;
                break;
            }
            if rigid(kernel, term, lvl)? {
                return Ok(Unified::Clash);
            }
        }
        if decided {
            continue;
        }
        match split(kernel, &left, &right, types.as_ref())? {
            Split::Clash => return Ok(Unified::Clash),
            Split::Open => {
                open.push(Equation { left, right, types });
                break;
            }
            Split::Pairs(pairs) => work.extend(pairs.into_iter().rev()),
        }
    }
    // The equations after the open one were never read: the bindings are
    // applied to them as they were to the ones before, and to every type.
    let mut rest = std::mem::take(&mut open);
    rest.extend(work.into_iter().rev());
    for Equation { left, right, types } in rest {
        let left = eval::substitute(kernel, &left, &map)?;
        let right = eval::substitute(kernel, &right, &map)?;
        let types = match types {
            Some((left_ty, right_ty)) => Some((
                eval::substitute(kernel, &left_ty, &map)?,
                eval::substitute(kernel, &right_ty, &map)?,
            )),
            None => None,
        };
        open.push(Equation { left, right, types });
    }
    let bindings = order
        .into_iter()
        .filter_map(|lvl| map.get(&lvl).map(|value| (lvl, value.clone())))
        .collect();
    Ok(Unified::Solved(Solution {
        bindings,
        open,
        listed: 0,
    }))
}

/// What a replayed trace ends with.
#[derive(Clone, Debug)]
pub(crate) enum Replayed {
    /// No step omitted the constructor: the variables bound, in order, and
    /// the equations left, which no step read.
    Solved(Solution),
    /// The last step is a `Clash` or a `Cycle`.
    Omitted,
}

/// Replays a trace of index unification on `equations`, numbered from 0 in
/// order, the equations an `Inject` gives numbered after the last
/// (`lang.md` 2.6). Each step is checked where it stands, positive
/// conditions only: the equation it names is still in the list, and the
/// rule holds of it once the bindings so far are applied and both sides are
/// in weak head normal form. A step that does not hold is refused with
/// `refused` at `at`. Nothing is searched: an equation the trace leaves is
/// left, and a checker that unifies less only leaves the branch more
/// hypotheses.
///
/// # Cost
///
/// For each step, the substitution of both sides of its equation and a `whnf`
/// of each, then the one check its rule asks: a type read by
/// `crate::claims::all_one`, a conversion, an occurrence check and a conversion of
/// the two types, a split, or a walk under constructors. Each binding is
/// applied again to every earlier one, so `b` bindings cost `b` squared
/// substitutions. The equations left are substituted once at the end.
///
/// # Mirrors
///
/// `lus_core::index_unify::unify_indices_at`, which wrote the trace.
///
/// # Called by
///
/// [`replay_ctor`].
pub(crate) fn replay_steps<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    equations: Vec<Equation>,
    solvable: &dyn Fn(Lvl) -> bool,
    trace: &[Step],
    (at, refused): (Origin, Why),
) -> Result<Replayed, Refusal> {
    let mut list: Vec<Option<Equation>> = equations.into_iter().map(Some).collect();
    let mut map: BTreeMap<Lvl, Value> = BTreeMap::new();
    let mut order: Vec<Lvl> = Vec::new();
    for (place, step) in trace.iter().enumerate() {
        let last = place + 1 == trace.len();
        let number = match *step {
            Step::Irrelevant(number)
            | Step::Delete(number)
            | Step::Solve(number, _)
            | Step::Inject(number)
            | Step::Clash(number)
            | Step::Cycle(number, _) => number as usize,
            Step::Omits(_) => return Err(kernel.refuse(at, refused)),
        };
        let Some(Equation { left, right, types }) = list.get_mut(number).and_then(Option::take)
        else {
            return Err(kernel.refuse(at, refused));
        };
        let left = eval::substitute(kernel, &left, &map)?;
        let left = whnf(kernel, &left)?;
        let right = eval::substitute(kernel, &right, &map)?;
        let right = whnf(kernel, &right)?;
        let types = match types {
            Some((left_ty, right_ty)) => Some((
                eval::substitute(kernel, &left_ty, &map)?,
                eval::substitute(kernel, &right_ty, &map)?,
            )),
            None => None,
        };
        let holds = match *step {
            // The equation's type has one value: `claims::all_one` reads it
            // on the scrutinee's side (`lang.md` 1.5, 2.6).
            Step::Irrelevant(_) => match &types {
                Some((left_ty, _)) => {
                    let cx = crate::claims::unknowns(kernel, depth);
                    crate::claims::all_one(kernel, &cx, left_ty)?
                }
                None => false,
            },
            Step::Delete(_) => crate::conv::conv(kernel, depth, &left, &right)?,
            Step::Solve(_, side) => {
                let (var, term) = match side {
                    Side::Left => (&left, &right),
                    Side::Right => (&right, &left),
                };
                let homogeneous = match &types {
                    Some((left_ty, right_ty)) => {
                        crate::conv::conv(kernel, depth, left_ty, right_ty)?
                    }
                    None => true,
                };
                match variable(var, solvable) {
                    Some(lvl) if homogeneous && !read_in(kernel, term, lvl, depth)? => {
                        bind(kernel, &mut map, lvl, term.clone())?;
                        order.push(lvl);
                        true
                    }
                    _ => false,
                }
            }
            Step::Inject(_) => match split(kernel, &left, &right, types.as_ref())? {
                Split::Pairs(pairs) => {
                    list.extend(pairs.into_iter().map(Some));
                    true
                }
                Split::Clash | Split::Open => false,
            },
            // Two constructors of one former, or two numbers: the equation's
            // type is that former applied, as the rule asks.
            Step::Clash(_) => {
                last && matches!(split(kernel, &left, &right, types.as_ref())?, Split::Clash)
                    && same_owner(kernel, &left, &right)
            }
            Step::Cycle(_, side) => {
                let (var, term) = match side {
                    Side::Left => (&left, &right),
                    Side::Right => (&right, &left),
                };
                match var.kind() {
                    ValueKind::Var(lvl, spine) if spine.is_empty() => {
                        last && matches!(term.kind(), ValueKind::Ctor(..))
                            && rigid(kernel, term, *lvl)?
                    }
                    _ => false,
                }
            }
            Step::Omits(_) => false,
        };
        if !holds {
            return Err(kernel.refuse(at, refused));
        }
        if step.omits() {
            return Ok(Replayed::Omitted);
        }
    }
    let listed = list.len();
    let mut open = Vec::new();
    for Equation { left, right, types } in list.into_iter().flatten() {
        let left = eval::substitute(kernel, &left, &map)?;
        let right = eval::substitute(kernel, &right, &map)?;
        let types = match types {
            Some((left_ty, right_ty)) => Some((
                eval::substitute(kernel, &left_ty, &map)?,
                eval::substitute(kernel, &right_ty, &map)?,
            )),
            None => None,
        };
        open.push(Equation { left, right, types });
    }
    let bindings = order
        .into_iter()
        .filter_map(|lvl| map.get(&lvl).map(|value| (lvl, value.clone())))
        .collect();
    Ok(Replayed::Solved(Solution {
        bindings,
        open,
        listed,
    }))
}

/// Whether no rule of index unification fits `equation` (`lang.md` 2.6),
/// once both sides are in weak head normal form: the sides do not convert,
/// its type has more than one value, no side is a variable to solve or one
/// under constructors in the other, and the sides neither split nor clash.
/// It is the check that a pair of constructors whose trace leaves the
/// equation may meet, since a tag is in the ABI (`lang.md` 3.3).
///
/// # Cost
///
/// Two `whnf`, a conversion of the sides and one of the types, an
/// occurrence check and a walk under constructors for each variable side,
/// and a split.
///
/// # Called by
///
/// `crate::size::check_tags`.
pub(crate) fn fits_no_rule<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    equation: &Equation,
    solvable: &dyn Fn(Lvl) -> bool,
) -> Result<bool, Refusal> {
    let left = whnf(kernel, &equation.left)?;
    let right = whnf(kernel, &equation.right)?;
    if crate::conv::conv(kernel, depth, &left, &right)? {
        return Ok(false);
    }
    if let Some((left_ty, _)) = &equation.types {
        let cx = crate::claims::unknowns(kernel, depth);
        if crate::claims::all_one(kernel, &cx, left_ty)? {
            return Ok(false);
        }
    }
    let homogeneous = match &equation.types {
        Some((left_ty, right_ty)) => crate::conv::conv(kernel, depth, left_ty, right_ty)?,
        None => true,
    };
    for (var, term) in [(&left, &right), (&right, &left)] {
        if let Some(lvl) = variable(var, solvable)
            && homogeneous
            && !read_in(kernel, term, lvl, depth)?
        {
            return Ok(false);
        }
        if let ValueKind::Var(lvl, spine) = var.kind()
            && spine.is_empty()
            && matches!(term.kind(), ValueKind::Ctor(..))
            && rigid(kernel, term, *lvl)?
        {
            return Ok(false);
        }
    }
    Ok(
        match split(kernel, &left, &right, equation.types.as_ref())? {
            Split::Pairs(_) => false,
            Split::Clash => !same_owner(kernel, &left, &right),
            Split::Open => true,
        },
    )
}

/// Whether two values in weak head normal form that clash are of one type
/// former: two constructors of it, or a number against a constructor of
/// `Natural`, or two numbers.
fn same_owner<S: Terms>(kernel: &Kernel<'_, S>, left: &Value, right: &Value) -> bool {
    let natural = kernel.signature.builtins().type_con(Known::PreludeNatural);
    let owner = |value: &Value| match value.kind() {
        ValueKind::Ctor(ctor, ..) => kernel.signature.ctor(*ctor).map(|decl| decl.type_con),
        ValueKind::Nat(_) => natural,
        _ => None,
    };
    let (one, other) = (owner(left), owner(right));
    one.is_some() && one == other
}

/// The level of a value that is a bare variable the unification may solve.
fn variable(value: &Value, solvable: &dyn Fn(Lvl) -> bool) -> Option<Lvl> {
    match value.kind() {
        ValueKind::Var(lvl, spine) if spine.is_empty() && solvable(*lvl) => Some(*lvl),
        _ => None,
    }
}

/// Binds `lvl` to `value` in a substitution that stays idempotent: what was
/// bound before is read again with the new binding in it.
fn bind<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    map: &mut BTreeMap<Lvl, Value>,
    lvl: Lvl,
    value: Value,
) -> Result<(), Refusal> {
    let one: BTreeMap<Lvl, Value> = BTreeMap::from([(lvl, value.clone())]);
    let earlier: Vec<Lvl> = map.keys().copied().collect();
    for key in earlier {
        if let Some(bound) = map.get(&key).cloned() {
            let bound = eval::substitute(kernel, &bound, &one)?;
            map.insert(key, bound);
        }
    }
    map.insert(lvl, value);
    Ok(())
}

/// What two sides in weak head normal form give when neither is a variable to
/// solve.
enum Split {
    Clash,
    Open,
    Pairs(Vec<Equation>),
}

/// The equations of the pieces of two sides: `lefts` against `rights`, each
/// pair with its types when both lists of types are known.
fn pairs(
    lefts: &[Value],
    rights: &[Value],
    types: Option<(Vec<Value>, Vec<Value>)>,
) -> Vec<Equation> {
    let mut types = types.map(|(of_left, of_right)| of_left.into_iter().zip(of_right));
    lefts
        .iter()
        .zip(rights)
        .map(|(left, right)| Equation {
            left: left.clone(),
            right: right.clone(),
            types: types.as_mut().and_then(Iterator::next),
        })
        .collect()
}

/// `types` is the type of each side, when known; the pieces are then typed
/// too.
fn split<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    left: &Value,
    right: &Value,
    types: Option<&(Value, Value)>,
) -> Result<Split, Refusal> {
    use ValueKind as V;
    let succ = kernel
        .signature
        .builtins()
        .ctor(Known::PreludeNaturalSuccessor);
    let found = match (left.kind(), right.kind()) {
        (V::Ctor(one, a, ..), V::Ctor(other, b, ..)) => {
            if one != other {
                return Ok(Split::Clash);
            }
            // Two equal classes have related values, not equal ones
            // (`lang.md` 1.5): the equation stays.
            if crate::quotient::is_class(kernel, *one) {
                return Ok(Split::Open);
            }
            match (fields_of(kernel, *one, a), fields_of(kernel, *other, b)) {
                (Some(fa), Some(fb)) if fa.len() == fb.len() => {
                    let typed = match types {
                        Some(_) => match (
                            field_types(kernel, *one, a)?,
                            field_types(kernel, *other, b)?,
                        ) {
                            (Some(ta), Some(tb)) => Some((ta, tb)),
                            _ => None,
                        },
                        None => None,
                    };
                    Split::Pairs(pairs(fa, fb, typed))
                }
                _ => Split::Open,
            }
        }
        (V::Nat(one), V::Nat(other)) => {
            if one == other {
                Split::Pairs(Vec::new())
            } else {
                Split::Clash
            }
        }
        (V::Nat(number), V::Ctor(id, args, ..)) | (V::Ctor(id, args, ..), V::Nat(number)) => {
            if Some(*id) != succ {
                return Ok(Split::Open);
            }
            // `zero` is always the literal `0`, so the constructor is `successor`.
            let Some([pred]) = fields_of(kernel, *id, args) else {
                return Ok(Split::Open);
            };
            if *number == BigUint::ZERO {
                return Ok(Split::Clash);
            }
            let less = Value::new(V::Nat(number - 1u32));
            // Both predecessors are of the type of the field of `successor`.
            let typed = match types {
                Some(_) => field_types(kernel, *id, args)?
                    .and_then(|list| list.into_iter().next())
                    .map(|ty| (vec![ty.clone()], vec![ty])),
                None => None,
            };
            if matches!(left.kind(), V::Nat(_)) {
                Split::Pairs(pairs(&[less], std::slice::from_ref(pred), typed))
            } else {
                Split::Pairs(pairs(std::slice::from_ref(pred), &[less], typed))
            }
        }
        (V::Tuple(a), V::Tuple(b)) if a.len() == b.len() => {
            let typed = match types {
                Some((left_ty, right_ty)) => {
                    match (
                        tuple_types(kernel, left_ty, a)?,
                        tuple_types(kernel, right_ty, b)?,
                    ) {
                        (Some(ta), Some(tb)) => Some((ta, tb)),
                        _ => None,
                    }
                }
                None => None,
            };
            Split::Pairs(pairs(a, b, typed))
        }
        _ => Split::Open,
    };
    Ok(found)
}

/// The type of each field of the tuple `fields` of type `ty`, each read at
/// the fields before it; `None` when `ty` is not a tuple type of that many
/// fields.
fn tuple_types<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ty: &Value,
    fields: &[Value],
) -> Result<Option<Vec<Value>>, Refusal> {
    let ty = whnf(kernel, ty)?;
    let ValueKind::TupleTy(telescope, _) = ty.kind() else {
        return Ok(None);
    };
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    if list.len() != fields.len() {
        return Ok(None);
    }
    let mut types = Vec::with_capacity(list.len());
    for (at, binder) in list.iter().enumerate() {
        let before = fields.get(..at).unwrap_or(&[]);
        types.push(eval::binder_type(kernel, telescope, binder, before)?);
    }
    Ok(Some(types))
}

/// The fields of a constructor applied to the parameters of its type and all
/// its fields; `None` when it is not applied to all of them.
fn fields_of<'v, S: Terms>(
    kernel: &Kernel<'_, S>,
    ctor: CtorId,
    args: &'v [Value],
) -> Option<&'v [Value]> {
    let (params, fields) = ctor_shape(kernel, ctor)?;
    if args.len() != params + fields {
        return None;
    }
    args.get(params..)
}

/// True when `lvl` stands in `term` under constructors only, so no value of
/// the variable can make the two equal.
fn rigid<S: Terms>(kernel: &mut Kernel<'_, S>, term: &Value, lvl: Lvl) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let found = rigid_in(kernel, term, lvl);
    leave(kernel);
    found
}

fn rigid_in<S: Terms>(kernel: &mut Kernel<'_, S>, term: &Value, lvl: Lvl) -> Result<bool, Refusal> {
    let term = whnf(kernel, term)?;
    let parts: Vec<Value> = match term.kind() {
        ValueKind::Var(found, spine) => return Ok(*found == lvl && spine.is_empty()),
        ValueKind::Ctor(ctor, args, ..) => match fields_of(kernel, *ctor, args) {
            Some(fields) => fields.to_vec(),
            None => return Ok(false),
        },
        ValueKind::Tuple(fields) => fields.to_vec(),
        _ => return Ok(false),
    };
    for part in &parts {
        if rigid(kernel, part, lvl)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True when `term` mentions the variable `lvl`, as the first rule of the
/// unification asks (`lang.md` 2.6). A function or a type with binders holds
/// the value of every variable that was in scope where it was written, and
/// mentions only the ones its text reads: `function (at) { T(at) }` written
/// under `x` does not mention `x`. So where the variable is held somewhere in
/// the value, the functions and the types are opened and read.
fn read_in<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    term: &Value,
    lvl: Lvl,
    depth: Lvl,
) -> Result<bool, Refusal> {
    if !mentions(term, lvl) {
        return Ok(false);
    }
    let mut found = BTreeSet::new();
    let range = (lvl, Lvl(lvl.0.saturating_add(1)));
    crate::forms::occurring(kernel, term, range, depth, &mut found)?;
    Ok(!found.is_empty())
}

/// True when the variable `lvl` occurs anywhere in `value`: in its spines,
/// its arguments, or the environments of its closures. The walk keeps its own
/// stack, visits a shared part once, and leaves out a part that knows it
/// does not mention the variable.
///
/// # Cost
///
/// One walk of the value and the environments of its closures with its own
/// stack, visiting a shared part once, by address. A part whose reach says it
/// cannot hold the variable is left out unvisited, so a value that cannot
/// mention it costs constant time.
///
/// # Mirrors
///
/// `lus_core::index_unify::occurs`, whether a variable occurs in a term, the
/// first rule of `lang.md` 2.6.
///
/// # Called by
///
/// `crate::order::check_calls`.
pub(crate) fn mentions(value: &Value, lvl: Lvl) -> bool {
    enum Item {
        Value(Value),
        Env(Env),
    }
    let mut seen: FxSet<usize> = FxSet::default();
    let mut stack = vec![Item::Value(value.clone())];
    let push_spine = |stack: &mut Vec<Item>, spine: &[Elim]| {
        for elim in spine {
            match elim {
                Elim::App(args) => stack.extend(args.iter().cloned().map(Item::Value)),
                Elim::Proj(_) => {}
                Elim::Match(_, env) => stack.push(Item::Env(env.clone())),
            }
        }
    };
    let push_closure = |stack: &mut Vec<Item>, closure: &Closure| match closure {
        Closure::Term { env, .. } => stack.push(Item::Env(env.clone())),
        Closure::Value { value, .. } => stack.push(Item::Value(value.clone())),
    };
    while let Some(item) = stack.pop() {
        match item {
            Item::Env(env) => {
                let mut at = env;
                while let Some((values, rest)) = at.split() {
                    if !at.reach().may_mention(lvl) || !seen.insert(at.address()) {
                        break;
                    }
                    stack.extend(values.iter().cloned().map(Item::Value));
                    let rest = rest.clone();
                    at = rest;
                }
            }
            Item::Value(value) => {
                if !value.reach().may_mention(lvl) || !seen.insert(value.address()) {
                    continue;
                }
                match value.kind() {
                    ValueKind::Var(found, spine) => {
                        if *found == lvl {
                            return true;
                        }
                        push_spine(&mut stack, spine);
                    }
                    ValueKind::Global(_, spine, ..) | ValueKind::Decided(_, spine, _) => {
                        push_spine(&mut stack, spine);
                    }
                    ValueKind::Sort(..)
                    | ValueKind::Nat(_)
                    | ValueKind::Integer(..)
                    | ValueKind::Str(_)
                    | ValueKind::Bytes(_)
                    | ValueKind::FrozenStr(_)
                    | ValueKind::ConstantAt(_)
                    | ValueKind::FrozenConstant(_) => {}
                    ValueKind::Pi(telescope, closure, _) | ValueKind::Lam(telescope, closure) => {
                        stack.push(Item::Env(telescope.env.clone()));
                        push_closure(&mut stack, closure);
                    }
                    ValueKind::TupleTy(telescope, _) => {
                        stack.push(Item::Env(telescope.env.clone()));
                    }
                    ValueKind::Tuple(args)
                    | ValueKind::TypeCon(_, args, ..)
                    | ValueKind::Ctor(_, args, ..) => {
                        stack.extend(args.iter().cloned().map(Item::Value));
                    }
                    ValueKind::Array(..)
                    | ValueKind::Frame(_)
                    | ValueKind::FieldAt(..)
                    | ValueKind::ArmAt(..)
                    | ValueKind::ValueAt(..)
                    | ValueKind::FrozenValue(..) => {
                        stack.extend(value.memory_parts().into_iter().map(Item::Value));
                    }
                    ValueKind::Fix(_, env, spine) => {
                        stack.push(Item::Env(env.clone()));
                        push_spine(&mut stack, spine);
                    }
                    ValueKind::Cast(cast) => {
                        stack.extend(value.memory_parts().into_iter().map(Item::Value));
                        push_spine(&mut stack, &cast.spine);
                    }
                    ValueKind::Proof(proof) => {
                        stack.push(Item::Env(proof.env.clone()));
                        push_spine(&mut stack, &proof.spine);
                    }
                }
            }
        }
    }
    false
}

// ---- constructors -------------------------------------------------------------

/// A type former applied to its arguments, split for one of its
/// constructors: the parameters, the indices, and how many fields the
/// constructor has.
struct Shape {
    params: Vec<Value>,
    indices: Vec<Value>,
    fields: usize,
}

impl Shape {
    fn of<S: Terms>(
        kernel: &mut Kernel<'_, S>,
        type_con: TypeConId,
        args: &[Value],
        ctor: CtorId,
        at: Origin,
    ) -> Result<Shape, Refusal> {
        let store = kernel.store;
        let found = kernel.signature.ctor(ctor).and_then(|decl| {
            let owner = kernel.signature.type_con(decl.type_con)?;
            let params = store.telescope(owner.own_params)?.len();
            let indices = store.telescope(owner.own_indices)?.len();
            let fields = store.telescope(decl.own_fields)?.len();
            let fits = decl.type_con == type_con && args.len() == params + indices;
            fits.then_some((params, fields))
        });
        let Some((params, fields)) = found else {
            return Err(kernel.refuse(at, Why::Malformed));
        };
        Ok(Shape {
            params: args.get(..params).unwrap_or(&[]).to_vec(),
            indices: args.get(params..).unwrap_or(&[]).to_vec(),
            fields,
        })
    }
}

/// The result indices of `ctor` at these parameters and fields, read at the
/// instance of its former the value at hand stands at (`lang.md` 1.4): a
/// `match` carries no instance of its own, so the one of the type of its
/// scrutinee is the one. With none, the former stands at new nodes outside
/// its block ([`eval::former_standing`]).
///
/// # Cost
///
/// One [`eval::former_env`], then one evaluation of each result index of the
/// constructor, under the parameters and fields. Nothing is kept.
///
/// # Called by
///
/// [`replay_ctor`], `crate::eval::by_indices`, `crate::eval::cast_step`,
/// `crate::size::check_tags`.
pub(crate) fn result_indices<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    ctor: CtorId,
    instance: &crate::value::Instance,
    params: &[Value],
    fields: &[Value],
) -> Result<Vec<Value>, Refusal> {
    let Some((range, former)) = kernel
        .signature
        .ctor(ctor)
        .map(|decl| (decl.own_result_indices, decl.type_con))
    else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let env = eval::former_env(kernel, former, instance)
        .extend(params)
        .extend(fields);
    let terms = kernel.store.terms(range);
    let mut values = Vec::with_capacity(terms.len());
    for &term in terms {
        values.push(eval(kernel, &env, term)?);
    }
    Ok(values)
}

/// A length as a level offset. No context is `u32::MAX` deep.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_term::integer::IntegerType;

    #[test]
    fn a_variable_is_found_in_a_spine_and_in_an_environment() {
        let var = Value::var(Lvl(3));
        let other = Value::var(Lvl(4));
        assert!(mentions(&var, Lvl(3)));
        assert!(!mentions(&other, Lvl(3)));
        let applied = Value::new(ValueKind::Var(Lvl(4), few![Elim::App(few![var.clone()])]));
        assert!(mentions(&applied, Lvl(3)));
        let tuple = Value::new(ValueKind::Tuple(few![other.clone(), var]));
        assert!(mentions(&tuple, Lvl(3)));
        assert!(!mentions(
            &Value::new(ValueKind::Integer(IntegerType::U64, 3)),
            Lvl(3)
        ));
    }
}
