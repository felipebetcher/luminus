//! Conversion: whether two values are equal by the rules of the core. It
//! compares weak head normal forms, with eta for functions, tuples and
//! records of one constructor (`lang.md` 1.5), and unfolds when the heads
//! differ. The only thing it keeps is what it
//! found of the pairs of calls it compared, for the length of one outermost
//! `conv`.
//!
//! Heads are unfolded lazily, as Coq and Lean do. Two calls of one
//! transparent global or of one `Fix` are compared by their arguments
//! first, in a mode that unfolds nothing and then, where that cannot tell,
//! in full. They are unfolded only when that does not show them equal: two
//! calls of one function are equal when their arguments are, whatever its
//! body is, and a body may hold an argument many times. Where the heads
//! differ, the head of greater definitional height is unfolded one step,
//! both where the heights are equal, and the two are compared again: the
//! higher head unfolds toward the lower one. The mode is an order of work
//! and not a rule: the answer is the same either way. The equalities of
//! levels found on the way reach the level graph only when the whole
//! comparison says yes, so a try that failed leaves nothing behind.
//!
//! Every comparison is a step, counted with the reductions against the one
//! limit of an outermost `conv` (`eval::MAX_STEPS`).

use lus_term::level::Variance;
use lus_term::store::Terms;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_term::ids::{
    CtorId, DecidedId, FixId, GlobalId, Ix, Lvl, MatchId, Origin, TermId, TypeConId,
};
use lus_term::library::Known;
use lus_term::term::{Binder, PiClass, Term, Unfold};
use num_bigint::BigUint;

use crate::eval::{
    self, begin, binder_count, binder_type, binders, end, enter, fresh, leave, open, whnf,
};
use crate::fx::FxMap;
use crate::level::Level;
use crate::typing::{Context, Local};
use crate::value::few;
use crate::value::{Closure, Elim, Env, Few, Instance, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, bound};

/// True when `left` and `right`, under `depth` variables, are convertible.
/// It refuses only when a limit is reached (`Why::Limit`) or evaluation
/// meets a term that cannot be (`Why::Malformed`, `Why::NoBranch`).
///
/// # Cost
///
/// Costs what the two values are: it compares them part by part, and stops at
/// once where the two share one allocation. What it found of a pair of calls,
/// or of values waiting on eliminations, is kept until the outermost call
/// ends, so a call that a body holds twice, as `bitwise` holds `rest` in
/// `natural_sum(rest, rest)`, is compared once against the other side's: compared
/// again at each level of its unfolding, its cost would double at each level.
/// Two calls of one function are compared by their arguments, first in a mode that
/// unfolds nothing and, where that cannot tell, in full; the call itself is
/// unfolded only when that does not show them equal, and then the head of greater
/// height goes first. So a pair of calls whose arguments differ costs one pass over
/// the arguments and then the comparison of the unfolded bodies. Every comparison
/// and every unfolding is a step against [`crate::eval::MAX_STEPS`] for the whole
/// outermost call, and the next one is [`Why::Limit`]. When the answer is yes, the
/// outermost call writes two level constraints for each pair of sorts it met, with
/// [`crate::level::Graph::at_most`].
///
/// # Invariants
///
/// Leaves the level graph alone on `Ok(false)` and on an error: the equalities
/// of levels found on the way are kept aside and written only when the
/// outermost call says yes. Counts as one [`crate::eval::begin`] and one
/// [`crate::eval::end`], so the steps of nested calls add up.
///
/// # Mirrors
///
/// `lus_core::conv::convert`, definitional equality of two values by the rules
/// of `lang.md` 2.10, with the levels of 1.4.
///
/// # Called by
///
/// `crate::typing::fits`, `crate::formation::Walk::again`,
/// `crate::formation::says`, `crate::matching::unify_typed`,
/// `crate::order::same_keys`.
pub fn conv<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    converts(kernel, None, depth, left, right)
}

/// [`conv`] with the levels fixed: two sorts are one only at one level,
/// and no equality of levels is written. Cast-Reflexivity asks so (`lang.md` 1.5,
/// as the paper's rule checks its levels, 2025 7.2): a cast between two
/// types is its value where they are one, and the test makes no two
/// levels one.
///
/// # Cost
///
/// As [`conv`]: two counts move around one comparison.
///
/// # Called by
///
/// `crate::eval::step_at_head`, `crate::eval::proof_taken`,
/// `crate::eval::cast_step`.
pub(crate) fn conv_fixed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    kernel.cache.levels_fixed = kernel.cache.levels_fixed.saturating_add(1);
    let answer = conv(kernel, depth, left, right);
    kernel.cache.levels_fixed = kernel.cache.levels_fixed.saturating_sub(1);
    answer
}

/// [`conv`] in the context `cx`, whose locals give the types of the
/// variables of the two values: what is skipped by its declared type is
/// read there too, for a call of a variable as for a call of a global
/// (`lang.md` 1.5). Without a context, an argument of a variable is
/// compared whatever its type.
///
/// # Cost
///
/// As [`conv`]: the context is read only where two arguments, fields or
/// items differ, to tell whether their declared type skips them.
///
/// # Called by
///
/// `crate::typing::fits`.
pub fn conv_in<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    converts(kernel, Some(cx), cx.depth(), left, right)
}

/// [`conv`] with what it knows of the types below `depth`: the context
/// `base` when the caller gave one.
fn converts<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    base: Option<&Context>,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    let scope = Scope {
        base: base.cloned(),
        from: depth.0,
        types: Vec::new(),
        built: Vec::new(),
    };
    let outer = std::mem::replace(&mut kernel.cache.scope, scope);
    let answer = converts_here(kernel, depth, left, right);
    kernel.cache.scope = outer;
    answer
}

fn converts_here<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    let outermost = kernel.cache.conv_nesting == 0;
    let mark = kernel.cache.levels.len();
    kernel.cache.conv_nesting += 1;
    begin(kernel);
    let answer = same(kernel, depth, left, right);
    end(kernel);
    kernel.cache.conv_nesting = kernel.cache.conv_nesting.saturating_sub(1);
    if outermost {
        kernel.cache.kept.clear();
    }
    let keep = matches!(answer, Ok(true));
    if !keep {
        kernel.cache.levels.truncate(mark);
    } else if outermost {
        let found: Vec<_> = kernel.cache.levels.drain(mark..).collect();
        let (global, place) = (kernel.global, kernel.cache.place);
        // Conversion is equality, so a `Sort` against a `Sort` inside two
        // types makes their levels equal: each at most the other.
        for (one, other, gathered) in found {
            kernel.levels.gathered(one, other, gathered, global, place);
        }
    }
    answer
}

/// Whether a term of type `found` stands where one of type `expected` is
/// asked, in the context `cx` (`lang.md` 1.4): a type at one level is a type
/// at every level above, so a sort fits a sort at a level at least its own,
/// and a function type fits one with the same binders whose result it fits.
/// Anything else fits where the two convert. Two terms compared with each
/// other are compared by [`conv_in`], where two sorts are one level.
///
/// # Cost
///
/// One `whnf` of each side for each function type it goes through, then one
/// [`conv_in`] of what is left; the binders are compared as conversion
/// compares them.
///
/// # Called by
///
/// `crate::typing::fits`.
pub(crate) fn fits_in<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    found: &Value,
    expected: &Value,
) -> Result<bool, Refusal> {
    let depth = cx.depth();
    let scope = Scope {
        base: Some(cx.clone()),
        from: depth.0,
        types: Vec::new(),
        built: Vec::new(),
    };
    let outer = std::mem::replace(&mut kernel.cache.scope, scope);
    let outermost = kernel.cache.conv_nesting == 0;
    let mark = kernel.cache.levels.len();
    kernel.cache.conv_nesting += 1;
    begin(kernel);
    let mut below = Vec::new();
    let answer = fitting(kernel, depth, found, expected, &mut below);
    end(kernel);
    kernel.cache.conv_nesting = kernel.cache.conv_nesting.saturating_sub(1);
    if outermost {
        kernel.cache.kept.clear();
    }
    let keep = matches!(answer, Ok(true));
    let (global, place) = (kernel.global, kernel.cache.place);
    if !keep {
        kernel.cache.levels.truncate(mark);
    } else {
        if outermost {
            let found: Vec<_> = kernel.cache.levels.drain(mark..).collect();
            for (one, other, gathered) in found {
                kernel.levels.gathered(one, other, gathered, global, place);
            }
        }
        for (lower, upper) in below {
            kernel.levels.at_most(lower, upper, global, place);
        }
    }
    kernel.cache.scope = outer;
    answer
}

/// One step of [`fits_in`] at `depth`, the pairs of a sort at most another
/// gathered in `below`.
fn fitting<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    found: &Value,
    expected: &Value,
    below: &mut Vec<(Level, Level)>,
) -> Result<bool, Refusal> {
    let found = eval::whnf(kernel, found)?;
    let expected = eval::whnf(kernel, expected)?;
    match (found.kind(), expected.kind()) {
        (ValueKind::Sort(lower, _), ValueKind::Sort(upper, _)) => {
            if lower != upper {
                if kernel.cache.levels_fixed > 0 {
                    return Ok(false);
                }
                below.push((*lower, *upper));
            }
            Ok(true)
        }
        // Two mentions of one former at one set of arguments: a covariant
        // level is at most the other's, as a sort is, and every other is
        // compared as conversion compares it (`lang.md` 1.4).
        (ValueKind::TypeCon(one, a, mine), ValueKind::TypeCon(other, b, theirs))
            if one == other =>
        {
            let declared = former_telescope(kernel, *one);
            let args = values_declared(kernel, depth, a, b, Mode::Unfold, &mut |_| {
                Ok(declared.clone())
            })?;
            if args != Answer::Equal {
                return same(kernel, depth, &found, &expected);
            }
            let mut lower = Vec::new();
            if !same_kept(kernel, *one, (mine, theirs), Some(&mut lower)) {
                return Ok(false);
            }
            if !lower.is_empty() && kernel.cache.levels_fixed > 0 {
                return Ok(false);
            }
            below.extend(lower);
            Ok(true)
        }
        (ValueKind::Pi(one, c, one_class), ValueKind::Pi(other, d, other_class))
            if one_class == other_class =>
        {
            let (answer, vars, types) = telescopes(kernel, depth, one, other, Mode::Unfold)?;
            if answer != Answer::Equal {
                return Ok(false);
            }
            bind(kernel, depth, types);
            let inner = deeper(depth, vars.len());
            let result = eval::open(kernel, c, &vars, Origin::CHECKER)?;
            let other_result = eval::open(kernel, d, &vars, Origin::CHECKER)?;
            fitting(kernel, inner, &result, &other_result, below)
        }
        _ => same(kernel, depth, &found, &expected),
    }
}

/// What a conversion knows of the types of the variables below the depth
/// it compares at: the context its caller gave, if any, which ends at the
/// depth the conversion started at, and the type of each variable the
/// conversion bound itself past that depth, by level. A variable whose type
/// is not known has [`unknown`] for it.
///
/// # Invariants
///
/// `types[i]` is the type of the variable at level `from + i` on the path
/// the comparison is on: each step that goes under binders writes their
/// types at their levels before it compares what stands under them, so an
/// entry past the depth of a comparison is never read by it. `built[i]`,
/// where it is, is the context of depth `from + i` on that path: the start,
/// then `types[..i]`. A write at a level drops every context past it.
#[derive(Clone, Debug, Default)]
pub(crate) struct Scope {
    base: Option<Context>,
    from: u32,
    types: Vec<Value>,
    built: Vec<Context>,
}

/// The type of a variable whose type a conversion does not know: no type at
/// all, so nothing is read of it.
fn unknown() -> Value {
    Value::new(ValueKind::Nat(BigUint::ZERO))
}

/// Writes `types` as the types of the variables at `depth` and after, the
/// binders the comparison goes under next.
fn bind<S: Terms>(kernel: &mut Kernel<'_, S>, depth: Lvl, types: impl IntoIterator<Item = Value>) {
    let scope = &mut kernel.cache.scope;
    let Some(at) = depth.0.checked_sub(scope.from) else {
        return;
    };
    scope.types.truncate(at as usize);
    scope.types.resize(at as usize, unknown());
    scope.types.extend(types);
    scope.built.truncate(at as usize + 1);
}

/// The context of a comparison at `depth`: the caller's, or one of
/// variables of unknown types, then the variables the conversion bound.
///
/// # Cost
///
/// A clone of a context already built on the path of the comparison, and
/// one push for each variable it has not built a context to yet.
fn scope_at<S: Terms>(kernel: &mut Kernel<'_, S>, depth: Lvl) -> Context {
    let from = kernel.cache.scope.from;
    let Some(want) = depth.0.checked_sub(from) else {
        return below_start(kernel, depth);
    };
    if kernel.cache.scope.built.is_empty() {
        let start = below_start(kernel, Lvl(from));
        kernel.cache.scope.built.push(start);
    }
    let scope = &mut kernel.cache.scope;
    let want = want as usize;
    while scope.built.len() <= want {
        let at = scope.built.len() - 1;
        let ty = scope.types.get(at).cloned().unwrap_or_else(unknown);
        let Some(last) = scope.built.last() else {
            break;
        };
        let next = last.push(Local {
            ty,
            definition: None,
        });
        scope.built.push(next);
    }
    scope.built.get(want).cloned().unwrap_or_default()
}

/// The context of a comparison at `depth`, at most the depth it started
/// at: the caller's, or one of variables of unknown types.
fn below_start<S: Terms>(kernel: &mut Kernel<'_, S>, depth: Lvl) -> Context {
    match &kernel.cache.scope.base {
        Some(cx) => cx.clone(),
        None => crate::claims::unknowns(kernel, depth),
    }
}

/// The type of the variable at `lvl` in the scope of a comparison at
/// `depth`, as [`scope_at`] would hold it, with no context built; `None`
/// past `depth`.
fn scope_type<S: Terms>(kernel: &Kernel<'_, S>, depth: Lvl, lvl: Lvl) -> Option<Value> {
    let scope = &kernel.cache.scope;
    let Some(at) = lvl.0.checked_sub(scope.from) else {
        return match &scope.base {
            Some(cx) => cx.at_level(lvl).map(|local| local.ty.clone()),
            None => (lvl.0 < depth.0).then(unknown),
        };
    };
    if lvl.0 >= depth.0 {
        return None;
    }
    Some(
        scope
            .types
            .get(at as usize)
            .cloned()
            .unwrap_or_else(unknown),
    )
}

/// True when two values whose declared type is `ty`, at `depth`, are one
/// value whatever they are: a claim, or a type of tokens that is all there
/// is of them (`lang.md` 1.5). Conversion reads the declared type, and
/// never asks which values are proofs.
fn skipped<S: Terms>(kernel: &mut Kernel<'_, S>, depth: Lvl, ty: &Value) -> Result<bool, Refusal> {
    let cx = scope_at(kernel, depth);
    crate::claims::all_one(kernel, &cx, ty)
}

/// How a comparison may go about its work.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    /// Unfold globals and `Fix`es where the heads ask for it. The answer is
    /// `Equal` or `Different`.
    Unfold,
    /// Unfold nothing. Two heads that differ where one could unfold may still
    /// be equal, so the answer is then `Unknown`.
    Rigid,
}

/// What a comparison found.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Answer {
    Equal,
    Different,
    /// Only unfolding could tell. A comparison that unfolds does not give it.
    Unknown,
}

impl Answer {
    fn of(equal: bool) -> Answer {
        if equal {
            Answer::Equal
        } else {
            Answer::Different
        }
    }
}

/// The full comparison, inside one `conv`.
fn same<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    Ok(compare(kernel, depth, left, right, Mode::Unfold)? == Answer::Equal)
}

/// One comparison: one step and one level deeper.
fn compare<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let answer = match eval::step(kernel, Origin::CHECKER) {
        Ok(()) => compare_kept(kernel, depth, left, right, mode),
        Err(refusal) => Err(refusal),
    };
    leave(kernel);
    answer
}

/// [`compare_values`], where two values of which one is a call, or waits
/// on eliminations, are asked once: the answer found by unfolding is kept,
/// and stands while the conversion runs, since a value never changes. An
/// answer `Equal` that found an equality of levels is not kept, since the
/// equality has to be found again where the pair is asked again.
fn compare_kept<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    if mode != Mode::Unfold || (!waits(left) && !waits(right)) {
        return compare_values(kernel, depth, left, right, mode);
    }
    let pair = (left.address(), right.address(), depth.0);
    if let Some((answer, _)) = kernel.cache.kept.get(&pair) {
        return Ok(*answer);
    }
    let levels = kernel.cache.levels.len();
    let answer = compare_values(kernel, depth, left, right, mode)?;
    if answer != Answer::Equal || kernel.cache.levels.len() == levels {
        kernel
            .cache
            .kept
            .insert(pair, (answer, (left.clone(), right.clone())));
    }
    Ok(answer)
}

fn compare_values<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    let levels = kernel.cache.levels.len();
    let found = compare_forms(kernel, depth, left, right, mode)?;
    // A `match` of a type with one constructor and no field is that
    // constructor's branch once its indices are the constructor's
    // (`lang.md` 2.3): read so where the two differ as they are.
    if found == Answer::Different && mode == Mode::Unfold {
        let left_taken = by_its_indices(kernel, depth, left)?;
        let right_taken = by_its_indices(kernel, depth, right)?;
        if left_taken.is_some() || right_taken.is_some() {
            let left = left_taken.unwrap_or_else(|| left.clone());
            let right = right_taken.unwrap_or_else(|| right.clone());
            return compare(kernel, depth, &left, &right, mode);
        }
    }
    // Two numbers one by linear arithmetic (`lang.md` 1.5): the answer
    // rests on the atoms, and the levels the failed comparison found go.
    if found == Answer::Different && mode == Mode::Unfold {
        let failed = kernel.cache.levels.len();
        if crate::linear::one_number(kernel, depth, (left, right), full)? == Some(true) {
            kernel.cache.levels.drain(levels..failed);
            return Ok(Answer::Equal);
        }
        kernel.cache.levels.truncate(failed);
        // A side that a rule of computation reads is compared as it reads.
        let read_left = crate::rewrite::read(kernel, depth, left, full)?;
        let read_right = match read_left {
            Some(_) => None,
            None => crate::rewrite::read(kernel, depth, right, full)?,
        };
        if read_left.is_some() || read_right.is_some() {
            let left = read_left.unwrap_or_else(|| left.clone());
            let right = read_right.unwrap_or_else(|| right.clone());
            if compare(kernel, depth, &left, &right, Mode::Unfold)? == Answer::Equal {
                kernel.cache.levels.drain(levels..failed);
                return Ok(Answer::Equal);
            }
            kernel.cache.levels.truncate(failed);
        }
    }
    if found != Answer::Different
        || kernel.cache.bound_values.is_empty()
        || kernel.cache.reading_bound
    {
        return Ok(found);
    }
    // Inside a branch that refines a binding, the value it was bound to is
    // the constructor too: the binding is its value, and it is its
    // constructor there (`lang.md` 2.6, 2.7). The core writes a binding as
    // its value wherever a type names it, so the two meet here.
    let read_left = bound::read(kernel, depth, left)?;
    let read_right = bound::read(kernel, depth, right)?;
    if read_left.is_none() && read_right.is_none() {
        return Ok(found);
    }
    let left = read_left.unwrap_or_else(|| left.clone());
    let right = read_right.unwrap_or_else(|| right.clone());
    compare(kernel, depth, &left, &right, mode)
}

/// The full comparison of two atoms of a number.
pub(crate) fn full<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<Answer, Refusal> {
    compare(kernel, depth, left, right, Mode::Unfold)
}

/// `value` read as the branch of the first `match` it waits on that
/// [`branch_by_its_indices`] takes, with the rest of its spine run on that
/// branch; `None` where it waits on no such `match`.
/// The `match` a value waits on last, with its environment and the
/// proposition its scrutinee proves, where that scrutinee is a proof: the
/// `match` holds the type of a scrutinee that is one (`lang.md` 1.5).
/// `None` for any other value.
///
/// # Cost
///
/// A look at the last elimination, and for a `match` on a proof one
/// evaluation of the proposition.
fn on_a_proof<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<(MatchId, Env, Value)>, Refusal> {
    let spine = match value.kind() {
        ValueKind::Var(_, spine)
        | ValueKind::Global(_, spine, _)
        | ValueKind::Fix(_, _, spine)
        | ValueKind::Decided(_, spine, _) => spine,
        ValueKind::Proof(proof) => &proof.spine,
        _ => return Ok(None),
    };
    let Some(Elim::Match(id, env)) = spine.last() else {
        return Ok(None);
    };
    let (id, env) = (*id, env.clone());
    let Some(of) = kernel.store.match_data(id).and_then(|data| data.of) else {
        return Ok(None);
    };
    let claim = eval::eval(kernel, &env, of)?;
    Ok(Some((id, env, claim)))
}

fn by_its_indices<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    // The values met here are compared as they are, so a `match` they wait
    // on is in their spine; one a call unfolds to is met where it unfolds.
    let spine = match value.kind() {
        ValueKind::Var(_, spine)
        | ValueKind::Global(_, spine, ..)
        | ValueKind::Fix(_, _, spine)
        | ValueKind::Decided(_, spine, _) => spine,
        _ => return Ok(None),
    };
    if !spine.iter().any(|elim| matches!(elim, Elim::Match(..))) {
        return Ok(None);
    }
    let spine = spine.clone();
    for (place, elim) in spine.iter().enumerate() {
        let Elim::Match(id, env) = elim else {
            continue;
        };
        let Some(branch) = branch_by_its_indices(kernel, depth, *id, env)? else {
            continue;
        };
        let rest = spine.get(place.saturating_add(1)..).unwrap_or_default();
        return eval::replay(kernel, branch, rest, Origin::CHECKER).map(Some);
    }
    Ok(None)
}

/// The branch of the one constructor of a `match`'s scrutinee type, in
/// `env`, where that constructor has no field and the indices the `match`
/// keeps of its scrutinee's type are the constructor's (`lang.md` 2.3).
/// The equalities of levels the indices asked for stay only where they
/// are the constructor's.
fn branch_by_its_indices<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    id: MatchId,
    env: &Env,
) -> Result<Option<Value>, Refusal> {
    let store = kernel.store;
    let Some(data) = store.match_data(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let (Some(invert), Some(type_con)) = (data.invert, data.type_con) else {
        return Ok(None);
    };
    let Some(decl) = kernel.signature.type_con(type_con) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let [ctor] = decl.ctors.as_slice() else {
        return Ok(None);
    };
    let (ctor, params) = (*ctor, decl.own_params);
    let Some(made) = kernel.signature.ctor(ctor).copied() else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if store.telescope_len(made.own_fields) != 0 {
        return Ok(None);
    }
    let arity = store.telescope_len(params) as usize;
    let written = store.terms(invert);
    let wanted = store.terms(made.own_result_indices);
    if written.len() != arity.saturating_add(wanted.len()) {
        return Ok(None);
    }
    let mut args = Vec::with_capacity(written.len());
    for term in written {
        args.push(eval::eval(kernel, env, *term)?);
    }
    let (given, indices) = args.split_at(arity);
    let under = Env::new().extend(given);
    let mut own = Vec::with_capacity(wanted.len());
    for term in wanted {
        own.push(eval::eval(kernel, &under, *term)?);
    }
    let levels = kernel.cache.levels.len();
    for (index, constructor) in indices.iter().zip(&own) {
        if compare(kernel, depth, index, constructor, Mode::Unfold)? != Answer::Equal {
            kernel.cache.levels.truncate(levels);
            return Ok(None);
        }
    }
    let branch = store
        .branches(data.branches)
        .iter()
        .find(|branch| branch.ctor == Some(ctor))
        .copied();
    match (branch, data.default) {
        (Some(branch), _) => {
            let proofs = crate::matching::proofs(kernel, env, branch.hypotheses, Origin::CHECKER)?;
            eval::eval(kernel, &env.extend(&proofs), branch.body).map(Some)
        }
        (None, Some(default)) => eval::eval(kernel, env, default).map(Some),
        (None, None) => Ok(None),
    }
}

/// [`compare_values`], with every value read as it is.
fn compare_forms<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    if left.same(right) {
        return Ok(Answer::Equal);
    }
    // Only a call of a global or of a local function unfolds, and a list
    // kept as calls is a call of a global. Two values whose heads are
    // neither are compared by their shapes, and once they are nothing is
    // left that only unfolding could tell.
    if !is_call(left) && !is_call(right) {
        let found = structural(kernel, depth, left, right, mode)?;
        return Ok(match (found, mode) {
            (Answer::Unknown, Mode::Unfold) => Answer::Different,
            (found, _) => found,
        });
    }
    // Two closed repeats, or writes at closed indices over them, are
    // compared by their calls in either mode: their types, copies and
    // contents written are compared in full, which costs what they are and
    // not what their cells would. A list built from a repeat, as `rep_cells`
    // builds one, then stops at it and does not peel its cells. Here the
    // calls are read as they stand, and nothing is unfolded to find them.
    if let Some(answer) = repeats(kernel, depth, left, right, false)? {
        return Ok(answer);
    }
    let one_call = same_call(kernel, left, right);
    match mode {
        Mode::Rigid => {
            // A builtin that a literal rule computes, `natural` among them, does
            // not unfold, but two calls of it are still equal by their
            // arguments.
            let one_global = matches!(
                (left.kind(), right.kind()),
                (ValueKind::Global(one, ..), ValueKind::Global(other, ..)) if one == other
            );
            if one_call || one_global {
                // The arguments differ, or could only be told apart by
                // unfolding; the call itself could still unfold or compute to
                // one value.
                return Ok(match call_args(kernel, depth, left, right, Mode::Rigid)? {
                    Answer::Equal => Answer::Equal,
                    Answer::Different | Answer::Unknown => Answer::Unknown,
                });
            }
            if eval::reducible(kernel, left) || eval::reducible(kernel, right) {
                return Ok(Answer::Unknown);
            }
            structural(kernel, depth, left, right, Mode::Rigid)
        }
        Mode::Unfold => {
            let before = kernel.cache.arguments_differ;
            let answer = unfold_lazily(kernel, depth, left.clone(), right.clone());
            kernel.cache.arguments_differ = before;
            answer
        }
    }
}

/// True when `value` is a call, or a variable or a decided hole with
/// eliminations waiting on it: what a body that holds it twice makes
/// conversion compare again.
fn waits(value: &Value) -> bool {
    match value.kind() {
        ValueKind::Global(..) | ValueKind::Fix(..) => true,
        ValueKind::Var(_, spine) | ValueKind::Decided(_, spine, _) => !spine.is_empty(),
        _ => false,
    }
}

/// True when the head of `value` is a global or a local function.
fn is_call(value: &Value) -> bool {
    matches!(value.kind(), ValueKind::Global(..) | ValueKind::Fix(..))
}

/// Two values, their heads unfolded one step at a time until they are found
/// equal or neither unfolds. A list kept as calls, a call of `replicate` or
/// `update`, is read off them, and unfolded only when the other side is no
/// such list.
fn unfold_lazily<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    mut left: Value,
    mut right: Value,
) -> Result<Answer, Refusal> {
    // A side whose head was found not to change: a call of a builtin whose
    // arguments are no literals is reducible and yet stays as it is.
    let (mut left_rests, mut right_rests) = (false, false);
    loop {
        if left.same(&right) {
            return Ok(Answer::Equal);
        }
        if let Some(answer) = repeats(kernel, depth, &left, &right, false)? {
            return Ok(answer);
        }
        // Once the arguments of two calls are found to differ, the bodies
        // they unfold to hold those arguments, and the calls met inside are
        // unfolded at once: compared by their arguments first, they would
        // compare the same arguments again at each level.
        if !kernel.cache.arguments_differ && same_call(kernel, &left, &right) {
            let mark = kernel.cache.levels.len();
            let mut found = call_args(kernel, depth, &left, &right, Mode::Rigid)?;
            if found == Answer::Unknown {
                kernel.cache.levels.truncate(mark);
                found = call_args(kernel, depth, &left, &right, Mode::Unfold)?;
            }
            if found == Answer::Equal {
                return Ok(Answer::Equal);
            }
            kernel.cache.levels.truncate(mark);
            kernel.cache.arguments_differ = true;
        }
        let left_height = unfold_height(kernel, &left, left_rests)?;
        let right_height = unfold_height(kernel, &right, right_rests)?;
        let (unfold_left, unfold_right) = match (left_height, right_height) {
            (None, None) => break,
            (Some(one), Some(other)) => (one >= other, other >= one),
            (one, _) => (one.is_some(), one.is_none()),
        };
        eval::step(kernel, Origin::CHECKER)?;
        if unfold_left {
            match eval::step_through(kernel, &left)? {
                Some(next) => left = next,
                None => left_rests = true,
            }
        }
        if unfold_right {
            match eval::step_through(kernel, &right)? {
                Some(next) => right = next,
                None => right_rests = true,
            }
        }
    }
    if let Some(answer) = repeats(kernel, depth, &left, &right, true)? {
        return Ok(answer);
    }
    let left = unfold_repeat(kernel, left)?;
    let right = unfold_repeat(kernel, right)?;
    if left.same(&right) {
        return Ok(Answer::Equal);
    }
    let answer = structural(kernel, depth, &left, &right, Mode::Unfold)?;
    // Both sides are as far unfolded as they go, so nothing is left that
    // only unfolding could tell, but a `match` they now wait on may be its
    // branch (`lang.md` 2.3).
    if answer != Answer::Equal {
        let left_taken = by_its_indices(kernel, depth, &left)?;
        let right_taken = by_its_indices(kernel, depth, &right)?;
        if left_taken.is_some() || right_taken.is_some() {
            let left = left_taken.unwrap_or(left);
            let right = right_taken.unwrap_or(right);
            return compare(kernel, depth, &left, &right, Mode::Unfold);
        }
    }
    Ok(match answer {
        Answer::Unknown => Answer::Different,
        known => known,
    })
}

/// The definitional height of the head of `value` when the lazy walk may
/// unfold it one step: it is reducible, was not found to stay as it is, and
/// is no call of `replicate` or `update`, which is read as a list kept as
/// calls first.
fn unfold_height<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
    rests: bool,
) -> Result<Option<u32>, Refusal> {
    if rests || kept_head(kernel, value) || !eval::reducible(kernel, value) {
        return Ok(None);
    }
    eval::height(kernel, value).map(Some)
}

/// True when `value` is a call of `replicate` or `update`.
fn kept_head<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> bool {
    let builtins = kernel.signature.builtins();
    matches!(value.kind(), ValueKind::Global(id, ..)
        if builtins.global(Known::PreludeReplicate) == Some(*id) || builtins.global(Known::PreludeUpdate) == Some(*id))
}

/// Two lists kept as calls, closed repeats under writes at closed indices,
/// compared by their calls and never by their cells (`lang.md` 2.11).
/// Different where their counts are. Otherwise equal where their types
/// are and, below the count, their contents at each index either side
/// wrote, and their copies where some index is written on neither side:
/// cell by cell that is every cell, each read in one step. `None` when
/// either side is no such list, or a write of a type that is not the
/// repeat's own, where the cells are compared as they are. `read` says
/// whether the lists under the writes are read by `whnf_to`.
fn repeats<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    read: bool,
) -> Result<Option<Answer>, Refusal> {
    let Some(one) = eval::kept_list(kernel, left, read)? else {
        return Ok(None);
    };
    let Some(other) = eval::kept_list(kernel, right, read)? else {
        return Ok(None);
    };
    if one.count != other.count {
        return Ok(Some(Answer::Different));
    }
    // Each cell of a written list is a `.Prepend` of `Content(T)` of the
    // write that made it, so those types are the repeat's on each side.
    for kept in [&one, &other] {
        if !writes_fit(kernel, depth, kept)? {
            return Ok(None);
        }
    }
    let types = compare(kernel, depth, &one.of, &other.of, Mode::Unfold)?;
    if types != Answer::Equal || one.count == BigUint::ZERO {
        return Ok(Some(types));
    }
    let written: BTreeSet<&BigUint> = one
        .writes
        .iter()
        .chain(&other.writes)
        .map(|(_, index, _)| index)
        .filter(|index| **index < one.count)
        .collect();
    for index in &written {
        let found = compare(
            kernel,
            depth,
            one.below(index),
            other.below(index),
            Mode::Unfold,
        )?;
        if found != Answer::Equal {
            return Ok(Some(found));
        }
    }
    if BigUint::from(written.len()) == one.count {
        return Ok(Some(Answer::Equal));
    }
    compare(kernel, depth, &one.item, &other.item, Mode::Unfold).map(Some)
}

/// True when every write of `kept` is of `Content(T)` with that type the
/// type of the repeat it is over.
fn writes_fit<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    kept: &eval::Kept,
) -> Result<bool, Refusal> {
    if kept.writes.is_empty() {
        return Ok(true);
    }
    let Some(content) = kernel.signature.builtins().type_con(Known::PreludeContent) else {
        return Ok(false);
    };
    for (of, _, _) in &kept.writes {
        let cell = Value::new(ValueKind::type_con(content, few![of.clone()]));
        if compare(kernel, depth, &cell, &kept.of, Mode::Unfold)? != Answer::Equal {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `value` in weak head normal form, when the lazy walk left it at a call
/// of `replicate` or `update`: any other value is as far unfolded as it
/// goes already.
fn unfold_repeat<S: Terms>(kernel: &mut Kernel<'_, S>, value: Value) -> Result<Value, Refusal> {
    if kept_head(kernel, &value) {
        return whnf(kernel, &value);
    }
    Ok(value)
}

/// True when both values are calls of one transparent definition, or of
/// copies of it (`lang.md` 1.4), or of `Fix`es that unfold, so their
/// arguments are worth comparing before either is unfolded.
fn same_call<S: Terms>(kernel: &Kernel<'_, S>, left: &Value, right: &Value) -> bool {
    match (left.kind(), right.kind()) {
        (ValueKind::Global(one, ..), ValueKind::Global(other, ..)) => {
            one == other && eval::unfoldable(kernel, *one) && eval::unfoldable(kernel, *other)
        }
        (ValueKind::Fix(one, ..), ValueKind::Fix(other, ..)) => {
            fix_unfolds(kernel, *one) && fix_unfolds(kernel, *other)
        }
        _ => false,
    }
}

/// The heads and arguments of two calls, compared as `mode` says and with
/// neither call unfolded.
fn call_args<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    match (left.kind(), right.kind()) {
        (ValueKind::Global(id, s, mine), ValueKind::Global(other, t, theirs)) => {
            if !one_definition(kernel, (*id, mine), (*other, theirs), full_calls(s, t)) {
                return Ok(Answer::Different);
            }
            let head = Value::new(ValueKind::Global(*id, Few::new(), mine.clone()));
            spines(kernel, depth, Some(&head), s, t, mode)
        }
        (ValueKind::Fix(one, e, s), ValueKind::Fix(other, f, t)) => {
            let heads = fixes(kernel, depth, (*one, e), (*other, f), mode)?;
            if heads != Answer::Equal {
                return Ok(heads);
            }
            let head = Value::new(ValueKind::Fix(*one, e.clone(), Few::new()));
            spines(kernel, depth, Some(&head), s, t, mode)
        }
        _ => Ok(Answer::Unknown),
    }
}

/// Whether two mentions are of one global, with the nodes at which their
/// instances stand apart gathered as equalities (`lang.md` 1.4). Two calls
/// of one definition are compared by their arguments, so a recursion at a
/// variable is never unfolded to tell two instances apart. Where levels are
/// fixed, only mentions at one instance are one.
fn one_definition<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    (one, mine): (GlobalId, &Instance),
    (other, theirs): (GlobalId, &Instance),
    full: bool,
) -> bool {
    if one != other {
        return false;
    }
    let own = |kernel: &mut Kernel<'_, S>, instance: &Instance| -> Vec<Level> {
        match eval::standing(kernel, one, instance) {
            Some(nodes) => nodes.to_vec(),
            None => eval::own_nodes(kernel, one),
        }
    };
    let (left, right) = (own(kernel, mine), own(kernel, theirs));
    // Only the levels its body names tell two mentions of a definition
    // apart: elsewhere the two bodies are one. A `Binder` level is named only
    // in the types of the binders two full calls both give (`lang.md` 1.4).
    let context = kernel.signature.level_context(one);
    let told = |level: &lus_term::ids::LevelId| match context {
        None => true,
        Some(context) => match context.variance_of(*level) {
            None | Some(Variance::Covariant | Variance::Invariant) => true,
            Some(Variance::Binder) => !full,
            Some(Variance::Irrelevant) => false,
        },
    };
    let places = eval::places(kernel, one).unwrap_or_default();
    // The two marks then mark one term, and their inner levels are one; the
    // marks themselves tell no two mentions apart (`lang.md` 1.4).
    let mark = eval::within_of(kernel, one).and_then(|within| within.mark);
    let levels: Vec<_> = left
        .into_iter()
        .zip(right)
        .enumerate()
        .filter_map(|(place, (mine, theirs))| {
            let level = places.get(place);
            let gathered = match level {
                Some(level) if Some(*level) == mark => eval::Gathered::Marks,
                Some(level) if !told(level) => return None,
                _ => eval::Gathered::Equal,
            };
            Some((mine, theirs, gathered))
        })
        .filter(|(mine, theirs, _)| mine != theirs)
        .collect();
    gather(kernel, levels)
}

/// Whether two spines are both calls that give every argument: a call
/// carries every argument in its one application (`lang.md` 2.3).
fn full_calls(left: &Few<Elim>, right: &Few<Elim>) -> bool {
    matches!(left.first(), Some(Elim::App(_))) && matches!(right.first(), Some(Elim::App(_)))
}

/// Gathers `pairs` for the conversion running: false where the levels are
/// fixed (`lang.md` 1.5), since two marks apart read their inner levels
/// apart.
fn gather<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    pairs: Vec<(Level, Level, eval::Gathered)>,
) -> bool {
    if pairs.is_empty() {
        return true;
    }
    if kernel.cache.levels_fixed > 0 {
        return false;
    }
    kernel.cache.levels.extend(pairs);
    true
}

/// Two mentions of the former `id` at the instances `mine` and `theirs`:
/// the levels a field of it names, each at the node its instance gives it
/// or at its own where it writes none, are made one, as two sorts are, and
/// the levels no field names are no matter (`lang.md` 1.4). False where the
/// two differ and no level may be made one.
fn same_kept<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
    (mine, theirs): (&Instance, &Instance),
    below: Option<&mut Vec<(Level, Level)>>,
) -> bool {
    if mine.is_none() && theirs.is_none() {
        return true;
    }
    let (mine, theirs) = (
        &eval::former_standing(kernel, id, mine),
        &eval::former_standing(kernel, id, theirs),
    );
    let Some(places) = eval::former_places(kernel, id) else {
        return true;
    };
    let variance = |level: lus_term::ids::LevelId| {
        kernel
            .signature
            .former_context(id)
            .and_then(|scheme| scheme.variance_of(level))
            .unwrap_or_default()
    };
    // The mark is one where the two are one type: their inner levels are
    // then one (`lang.md` 1.4).
    let mark = kernel
        .signature
        .former_global(id)
        .and_then(|global| eval::within_of(kernel, global))
        .and_then(|within| within.mark);
    let mut pairs = Vec::new();
    let mut lower = Vec::new();
    for (place, &level) in places.iter().enumerate() {
        let at_most = below.is_some() && variance(level) == Variance::Covariant;
        let gathered = match Some(level) == mark {
            true => eval::Gathered::Marks,
            false if variance(level) == Variance::Irrelevant => continue,
            false => eval::Gathered::Equal,
        };
        let mut node = |instance: &Instance| match instance {
            Some(nodes) => nodes.get(place).copied(),
            None => Some(kernel.levels.of_core(level)),
        };
        let (Some(one), Some(other)) = (node(mine), node(theirs)) else {
            return false;
        };
        if one != other {
            match at_most && gathered == eval::Gathered::Equal {
                true => lower.push((one, other)),
                false => pairs.push((one, other, gathered)),
            }
        }
    }
    if let Some(below) = below {
        below.extend(lower);
    }
    gather(kernel, pairs)
}

/// True when `whnf` would unfold a call of this `Fix`.
fn fix_unfolds<S: Terms>(kernel: &Kernel<'_, S>, id: FixId) -> bool {
    kernel
        .store
        .fix_data(id)
        .is_some_and(|data| data.unfold == Unfold::Transparent)
}

/// Two values whose heads are as far unfolded as `mode` goes.
fn structural<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    let found = shapes(kernel, depth, left, right, mode)?;
    if found != Answer::Different || mode != Mode::Unfold {
        return Ok(found);
    }
    // Two values of a type that is all there is of its values are one
    // where conversion reads that type: the type a variable, a global, a
    // local function or a cast is declared at (`lang.md` 1.5). Conversion
    // asks no other value its type.
    for value in [left, right] {
        if let Some(ty) = declared_at(kernel, depth, value)?
            && skipped(kernel, depth, &ty)?
        {
            return Ok(Answer::Equal);
        }
    }
    Ok(found)
}

/// The type `value` is declared at, where it is a variable of the scope, a
/// global, a local function or a cast with nothing waiting on it. `None`
/// for any other value, and where the type of the variable is not known.
fn declared_at<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    Ok(match value.kind() {
        ValueKind::Var(lvl, spine) if spine.is_empty() => scope_type(kernel, depth, *lvl),
        ValueKind::Global(id, spine, instance) if spine.is_empty() => {
            Some(eval::type_at(kernel, *id, instance, Origin::CHECKER)?)
        }
        ValueKind::Fix(id, env, spine) if spine.is_empty() => {
            let Some(data) = kernel.store.fix_data(*id) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            Some(crate::typing::self_name_type(
                env,
                data.telescope,
                data.result,
                PiClass::Computed,
            ))
        }
        ValueKind::Cast(cast) if cast.spine.is_empty() => Some(cast.to.clone()),
        _ => None,
    })
}

/// The comparison of two values by their forms, as [`structural`] makes it
/// before it reads their types.
fn shapes<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    use ValueKind as V;
    // Two `match`es on proofs of one proposition are told apart by their
    // motives and branches alone: the two proofs are one value (`lang.md`
    // 1.5).
    if let (Some(one), Some(other)) = (on_a_proof(kernel, left)?, on_a_proof(kernel, right)?)
        && compare(kernel, depth, &one.2, &other.2, mode)? == Answer::Equal
    {
        return if one.0 == other.0 {
            match_envs(kernel, depth, one.0, (&one.1, &other.1), mode)
        } else {
            matches(kernel, depth, (one.0, &one.1), (other.0, &other.1), mode)
        };
    }
    match (left.kind(), right.kind()) {
        (V::Lam(one, c), V::Lam(other, d)) => {
            let (found, vars, types) = telescopes(kernel, depth, one, other, mode)?;
            if found != Answer::Equal {
                return Ok(found);
            }
            bind(kernel, depth, types);
            let inner = deeper(depth, vars.len());
            let body = eval::open(kernel, c, &vars, Origin::CHECKER)?;
            let other_body = eval::open(kernel, d, &vars, Origin::CHECKER)?;
            compare(kernel, inner, &body, &other_body, mode)
        }
        (V::Lam(telescope, closure), _) => eta(kernel, depth, telescope, closure, right, mode),
        (_, V::Lam(telescope, closure)) => eta(kernel, depth, telescope, closure, left, mode),
        (V::Cast(..), _) | (_, V::Cast(..)) => casts(kernel, depth, left, right, mode),
        (V::Tuple(one), V::Tuple(other)) => values(kernel, depth, one, other, mode),
        // Eta for tuples and records (`lang.md` 1.5): a value of a tuple type
        // is the tuple of its fields, and a value of a `type` of one
        // constructor that refines no index is that constructor applied to
        // its fields. So a value that waits is compared field by field
        // through its projections.
        (V::Tuple(fields), _) if !fields.is_empty() && waits_on_head(right) => {
            eta_fields(kernel, depth, fields, right, mode, None)
        }
        (_, V::Tuple(fields)) if !fields.is_empty() && waits_on_head(left) => {
            eta_fields(kernel, depth, fields, left, mode, None)
        }
        (V::Ctor(id, args, instance), _) if waits_on_head(right) => {
            match record_fields(kernel, *id, args, instance) {
                Some((fields, declared)) => {
                    eta_fields(kernel, depth, fields, right, mode, declared)
                }
                None => Ok(Answer::Different),
            }
        }
        (_, V::Ctor(id, args, instance)) if waits_on_head(left) => {
            match record_fields(kernel, *id, args, instance) {
                Some((fields, declared)) => eta_fields(kernel, depth, fields, left, mode, declared),
                None => Ok(Answer::Different),
            }
        }
        // Two function types are one only of one kind: `ghost function` is no
        // code and `tracked function` emits none, and a function type whose
        // class is computed is erased where its result and binders say so
        // (`lang.md` 2.5).
        (V::Pi(_, _, one_class), V::Pi(_, _, other_class))
            if one_class != other_class && {
                let cx = scope_at(kernel, depth);
                !one_kind(kernel, &cx, (left, *one_class), (right, *other_class))
            } =>
        {
            Ok(Answer::Different)
        }
        (V::Pi(one, c, _), V::Pi(other, d, _)) => {
            let (found, vars, types) = telescopes(kernel, depth, one, other, mode)?;
            if found != Answer::Equal {
                return Ok(found);
            }
            bind(kernel, depth, types);
            let inner = deeper(depth, vars.len());
            let result = eval::open(kernel, c, &vars, Origin::CHECKER)?;
            let other_result = eval::open(kernel, d, &vars, Origin::CHECKER)?;
            compare(kernel, inner, &result, &other_result, mode)
        }
        // A class written in front of a tuple type is part of the type, as the
        // class of a function type is (`lang.md` 2.13).
        (V::TupleTy(_, one_class), V::TupleTy(_, other_class)) if one_class != other_class => {
            Ok(Answer::Different)
        }
        // A some-type is told from a record by the name of its value, and a
        // cell of one is cut through to the fields of that value, where a
        // record is cut field by field (`lang.md` 2.3, 2.10). So the two are
        // two types, though no other name of a tuple type counts (2.13).
        (V::TupleTy(one, _), V::TupleTy(other, _))
            if crate::forms::is_some_type(kernel, one)?
                != crate::forms::is_some_type(kernel, other)? =>
        {
            Ok(Answer::Different)
        }
        // The fields are compared by mark and by type. Whether a field is
        // found, named or implicit follows from its mark and the class of its
        // type, and is no part of the type: `(left: P, right: Q)` at a fact
        // for `Q` is the tuple type written with that fact (`lang.md` 2.13).
        (V::TupleTy(one, _), V::TupleTy(other, _)) => {
            Ok(telescopes(kernel, depth, one, other, mode)?.0)
        }
        // Two sorts are compared by level alone: the class of a sort selects
        // types and is never a matter of conversion (`lang.md` 1.4).
        (V::Sort(one, _), V::Sort(other, _)) => {
            if one != other {
                if kernel.cache.levels_fixed > 0 {
                    return Ok(Answer::Different);
                }
                kernel
                    .cache
                    .levels
                    .push((*one, *other, eval::Gathered::Equal));
            }
            Ok(Answer::Equal)
        }
        // Two `Equal`s are compared by their arguments, as two applications of
        // one former are: what both stand for would take two values of data
        // apart as deep as they go.
        (V::TypeCon(one, a, mine), V::TypeCon(other, b, theirs)) if one == other => {
            // Two mentions of one former are one type where the levels its
            // fields name are one (`lang.md` 1.4).
            if !same_kept(kernel, *one, (mine, theirs), None) {
                return Ok(Answer::Different);
            }
            let declared = former_telescope(kernel, *one);
            let found = values_declared(kernel, depth, a, b, mode, &mut |_| Ok(declared.clone()))?;
            // An equality of two words and one of two numbers meet as the
            // numbers do: the words are read by `natural` or `integer` (`lang.md`
            // 1.5).
            if found != Answer::Equal
                && crate::equality::is_eq(kernel, *one)
                && crate::equality::words_against_numbers(kernel, a, b)?
            {
                return equalities(kernel, depth, left, right, mode, found);
            }
            Ok(found)
        }
        // An `Equal` against any other form stands for the claim its type
        // computes (`lang.md` 1.5).
        (V::TypeCon(id, ..), _) | (_, V::TypeCon(id, ..))
            if crate::equality::is_eq(kernel, *id) =>
        {
            equalities(kernel, depth, left, right, mode, Answer::Different)
        }
        (V::TypeCon(..), V::TypeCon(..)) => Ok(Answer::Different),
        (V::Ctor(one, a, ..), V::Ctor(other, b, ..)) if one == other => {
            let declared = crate::typing::ctor_telescope(kernel, *one);
            values_declared(kernel, depth, a, b, mode, &mut |_| Ok(declared.clone()))
        }
        (V::Nat(one), V::Nat(other)) => Ok(Answer::of(one == other)),
        (V::Nat(number), V::Ctor(id, args, ..)) | (V::Ctor(id, args, ..), V::Nat(number)) => {
            peel(kernel, depth, number, *id, args, mode)
        }
        (V::Ctor(..), V::Ctor(..)) => Ok(Answer::Different),
        // Two literals of an integer type are one when their types and
        // their bits are (`lang.md` 2.11).
        (V::Integer(ty, one), V::Integer(also, other)) => {
            Ok(Answer::of(ty == also && one == other))
        }
        (V::Str(one), V::Str(other)) => Ok(Answer::of(one == other)),
        (V::Var(one, s), V::Var(other, t)) => {
            if one != other {
                // Two values calls that are no term gave are one where they
                // are the same call under values that convert: the value is
                // the binding's (rule 6 of `lang.md` 1.3).
                let (Some((a, e)), Some((b, f))) = (
                    kernel.cache.bound.get(one).cloned(),
                    kernel.cache.bound.get(other).cloned(),
                ) else {
                    return Ok(Answer::Different);
                };
                if a != b || e.len() != f.len() {
                    return Ok(Answer::Different);
                }
                for (x, y) in e.values().iter().zip(f.values().iter()) {
                    let found = compare(kernel, depth, x, y, mode)?;
                    if found != Answer::Equal {
                        return Ok(Answer::Different);
                    }
                }
            }
            spines(kernel, depth, Some(&Value::var(*one)), s, t, mode)
        }
        (V::Global(one, s, mine), V::Global(other, t, theirs)) => {
            if !one_definition(kernel, (*one, mine), (*other, theirs), full_calls(s, t)) {
                return Ok(Answer::Different);
            }
            let head = Value::new(ValueKind::Global(*one, Few::new(), mine.clone()));
            spines(kernel, depth, Some(&head), s, t, mode)
        }
        (V::Fix(one, e, s), V::Fix(other, f, t)) => {
            let heads = fixes(kernel, depth, (*one, e), (*other, f), mode)?;
            if heads != Answer::Equal {
                return Ok(heads);
            }
            let head = Value::new(ValueKind::Fix(*one, e.clone(), Few::new()));
            spines(kernel, depth, Some(&head), s, t, mode)
        }
        (V::Decided(one, s, e), V::Decided(other, t, f)) => {
            decided(kernel, depth, (*one, s, e), (*other, t, f), mode)
        }
        // Two proofs of one former, written once, in environments that
        // convert, with what waits on them: no rule reads a proof, so they
        // are told apart by nothing else (`lang.md` 1.5).
        (V::Proof(one), V::Proof(other)) if one.term == other.term => {
            let found = envs(kernel, depth, &one.env, &other.env, mode)?;
            if found != Answer::Equal {
                return Ok(found);
            }
            spines(kernel, depth, None, &one.spine, &other.spine, mode)
        }
        (V::Array(one, n), V::Array(other, m)) => {
            let elems = compare(kernel, depth, one, other, mode)?;
            if elems != Answer::Equal {
                return Ok(elems);
            }
            compare(kernel, depth, n, m, mode)
        }
        // Two `Part` literals are equal when their fractions are, and both
        // are in lowest terms (`lang.md` 2.11).
        (V::Frame(one), V::Frame(other)) => compare(kernel, depth, one, other, mode),
        // The address of a field is that field of that record (`lang.md`
        // 2.10).
        (V::FieldAt(one, field), V::FieldAt(other, other_field)) => {
            if field != other_field {
                return Ok(Answer::Different);
            }
            compare(kernel, depth, one, other, mode)
        }
        // The address of the field of a constructor is that field of that
        // constructor in that cell; no law relates two constructors
        // (`lang.md` 2.10).
        (V::ArmAt(one, ctor, field), V::ArmAt(other, other_ctor, other_field)) => {
            if ctor != other_ctor || field != other_field {
                return Ok(Answer::Different);
            }
            compare(kernel, depth, one, other, mode)
        }
        // Equal literals share one id in the store.
        (V::Bytes(one), V::Bytes(other)) | (V::FrozenStr(one), V::FrozenStr(other)) => {
            Ok(Answer::of(one == other))
        }
        // Two mentions of `.pointer` of one constant are one address
        // (`lang.md` 2.15).
        (V::ConstantAt(one), V::ConstantAt(other))
        | (V::FrozenConstant(one), V::FrozenConstant(other)) => Ok(Answer::of(one == other)),
        // Two addresses of closed values are one where the types and the
        // values are: one value of one type is one address (`lang.md` 2.15).
        // The type says what the value is laid out as in static data, which
        // a list literal alone does not say, so it is compared too.
        (V::ValueAt(one_ty, one), V::ValueAt(other_ty, other))
        | (V::FrozenValue(one_ty, one), V::FrozenValue(other_ty, other)) => {
            let types = compare(kernel, depth, one_ty, other_ty, mode)?;
            if types != Answer::Equal {
                return Ok(types);
            }
            compare(kernel, depth, one, other, mode)
        }
        _ => Ok(Answer::Different),
    }
}

/// Two values one of which at least is an `Equal`, which compared as they
/// stand gave `found`: each `Equal` is read as the claim it stands for
/// (`lang.md` 1.5), and the two are compared again where one changed. In
/// the mode that unfolds nothing, a change could only be told by computing,
/// so the answer is then `Unknown`.
fn equalities<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
    found: Answer,
) -> Result<Answer, Refusal> {
    let cx = scope_at(kernel, depth);
    let one = crate::equality::unfolded(kernel, &cx, left)?;
    let other = crate::equality::unfolded(kernel, &cx, right)?;
    if one.is_none() && other.is_none() {
        return Ok(found);
    }
    if mode == Mode::Rigid {
        return Ok(Answer::Unknown);
    }
    let one = one.unwrap_or_else(|| left.clone());
    let other = other.unwrap_or_else(|| right.clone());
    let one = whnf(kernel, &one)?;
    let other = whnf(kernel, &other)?;
    compare(kernel, depth, &one, &other, mode)
}

/// Two values one of which at least is a `cast` (`lang.md` 1.5).
/// Cast-Reflexivity is tried on the left, then on the right: a cast whose two
/// types convert is its value, whatever its proof. Then a cast that computes
/// is compared as what it computes to, the left first. Then two casts are one
/// where their types, their values and what waits on them are. Last, a tuple
/// or a record against a cast is compared through its projections, as
/// against any value that waits.
fn casts<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    left: &Value,
    right: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    use ValueKind as V;
    if let Some(dropped) = refl(kernel, depth, left, mode)? {
        return compare(kernel, depth, &dropped, right, mode);
    }
    if let Some(dropped) = refl(kernel, depth, right, mode)? {
        return compare(kernel, depth, left, &dropped, mode);
    }
    // A cast is no call, so the lazy walk does not unfold it, and its step
    // is taken here: a projection or a `match` waiting on it reaches the
    // fields it computes to (`lang.md` 1.5, 2.10). The mode that unfolds
    // nothing takes no step.
    if mode == Mode::Unfold {
        if let Some(computed) = cast_computed(kernel, left)? {
            return compare(kernel, depth, &computed, right, mode);
        }
        if let Some(computed) = cast_computed(kernel, right)? {
            return compare(kernel, depth, left, &computed, mode);
        }
    }
    match (left.kind(), right.kind()) {
        (V::Cast(one), V::Cast(other)) => {
            let (s, t) = (&one.spine, &other.spine);
            for (a, b) in [
                (&one.from, &other.from),
                (&one.to, &other.to),
                (&one.value, &other.value),
            ] {
                let found = compare(kernel, depth, a, b, mode)?;
                if found != Answer::Equal {
                    return Ok(found);
                }
            }
            spines(kernel, depth, None, s, t, mode)
        }
        (V::Tuple(fields), _) if !fields.is_empty() => {
            eta_fields(kernel, depth, fields, right, mode, None)
        }
        (_, V::Tuple(fields)) if !fields.is_empty() => {
            eta_fields(kernel, depth, fields, left, mode, None)
        }
        (V::Ctor(id, args, instance), _) | (_, V::Ctor(id, args, instance)) => {
            let other = if matches!(left.kind(), V::Ctor(..)) {
                right
            } else {
                left
            };
            match record_fields(kernel, *id, args, instance) {
                Some((fields, declared)) => {
                    eta_fields(kernel, depth, fields, other, mode, declared)
                }
                None => Ok(Answer::Different),
            }
        }
        _ => Ok(Answer::Different),
    }
}

/// What `value` is once Cast-Reflexivity drops it, when it is a `cast` whose two
/// types convert, or whose target is a proposition: its value, with what
/// waited on the cast. `None` for any
/// other value. In the mode that unfolds nothing, two types that only
/// computing could tell apart leave the cast as it is.
fn refl<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    value: &Value,
    mode: Mode,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::Cast(held) = value.kind() else {
        return Ok(None);
    };
    let (from, to, cast, spine) = (&held.from, &held.to, &held.value, &held.spine);
    // Between two propositions a cast is its value, as any proof is
    // (`lang.md` 1.5).
    let cx = scope_at(kernel, depth);
    if !crate::claims::is_claim(kernel, &cx, to)? {
        kernel.cache.levels_fixed = kernel.cache.levels_fixed.saturating_add(1);
        let found = compare(kernel, depth, from, to, mode);
        kernel.cache.levels_fixed = kernel.cache.levels_fixed.saturating_sub(1);
        if found? != Answer::Equal {
            return Ok(None);
        }
    }
    let dropped = eval::replay(kernel, cast.clone(), spine, Origin::CHECKER)?;
    Ok(Some(whnf(kernel, &dropped)?))
}

/// What `value` computes to in weak head normal form, when it is a `cast`
/// that computes on its two types and its value, or with a projection or a
/// `match` waiting on it that reads the constructor under it (`lang.md` 1.5,
/// 2.10). `None` for any other value.
fn cast_computed<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    let ValueKind::Cast(held) = value.kind() else {
        return Ok(None);
    };
    let (from, to, cast, spine) = (&held.from, &held.to, &held.value, &held.spine);
    let from = whnf(kernel, from)?;
    let to = whnf(kernel, to)?;
    match eval::cast_computed(kernel, (&from, &to), cast, spine)? {
        Some(computed) => Ok(Some(whnf(kernel, &computed)?)),
        None => Ok(None),
    }
}

/// True when `value` is stuck on a head that no rule takes apart: a
/// variable, a global or a local function that does not unfold, or a
/// decided term, each with what waits on it. Such a value of a tuple or
/// record type is the tuple or record of its projections (`lang.md` 1.5).
fn waits_on_head(value: &Value) -> bool {
    matches!(
        value.kind(),
        ValueKind::Var(..)
            | ValueKind::Global(..)
            | ValueKind::Fix(..)
            | ValueKind::Decided(..)
            | ValueKind::Proof(..)
    )
}

/// The fields of `arguments`, a constructor applied to its parameters and its
/// fields, when its type has that constructor alone, no index and at least
/// one field: a record, which eta takes apart (`lang.md` 1.5). With them,
/// the binders of the fields at those parameters. `None` for any other
/// constructor, and for one not applied to all it takes. A type of no field
/// is one value where its declared type is read, by the rule of tokens: a
/// value that waits against its one constructor here could be of any type.
fn record_fields<'v, S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: CtorId,
    args: &'v [Value],
    instance: &crate::value::Instance,
) -> Option<(&'v [Value], Option<Telescope>)> {
    let decl = kernel.signature.ctor(id)?;
    let owner = kernel.signature.type_con(decl.type_con)?;
    if owner.ctors.len() != 1
        || kernel.store.telescope_len(owner.own_indices) != 0
        || crate::quotient::is_quotient(kernel, decl.type_con)
    {
        return None;
    }
    let (params, fields) = eval::ctor_shape(kernel, id)?;
    if fields == 0 || args.len() != params + fields {
        return None;
    }
    // The field types stand at the levels of the instance (`lang.md` 1.4).
    let base = eval::former_env(kernel, decl.type_con, instance);
    let declared = Telescope::of_term(base.extend(args.get(..params)?), decl.own_fields);
    Some((args.get(params..)?, Some(declared)))
}

/// `fields` against `other`, a value that waits, field by field: each field
/// against the projection of `other` at its number. Where `declared` gives
/// the binders of the fields, two that differ are skipped where the type of
/// their binder is all there is of its values (`lang.md` 1.5).
fn eta_fields<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    fields: &[Value],
    other: &Value,
    mode: Mode,
    declared: Option<Telescope>,
) -> Result<Answer, Refusal> {
    let mut projected = Vec::with_capacity(fields.len());
    for at in 0..fields.len() {
        let number = u32::try_from(at).map_err(|_| kernel.refuse(Origin::CHECKER, Why::Limit))?;
        projected.push(eval::project(kernel, other, number, Origin::CHECKER)?);
    }
    values_declared(kernel, depth, fields, &projected, mode, &mut |_| {
        Ok(declared.clone())
    })
}

/// The level `count` binders below `depth`.
fn deeper(depth: Lvl, count: usize) -> Lvl {
    Lvl(depth
        .0
        .saturating_add(u32::try_from(count).unwrap_or(u32::MAX)))
}

/// Two telescopes, binder by binder: the same number of binders, the same
/// mark on each, and convertible types, each under fresh variables for the
/// binders before it. The names, the defaults and which binders are
/// implicit do not count: a call reads the roles of the type it goes
/// through (`lang.md` 2.3). The fresh variables are returned with the
/// answer, for what stands under the binders.
fn telescopes<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    one: &Telescope,
    other: &Telescope,
    mode: Mode,
) -> Result<(Answer, Vec<Value>, Vec<Value>), Refusal> {
    let left = binders(kernel, one, Origin::CHECKER)?;
    let right = binders(kernel, other, Origin::CHECKER)?;
    if left.len() != right.len() {
        return Ok((Answer::Different, Vec::new(), Vec::new()));
    }
    let vars = fresh(depth, left.len());
    let mut types = Vec::with_capacity(left.len());
    for (at, (a, b)) in left.iter().zip(&right).enumerate() {
        if a.written != b.written || a.key != b.key {
            return Ok((Answer::Different, vars, types));
        }
        let earlier = vars.get(..at).unwrap_or(&[]);
        let a_ty = binder_type(kernel, one, a, earlier)?;
        let b_ty = binder_type(kernel, other, b, earlier)?;
        bind(kernel, depth, types.iter().cloned());
        let found = compare(kernel, deeper(depth, at), &a_ty, &b_ty, mode)?;
        types.push(a_ty);
        if found != Answer::Equal {
            return Ok((found, vars, types));
        }
    }
    Ok((Answer::Equal, vars, types))
}

/// Eta for functions: a function against a value that is not one compares
/// the body with the value called on fresh variables.
fn eta<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    telescope: &Telescope,
    closure: &Closure,
    other: &Value,
    mode: Mode,
) -> Result<Answer, Refusal> {
    if !callable(kernel, other) {
        return Ok(Answer::Different);
    }
    let count = binder_count(kernel, telescope, Origin::CHECKER)?;
    let vars = fresh(depth, count);
    let list = binders(kernel, telescope, Origin::CHECKER)?;
    let mut types = Vec::with_capacity(list.len());
    for (at, binder) in list.iter().enumerate() {
        let earlier = vars.get(..at).unwrap_or(&[]);
        types.push(binder_type(kernel, telescope, binder, earlier)?);
    }
    bind(kernel, depth, types);
    let body = open(kernel, closure, &vars, Origin::CHECKER)?;
    let called = eval::apply(kernel, other, vars, Origin::CHECKER)?;
    compare(kernel, deeper(depth, count), &body, &called, mode)
}

/// True when a value in weak head normal form can be called: a stuck head,
/// or a constructor or a type former that waits for arguments.
fn callable<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> bool {
    match value.kind() {
        ValueKind::Var(..)
        | ValueKind::Global(..)
        | ValueKind::Fix(..)
        | ValueKind::Cast(..)
        | ValueKind::Proof(..) => true,
        ValueKind::Decided(..) => true,
        ValueKind::Ctor(id, args, ..) => {
            eval::ctor_shape(kernel, *id).is_some_and(|(p, f)| args.len() < p + f)
        }
        ValueKind::TypeCon(id, args, ..) => kernel.signature.type_con(*id).is_some_and(|decl| {
            let arity = kernel.store.telescope_len(decl.own_params) as usize
                + kernel.store.telescope_len(decl.own_indices) as usize;
            args.len() < arity
        }),
        _ => false,
    }
}

/// A literal against a constructor of `Natural`: `zero` is `0`, and `successor(x)` is
/// `n` when `x` is `n - 1` (`lang.md` 2.11). The literal is peeled, never the
/// other side counted.
fn peel<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    number: &BigUint,
    id: CtorId,
    args: &[Value],
    mode: Mode,
) -> Result<Answer, Refusal> {
    let builtins = kernel.signature.builtins();
    if builtins.ctor(Known::PreludeNaturalZero) == Some(id) {
        return Ok(Answer::of(args.is_empty() && *number == BigUint::ZERO));
    }
    if builtins.ctor(Known::PreludeNaturalSuccessor) != Some(id) || *number == BigUint::ZERO {
        return Ok(Answer::Different);
    }
    let [pred] = args else {
        return Ok(Answer::Different);
    };
    // A chain of `.Successor` against a number is read in a loop, one `.Successor`
    // for one less: the closed length of a long list is a chain as long as
    // the list, and its depth is no depth of the term.
    let mut less = number - 1u32;
    let mut pred = pred.clone();
    while mode == Mode::Unfold && less > BigUint::ZERO {
        eval::step(kernel, Origin::CHECKER)?;
        let next = eval::whnf(kernel, &pred)?;
        let inner = match next.kind() {
            ValueKind::Ctor(id, args, ..)
                if builtins.ctor(Known::PreludeNaturalSuccessor) == Some(*id) =>
            {
                match args.as_slice() {
                    [inner] => inner.clone(),
                    _ => break,
                }
            }
            _ => break,
        };
        less -= 1u32;
        pred = inner;
    }
    let less = Value::new(ValueKind::Nat(less));
    compare(kernel, depth, &less, &pred, mode)
}

/// The binders of the former `id`: its parameters, then its indices under
/// them.
fn former_telescope<S: Terms>(kernel: &Kernel<'_, S>, id: TypeConId) -> Option<Telescope> {
    let decl = kernel.signature.type_con(id)?;
    Some(Telescope {
        env: Env::new(),
        id: decl.own_params,
        rest: Some(decl.own_indices),
        implicit_first: false,
        made: None,
    })
}

/// The binders of the call that `head`, given the eliminations `before`,
/// waits for: its type then, as a function type. `None` where the type of
/// the head is not known, or is no function type there.
fn declared_after<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    head: &Value,
    before: &[Elim],
) -> Result<Option<Telescope>, Refusal> {
    let ty = match head.kind() {
        ValueKind::Var(lvl, _) => match scope_type(kernel, depth, *lvl) {
            Some(ty) => ty,
            None => return Ok(None),
        },
        ValueKind::Global(id, _, instance) => {
            eval::type_at(kernel, *id, instance, Origin::CHECKER)?
        }
        ValueKind::Fix(id, env, _) => {
            let Some(data) = kernel.store.fix_data(*id) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            crate::typing::self_name_type(env, data.telescope, data.result, PiClass::Computed)
        }
        _ => return Ok(None),
    };
    let Some(ty) = crate::class::type_after(kernel, head, &ty, before)? else {
        return Ok(None);
    };
    Ok(match whnf(kernel, &ty)?.kind() {
        ValueKind::Pi(telescope, _, _) => Some(telescope.clone()),
        _ => None,
    })
}

/// Where [`values_declared`] reads the binders of the values it compares,
/// when two of them differ: `None` where no type is known.
type Declared<'f, S> = dyn FnMut(&mut Kernel<'_, S>) -> Result<Option<Telescope>, Refusal> + 'f;

/// Two lists of values, pairwise, each of the type its binder in the
/// telescope `declared` gives, read at the values before it on the left. A
/// pair that is not equal is skipped where that type is a claim or is all
/// there is of its values (`lang.md` 1.5); the first other pair that is not
/// equal gives the answer. `declared` is asked only where a pair differs,
/// and once.
fn values_declared<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    one: &[Value],
    other: &[Value],
    mode: Mode,
    declared: &mut Declared<'_, S>,
) -> Result<Answer, Refusal> {
    if one.len() != other.len() {
        return Ok(Answer::Different);
    }
    let mut read: Option<Option<(Telescope, Vec<Binder>)>> = None;
    for (at, (a, b)) in one.iter().zip(other).enumerate() {
        let mark = kernel.cache.levels.len();
        let found = compare(kernel, depth, a, b, mode)?;
        if found == Answer::Equal {
            continue;
        }
        if read.is_none() {
            let telescope = declared(kernel)?;
            read = Some(match telescope {
                Some(telescope) => {
                    let list = binders(kernel, &telescope, Origin::CHECKER)?;
                    Some((telescope, list))
                }
                None => None,
            });
        }
        if let Some(Some((telescope, list))) = &read
            && let Some(binder) = list.get(at)
        {
            let earlier = one.get(..at).unwrap_or(&[]);
            let ty = binder_type(kernel, telescope, binder, earlier)?;
            if skipped(kernel, depth, &ty)? {
                // Two values of the type are one: what the comparison of
                // the two found of levels does not hold.
                kernel.cache.levels.truncate(mark);
                continue;
            }
        }
        return Ok(found);
    }
    Ok(Answer::Equal)
}

/// Two lists of values, pairwise. The first pair that is not equal gives the
/// answer.
fn values<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    one: &[Value],
    other: &[Value],
    mode: Mode,
) -> Result<Answer, Refusal> {
    if one.len() != other.len() {
        return Ok(Answer::Different);
    }
    for (a, b) in one.iter().zip(other) {
        let found = compare(kernel, depth, a, b, mode)?;
        if found != Answer::Equal {
            return Ok(found);
        }
    }
    Ok(Answer::Equal)
}

/// Two environments, variable by variable.
fn envs<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    one: &Env,
    other: &Env,
    mode: Mode,
) -> Result<Answer, Refusal> {
    if one.same(other) {
        return Ok(Answer::Equal);
    }
    if one.len() != other.len() {
        return Ok(Answer::Different);
    }
    values(kernel, depth, &one.values(), &other.values(), mode)
}

/// The environments of two stuck values of one `match`, at what its terms
/// read (`lang.md` 2.3): its motive, its branches and its catch-all, not its
/// scrutinee, which is the value both wait on, nor the address and the
/// access a `match` on an address names (2.6). A variable those terms read
/// whole is compared whole, one they read only through fields is compared
/// at each of those fields, and one they never name is not compared, since
/// no branch can tell two values of it apart.
///
/// # Cost
///
/// One [`taken`] of the terms of the `match`, linear in their distinct
/// subterms, at each comparison of two such values, then one comparison
/// for each variable read whole and one for each path of fields.
fn match_envs<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    id: MatchId,
    (one, other): (&Env, &Env),
    mode: Mode,
) -> Result<Answer, Refusal> {
    if one.same(other) {
        return Ok(Answer::Equal);
    }
    if one.len() != other.len() {
        return Ok(Answer::Different);
    }
    let Ok(parts) = lus_term::children::children(kernel.store, kernel.signature, Term::Match(id))
    else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let mut memo = FxMap::default();
    let mut read = BTreeMap::new();
    // The first part is the scrutinee, and the address and the access of a
    // `match` on an address come last.
    let place = match kernel.store.match_data(id).and_then(|data| data.place) {
        Some(_) => 2,
        None => 0,
    };
    let kept = parts.len().saturating_sub(place);
    for part in parts.iter().take(kept).skip(1) {
        let Some(node) = kernel.store.term(part.term) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let inner = taken(kernel, part.term, node, &mut memo)?;
        join(&mut read, &inner, part.binders);
    }
    for (ix, how) in read {
        let (Some(a), Some(b)) = (one.get(Ix(ix)), other.get(Ix(ix))) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let (a, b) = (a.clone(), b.clone());
        let pairs = match how {
            Taken::Whole => vec![(a, b)],
            Taken::Fields(paths) => {
                let mut pairs = Vec::new();
                for path in paths {
                    let (mut x, mut y) = (a.clone(), b.clone());
                    for field in path {
                        x = eval::project(kernel, &x, field, Origin::CHECKER)?;
                        y = eval::project(kernel, &y, field, Origin::CHECKER)?;
                    }
                    pairs.push((x, y));
                }
                pairs
            }
        };
        for (x, y) in pairs {
            let found = compare(kernel, depth, &x, &y, mode)?;
            if found != Answer::Equal {
                return Ok(found);
            }
        }
    }
    Ok(Answer::Equal)
}

/// What a term reads of the variables it does not bind, by index: `None`
/// when it reads none. The answer of a subterm is shared by every term that
/// holds it, so a subterm met again costs a count and not a copy.
type Reads = Option<Rc<BTreeMap<u32, Taken>>>;

/// How the terms of a `match` read one variable they do not bind.
#[derive(Clone)]
enum Taken {
    /// Somewhere as a whole value.
    Whole,
    /// Only through fields: each path is the field numbers taken from the
    /// variable outward.
    Fields(BTreeSet<Vec<u32>>),
}

/// What the term `node`, stored at `id`, reads of the variables it does
/// not bind, by their index where it stands. A chain of projections that
/// ends at a variable reads those fields of it; a variable anywhere else is
/// read whole. `memo` holds the answer for each subterm already read.
///
/// # Cost
///
/// Linear in the distinct subterms of the term that `memo` does not hold
/// yet; each answer is joined into its parent's, and one met again is
/// shared, not copied.
fn taken<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TermId,
    node: Term,
    memo: &mut FxMap<TermId, Reads>,
) -> Result<Reads, Refusal> {
    if let Some(known) = memo.get(&id) {
        return Ok(known.clone());
    }
    let mut out = BTreeMap::new();
    let mut path = Vec::new();
    let mut at = node;
    while let Term::Proj(inner, field, _) = at {
        path.push(field);
        let Some(next) = kernel.store.term(inner) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        at = next;
    }
    match at {
        Term::Var(ix) if path.is_empty() => {
            out.insert(ix.0, Taken::Whole);
        }
        Term::Var(ix) => {
            path.reverse();
            out.insert(ix.0, Taken::Fields(BTreeSet::from([path])));
        }
        _ => {
            let Ok(children) = lus_term::children::children(kernel.store, kernel.signature, node)
            else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            // The scrutinee of a `match` on a proof, its first part, is no
            // value it reads: two such `match`es are compared by the
            // proposition, the motive and the branches (`lang.md` 1.5).
            let on_a_proof = match node {
                Term::Match(id) => kernel
                    .store
                    .match_data(id)
                    .is_some_and(|data| data.of.is_some()),
                _ => false,
            };
            for child in children.iter().skip(usize::from(on_a_proof)).copied() {
                let Some(inner) = kernel.store.term(child.term) else {
                    return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
                };
                enter(kernel, Origin::CHECKER)?;
                let read = taken(kernel, child.term, inner, memo);
                leave(kernel);
                join(&mut out, &read?, child.binders);
            }
        }
    }
    let out = (!out.is_empty()).then(|| Rc::new(out));
    memo.insert(id, out.clone());
    Ok(out)
}

/// Adds to `out` what a part read, its indices taken out from under the
/// `binders` it stands under: a variable read whole anywhere is read whole.
fn join(out: &mut BTreeMap<u32, Taken>, read: &Reads, binders: u32) {
    let Some(read) = read else {
        return;
    };
    for (ix, how) in read.iter() {
        let Some(free) = ix.checked_sub(binders) else {
            continue;
        };
        match (out.get_mut(&free), how) {
            (Some(Taken::Whole), _) => {}
            (Some(Taken::Fields(mine)), Taken::Fields(paths)) => mine.extend(paths.iter().cloned()),
            _ => {
                out.insert(free, how.clone());
            }
        }
    }
}

/// Whether two function types written with two classes are of one kind
/// (`lang.md` 1.5, 2.5): one is written `ghost` and the other, with its
/// class computed in `cx`, is erased. A refusal while reading it is an
/// answer of two.
///
/// # Cost
///
/// One [`kinds_apart`].
///
/// # Mirrors
///
/// `lus_core::conv::Conversion::one_kind`, two function types of one kind
/// (`lang.md` 2.5).
///
/// # Called by
///
/// [`structural`], `crate::eval::cast_step`.
pub(crate) fn one_kind<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    left: (&Value, lus_term::term::PiClass),
    right: (&Value, lus_term::term::PiClass),
) -> bool {
    matches!(kinds_apart(kernel, cx, left, right), Ok(Some(false)))
}

/// Whether two function types, written with the classes beside them, are of
/// two kinds in `cx` (`lang.md` 1.5, 2.5): `Some(false)` where they are of
/// one kind, one class written twice or a written `ghost` against a class
/// computed `ghost`; `Some(true)` where they certainly are not; `None` where
/// the computed class reads a class not known yet, which an instance of the
/// variables of `cx` may make `ghost`. A computed class is `ghost` or
/// `free`, never `tracked`.
///
/// # Cost
///
/// For a written `ghost` against a computed class, one
/// [`crate::class::known_kind_of_function`] of the function type whose class
/// is computed; constant otherwise.
///
/// # Called by
///
/// [`one_kind`], `crate::equality::types`.
pub(crate) fn kinds_apart<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    left: (&Value, lus_term::term::PiClass),
    right: (&Value, lus_term::term::PiClass),
) -> Result<Option<bool>, Refusal> {
    use lus_term::term::PiClass;
    if left.1 == right.1 {
        return Ok(Some(false));
    }
    let computed = match (left.1, right.1) {
        (PiClass::Zero, PiClass::Computed) => right.0,
        (PiClass::Computed, PiClass::Zero) => left.0,
        _ => return Ok(Some(true)),
    };
    Ok(
        match crate::class::known_kind_of_function(kernel, cx, computed)? {
            Some(lus_term::check::Kind::Erased) => Some(false),
            Some(_) => Some(true),
            None => None,
        },
    )
}

/// Two spines of the head `head`, elimination by elimination. Two
/// arguments whose binder is declared of a claim, or of a type that is all
/// there is of its values, are skipped (`lang.md` 1.5): the type of the
/// head is read through the eliminations before, on the left, where two
/// arguments differ. With no head, every argument is compared.
fn spines<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    head: Option<&Value>,
    one: &[Elim],
    other: &[Elim],
    mode: Mode,
) -> Result<Answer, Refusal> {
    if one.len() != other.len() {
        return Ok(Answer::Different);
    }
    for (at, (a, b)) in one.iter().zip(other).enumerate() {
        let found = match (a, b) {
            (Elim::App(x), Elim::App(y)) => {
                let before = one.get(..at).unwrap_or(&[]);
                values_declared(kernel, depth, x, y, mode, &mut |kernel| match head {
                    Some(head) => declared_after(kernel, depth, head, before),
                    None => Ok(None),
                })?
            }
            (Elim::Proj(x), Elim::Proj(y)) => Answer::of(x == y),
            (Elim::Match(x, e), Elim::Match(y, f)) if x == y => {
                match_envs(kernel, depth, *x, (e, f), mode)?
            }
            (Elim::Match(x, e), Elim::Match(y, f)) => {
                matches(kernel, depth, (*x, e), (*y, f), mode)?
            }
            _ => Answer::Different,
        };
        if found != Answer::Equal {
            return Ok(found);
        }
    }
    Ok(Answer::Equal)
}

/// Two local functions: the same `Fix` in convertible environments, or two
/// `Fix`es of different ids (one term written twice, or a copy of it) that
/// hold the same thing. Those are compared as functions: the same kind and
/// `unfold`, the same binders, and the same result and body under fresh
/// variables for the binders and one fresh variable for the function itself
/// on both sides, so a call of itself inside is compared by its arguments
/// and never unfolded here.
fn fixes<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    (one, e): (FixId, &Env),
    (other, f): (FixId, &Env),
    mode: Mode,
) -> Result<Answer, Refusal> {
    if one == other {
        return envs(kernel, depth, e, f, mode);
    }
    let store = kernel.store;
    let (Some(a), Some(b)) = (store.fix_data(one), store.fix_data(other)) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if a.kind != b.kind || a.unfold != b.unfold {
        return Ok(Answer::Different);
    }
    let left = Telescope::of_term(e.clone(), a.telescope);
    let right = Telescope::of_term(f.clone(), b.telescope);
    let (found, vars, types) = telescopes(kernel, depth, &left, &right, mode)?;
    if found != Answer::Equal {
        return Ok(found);
    }
    bind(kernel, depth, types);
    let inner = deeper(depth, vars.len());
    let result = eval::eval(kernel, &e.extend(&vars), a.result)?;
    let other_result = eval::eval(kernel, &f.extend(&vars), b.result)?;
    let found = compare(kernel, inner, &result, &other_result, mode)?;
    if found != Answer::Equal {
        return Ok(found);
    }
    // The local function itself is of the function type it writes, a type
    // the comparison knows (`lang.md` 1.5).
    let self_type = crate::typing::self_name_type(e, a.telescope, a.result, PiClass::Computed);
    bind(kernel, inner, [self_type]);
    let itself = Value::var(inner);
    let body = eval::eval(kernel, &e.extend(&vars).push(itself.clone()), a.body)?;
    let other_body = eval::eval(kernel, &f.extend(&vars).push(itself), b.body)?;
    compare(kernel, deeper(inner, 1), &body, &other_body, mode)
}

/// Two stuck `match`es of different ids on the same scrutinee: one term
/// written twice, or a copy of it. They are equal when their motives and
/// their branches are, each under fresh variables for what it binds.
fn matches<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    (one, e): (MatchId, &Env),
    (other, f): (MatchId, &Env),
    mode: Mode,
) -> Result<Answer, Refusal> {
    let store = kernel.store;
    let (Some(a), Some(b)) = (store.match_data(one), store.match_data(other)) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if a.type_con != b.type_con {
        return Ok(Answer::Different);
    }
    let var = fresh(depth, 1);
    bind(kernel, depth, [unknown()]);
    let motive = eval::eval(kernel, &e.extend(&var), a.motive)?;
    let other_motive = eval::eval(kernel, &f.extend(&var), b.motive)?;
    let found = compare(kernel, deeper(depth, 1), &motive, &other_motive, mode)?;
    if found != Answer::Equal {
        return Ok(found);
    }
    let (left, right) = (store.branches(a.branches), store.branches(b.branches));
    if left.len() != right.len() {
        return Ok(Answer::Different);
    }
    for (x, y) in left.iter().zip(right) {
        if x.ctor != y.ctor {
            return Ok(Answer::Different);
        }
        // A constructor's branch binds its fields; the branch of a tuple
        // binds one variable for each name it gives.
        let count = match x.ctor {
            Some(ctor) => match eval::ctor_shape(kernel, ctor) {
                Some((_, fields)) => fields,
                None => return Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
            },
            None => {
                if x.names.len() != y.names.len() {
                    return Ok(Answer::Different);
                }
                x.names.len() as usize
            }
        };
        // The body stands under the hypotheses of its branch after the
        // fields (`lang.md` 2.6): one more variable for each.
        let (mine, theirs) = (
            store.telescope_len(x.hypotheses),
            store.telescope_len(y.hypotheses),
        );
        if mine != theirs {
            return Ok(Answer::Different);
        }
        let count = count.saturating_add(mine as usize);
        let vars = fresh(depth, count);
        bind(kernel, depth, std::iter::repeat_with(unknown).take(count));
        let body = eval::eval(kernel, &e.extend(&vars), x.body)?;
        let other_body = eval::eval(kernel, &f.extend(&vars), y.body)?;
        let found = compare(kernel, deeper(depth, count), &body, &other_body, mode)?;
        if found != Answer::Equal {
            return Ok(found);
        }
    }
    match (a.default, b.default) {
        (None, None) => Ok(Answer::Equal),
        (Some(x), Some(y)) => {
            let body = eval::eval(kernel, e, x)?;
            let other_body = eval::eval(kernel, f, y)?;
            compare(kernel, depth, &body, &other_body, mode)
        }
        _ => Ok(Answer::Different),
    }
}

/// Two decided terms are one term when their goals convert, whatever each
/// used and wherever each was decided: nothing else of the two is compared
/// (`lang.md` 3.1). The goal of a decided term is its type at what it is
/// applied to, so two holes of one fact under two scopes are one proof,
/// though they are applied to the names of two scopes.
///
/// What is left of each spine after the arguments is no part of the decided
/// term: it is what the proof is given to, and is compared as any spine is.
fn decided<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    (one, s, e): (DecidedId, &[Elim], &Env),
    (other, t, f): (DecidedId, &[Elim], &Env),
    mode: Mode,
) -> Result<Answer, Refusal> {
    let goal = decided_goal(kernel, (one, e), s)?;
    let other_goal = decided_goal(kernel, (other, f), t)?;
    let (Some((goal, rest)), Some((other_goal, other_rest))) = (goal, other_goal) else {
        // A term that has no type at its arguments is one term only with
        // itself.
        if one != other {
            return Ok(Answer::Different);
        }
        return spines(kernel, depth, None, s, t, mode);
    };
    let goals = compare(kernel, depth, &goal, &other_goal, mode)?;
    if goals != Answer::Equal {
        return Ok(goals);
    }
    spines(kernel, depth, None, rest, other_rest, mode)
}

/// The goal of the decided term `id` at `spine`: its type at the arguments
/// it is applied to, and what of the spine comes after them. The stored goal
/// is closed, and each list of arguments fills one function type of it. The
/// proof of an equation of a machine extern has the type that equation gives
/// at its literals (`lang.md` 2.15). `None` when the arguments do not fit
/// the goal.
///
/// # Cost
///
/// One evaluation of the stored goal, and for each list of arguments one
/// [`crate::eval::whnf`] of the function type it fills and one opening of
/// its binders at those arguments.
pub(crate) fn decided_goal<'a, S: Terms>(
    kernel: &mut Kernel<'_, S>,
    (id, at): (DecidedId, &Env),
    spine: &'a [Elim],
) -> Result<Option<(Value, &'a [Elim])>, Refusal> {
    let mut rest = spine;
    let mut goal = match eval::equation_hole(kernel, id) {
        Some(hole) => {
            let Some((Elim::App(args), after)) = spine.split_first() else {
                return Ok(None);
            };
            let Some(ty) = eval::hole_type(kernel, hole, args)? else {
                return Ok(None);
            };
            rest = after;
            ty
        }
        None => {
            let Some(data) = kernel.store.decided(id) else {
                return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
            };
            // The goal names no variable, and its levels are those the
            // hole was read at (`lang.md` 1.4).
            eval::eval(kernel, at, data.goal)?
        }
    };
    while let Some((Elim::App(args), after)) = rest.split_first() {
        let normal = whnf(kernel, &goal)?;
        let ValueKind::Pi(telescope, closure, _) = normal.kind() else {
            return Ok(None);
        };
        if binder_count(kernel, telescope, Origin::CHECKER)? != args.len() {
            return Ok(None);
        }
        goal = open(kernel, closure, args, Origin::CHECKER)?;
        rest = after;
    }
    Ok(Some((goal, rest)))
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;
    use lus_term::integer::IntegerType;
    use lus_term::term::SortClass;

    #[test]
    fn literals_of_an_integer_type_convert_by_type_and_bits() {
        use lus_term::integer::{IntegerType, Sign, Width};
        let program = Program::new();
        let mut kernel = program.kernel();
        let of =
            |sign, width, bits| Value::new(ValueKind::Integer(IntegerType { sign, width }, bits));
        let one = of(Sign::Signed, Width::W8, 1);
        let same = of(Sign::Signed, Width::W8, 1);
        assert_eq!(conv(&mut kernel, Lvl(0), &one, &same), Ok(true));
        let other_bits = of(Sign::Signed, Width::W8, 2);
        assert_eq!(conv(&mut kernel, Lvl(0), &one, &other_bits), Ok(false));
        let other_sign = of(Sign::Unsigned, Width::W8, 1);
        assert_eq!(conv(&mut kernel, Lvl(0), &one, &other_sign), Ok(false));
        let other_width = of(Sign::Signed, Width::W16, 1);
        assert_eq!(conv(&mut kernel, Lvl(0), &one, &other_width), Ok(false));
    }

    #[test]
    fn two_sorts_are_equal_and_make_their_levels_equal() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let (a, b) = (kernel.levels.fresh(), kernel.levels.fresh());
        let left = Value::new(ValueKind::Sort(a, SortClass::Any));
        let right = Value::new(ValueKind::Sort(b, SortClass::Many));
        assert_eq!(conv(&mut kernel, Lvl(0), &left, &right), Ok(true));
        let found = kernel.levels.constraints();
        assert_eq!(found.len(), 2);
        assert!(found.iter().all(|constraint| constraint.steps == 0));
    }

    #[test]
    fn a_comparison_that_fails_leaves_no_level_behind() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let (a, b) = (kernel.levels.fresh(), kernel.levels.fresh());
        let left = Value::new(ValueKind::Tuple(few![
            Value::new(ValueKind::Sort(a, SortClass::Any)),
            Value::new(ValueKind::Integer(IntegerType::U64, 1)),
        ]));
        let right = Value::new(ValueKind::Tuple(few![
            Value::new(ValueKind::Sort(b, SortClass::Any)),
            Value::new(ValueKind::Integer(IntegerType::U64, 2)),
        ]));
        assert_eq!(conv(&mut kernel, Lvl(0), &left, &right), Ok(false));
        assert!(kernel.levels.constraints().is_empty());
    }
}
