//! `Objective`, the judgment on a type that a content any thread opens owes
//! (`lang.md` 3.8): a value of the type does not depend on what a thread has
//! seen.
//!
//! The judgment looks at the type, by the walk of [`crate::formation`].
//! A part of it is objective when a fact in scope says so of that very
//! part, the whole type included, before the rules look at it (`lang.md`
//! 3). What a lambda captures is read held at `ghost` (2.5),
//! where a fact `Capturable` says it as well as one `Objective`.

use std::collections::BTreeSet;

use lus_core::ids::{Ix, Lvl, Origin, TermId, TypeConId};
use lus_core::library::Known;
use lus_core::store::Terms;
use lus_core::term::Term;

use crate::eval::{binder_type, binders, whnf};
use crate::formation::{Held, Judgment, Walk};
use crate::typing::{Context, Local};
use crate::value::{Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// `P` when `fact` is `Objective(P)`.
///
/// # Cost
///
/// One [`crate::eval::whnf`] of `fact`.
///
/// # Mirrors
///
/// [`lus_core::objective::objective_of`], reading the objective fact of
/// `lang.md` 3.8.
///
/// # Called by
///
/// `crate::formation::Walk::open`, `crate::arith::prove_goal`.
pub(crate) fn objective_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    fact: &Value,
) -> Result<Option<Value>, Refusal> {
    let Some(objective) = kernel.signature.builtins().global(Known::PreludeObjective) else {
        return Ok(None);
    };
    let normal = whnf(kernel, fact)?;
    Ok(match normal.kind() {
        ValueKind::Global(id, spine, ..) if *id == objective => match spine.as_slice() {
            [Elim::App(args)] => match args.as_slice() {
                [of] => Some(of.clone()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    })
}

/// `P` when `fact` is `Capturable(P)` or `Objective(P)`: what a fact says
/// of a type held at `ghost`.
///
/// # Cost
///
/// At most two [`crate::eval::whnf`] of `fact`.
///
/// # Mirrors
///
/// [`lus_core::objective::capturable_of`], reading the facts a capture at
/// 0 reads (`lang.md` 2.5, 3.8).
///
/// # Called by
///
/// `crate::formation::Walk::open`, `crate::arith::prove_goal`.
pub(crate) fn captured_of<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    fact: &Value,
) -> Result<Option<Value>, Refusal> {
    if let Some(capturable) = kernel.signature.builtins().global(Known::PreludeCapturable) {
        let normal = whnf(kernel, fact)?;
        if let ValueKind::Global(id, spine, ..) = normal.kind()
            && *id == capturable
            && let [Elim::App(args)] = spine.as_slice()
            && let [of] = args.as_slice()
        {
            return Ok(Some(of.clone()));
        }
    }
    objective_of(kernel, fact)
}

/// The answer of `Objective` for a declared type of the library that the
/// list of `lang.md` 3.8 names, and `None` for one it leaves to its class.
/// The kernel reads the list here, apart from the elaborator's table.
///
/// # Cost
///
/// Constant time: one match on the name.
///
/// # Mirrors
///
/// [`lus_core::library::Known::objective`], the list of declared types of
/// `lang.md` 3.8 that the objective judgment answers by name.
///
/// # Called by
///
/// `crate::formation::Walk::declared`.
pub(crate) fn by_name(known: Known) -> Option<bool> {
    match known {
        // An `At(Q, v)` is objective whatever `Q` is. A `Prophecy` and a
        // `SequentialCell` are of no thread's view, and a `Thread(R)` is of class
        // `linear` but its result becomes the joiner's at `join`.
        Known::AtomicAt
        | Known::InvariantInvariant
        | Known::InvariantPermanent
        | Known::InvariantStake
        | Known::LogicalOwn
        | Known::MemoryAllocation
        | Known::AtomicCell
        | Known::AtomicSequentialCell
        | Known::AtomicRiseCell
        | Known::AtomicWrote
        | Known::ProphecyProphecy
        | Known::ThreadsThread => Some(true),
        // Each says what its thread has seen.
        Known::MemoryAccess
        | Known::MemoryFrozen
        | Known::AtomicIn
        | Known::AtomicSeen
        | Known::AtomicTurn
        | Known::InvariantMask => Some(false),
        // Each is of one thread, and so is a `Pending` or a `Released`,
        // a tuple that holds one (`lang.md` 3.8 and 4.10).
        Known::AtomicAcquires | Known::AtomicReleases => Some(false),
        _ => None,
    }
}

/// True when the type `ty`, under the locals of `cx`, is objective by the
/// judgment of `lang.md` 3.8. `known` are the facts the hole reads, each the
/// type of one: an `Objective(X)` among them says it of `X`.
///
/// # Cost
///
/// One [`Walk::read`] of `ty` with the facts in `known` in scope. Each part
/// asks each fact in turn, and a fact may be a function type
/// that is opened and matched against the part, so that part costs one
/// [`crate::conv::conv`] for each fact that fits.
///
/// # Mirrors
///
/// [`lus_core::objective::objective`], the judgment of `lang.md` 3.8.
///
/// # Called by
///
/// `crate::arith::prove_goal`.
pub fn objective<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    Walk::new(Judgment::Objective(known, Held::AsIs)).read(kernel, cx, ty)
}

/// True when a lambda may capture a value of the type `ty`, under the locals
/// of `cx` (`lang.md` 2.5): [`objective`] with the value held at `ghost`, where
/// a part whose type is a declared type of class `tracked` counts as
/// objective. A type of fields is still read through them, and a type
/// variable still needs its fact in `known`.
///
/// # Cost
///
/// As [`objective`]: one [`Walk::read`] of `ty`, with the value held at `ghost`.
///
/// # Mirrors
///
/// [`lus_core::objective::objective_captured`], what a lambda captures in
/// `lang.md` 2.5.
///
/// # Called by
///
/// `crate::typing::objective_captures`.
pub fn captured<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cx: &Context,
    ty: &Value,
    known: &[Value],
) -> Result<bool, Refusal> {
    Walk::new(Judgment::Objective(known, Held::AtZero)).read(kernel, cx, ty)
}

/// Refuses a `proposition type` with a field that is none of the three a
/// proposition may hold (rule 4 of `lang.md` 1.3): a proposition, a value
/// that the indices of the constructor's result fix, or a value of an
/// objective type. A proposition is objective by its sort (3.8), so what it
/// holds has to be. The judgment of the third is [`objective`] under the
/// parameters and the fields before, with the types of those locals as the
/// facts it reads: a fact `Objective(T)` among the parameters answers for a
/// field of type `T`. Any other former passes.
///
/// # Cost
///
/// For each field of each constructor, one [`crate::claims::is_claim`] and,
/// where it says no and the indices do not fix the field, one [`objective`].
/// The indices are walked once per constructor.
///
/// # Called by
///
/// `crate::check_former`, `crate::check_rest`.
pub(crate) fn check_former_objective<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
) -> Result<(), Refusal> {
    let Some(decl) = kernel.signature.type_con(id) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if !decl.claim {
        return Ok(());
    }
    let (params, ctors) = (decl.own_params, decl.ctors.clone());
    let telescope = Telescope::of_term(Env::new(), params);
    let (cx, vars) = crate::class::open_binders(kernel, &Context::new(), &telescope)?;
    let env = Env::new().extend(&vars);
    let mut scope: Vec<Value> = (0..cx.depth().0)
        .filter_map(|lvl| cx.at_level(Lvl(lvl)).map(|local| local.ty.clone()))
        .collect();
    let base = scope.len();
    for ctor in ctors {
        let Some(data) = kernel.signature.ctor(ctor) else {
            return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
        };
        let (fields, indices) = (data.own_fields, data.own_result_indices);
        let count = kernel.store.telescope_len(fields);
        let fixed = fixed_by_indices(kernel, kernel.store.terms(indices), count);
        let telescope = Telescope::of_term(env.clone(), fields);
        let list = binders(kernel, &telescope, Origin::CHECKER)?;
        let mut inner = cx.clone();
        let mut values = Vec::with_capacity(list.len());
        scope.truncate(base);
        for (number, binder) in list.iter().enumerate() {
            let ty = binder_type(kernel, &telescope, binder, &values)?;
            let held = fixed.contains(&number)
                || crate::claims::is_claim(kernel, &inner, &ty)?
                || objective(kernel, &inner, &ty, &scope)?;
            if !held {
                return Err(kernel.refuse_at(binder.ty, Why::ClaimField));
            }
            values.push(Value::var(inner.depth()));
            scope.push(ty.clone());
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
    }
    Ok(())
}

/// The fields, by number in the constructor, that its result indices fix:
/// each named by an index as a variable, or under constructors only, as Lean
/// reads a field of a subsingleton (`lang.md` 1.3). The indices stand under
/// the parameters and the `count` fields; a field is the variable `count -
/// 1 - number` there. Any other form of a term fixes nothing inside it.
///
/// # Cost
///
/// One walk of each index, through variables and constructors only.
fn fixed_by_indices<S: Terms>(
    kernel: &Kernel<'_, S>,
    indices: &[TermId],
    count: u32,
) -> BTreeSet<usize> {
    let store = kernel.store;
    let mut fixed = BTreeSet::new();
    let mut todo: Vec<TermId> = indices.to_vec();
    while let Some(at) = todo.pop() {
        match store.term(at) {
            Some(Term::Var(Ix(ix))) if ix < count => {
                if let Ok(number) = usize::try_from(count - 1 - ix) {
                    fixed.insert(number);
                }
            }
            Some(Term::App(head, args)) if matches!(store.term(head), Some(Term::Ctor(_, ..))) => {
                todo.extend(store.terms(args).iter().copied());
            }
            _ => {}
        }
    }
    fixed
}
