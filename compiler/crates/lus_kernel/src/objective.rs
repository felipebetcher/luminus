//! `Objective`, the judgment on a type that a content any thread opens owes
//! (`lang.md` 3.8): a value of the type does not depend on what a thread has
//! seen.
//!
//! The judgment looks at the type, by the walk of [`crate::formation`].
//! A part of it is objective when a fact in scope says so of that very
//! part, the whole type included, before the rules look at it (`lang.md`
//! 3). What a lambda captures is read held at `ghost` (2.5),
//! where a fact `Capturable` says it as well as one `Objective`.

use lus_core::library::Known;
use lus_core::store::Terms;

use crate::eval::whnf;
use crate::formation::{Held, Judgment, Walk};
use crate::typing::Context;
use crate::value::{Elim, Value, ValueKind};
use crate::{Kernel, Refusal};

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
        ValueKind::Global(id, spine) if *id == objective => match spine.as_slice() {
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
        if let ValueKind::Global(id, spine) = normal.kind()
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
        | Known::GhostOwn
        | Known::MemoryAlloc
        | Known::AtomicCell
        | Known::AtomicSeqCell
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
