//! The verdicts of the kernel an earlier run kept, offered to this run, and
//! those this run found, kept for a later one.
//!
//! The kernel owns what a verdict holds, in bytes of its own; this module
//! knows only which globals a verdict is for, what the kernel read while it
//! checked them, and how to move the ids its bytes name from the numbering
//! of one run to another. A verdict is kept under the identity the kernel
//! reads of what it checked (`crate::cache::verdict`), so one found under
//! the key of a global of this run may be taken in place of checking it.

use lus_term::ids::{GlobalId, Relocate};

use crate::top::Elaboration;

/// A verdict an earlier run kept, offered for globals of this run.
pub struct Offer {
    /// The globals it is for: one, or the members of a cycle, in order.
    pub globals: Vec<GlobalId>,
    /// What the kernel kept, in its own bytes, with the ids of the numbering
    /// it was kept in.
    pub payload: Vec<u8>,
    /// Moves the ids of `payload` into this run.
    pub relocate: Box<dyn Relocate + Send>,
}

/// What the kernel found checking globals of this run, to keep.
pub struct Found {
    /// The globals: one, or the members of a cycle, in order.
    pub globals: Vec<GlobalId>,
    /// What the kernel read of the signature while it checked them, as
    /// `lus_term::read_set` noted it on the kernel's thread.
    pub reads: lus_term::read_set::Packed,
    /// What the kernel keeps, written with the ids the map it is given
    /// moves them to; `None` when an id does not move.
    pub payload: lus_term::ids::Relocated,
}

/// Whether this run keeps verdicts: a run with no store checks every global
/// as the kernel does with no verdict to take.
pub fn kept(run: &Elaboration<'_, '_>) -> bool {
    run.ctx().cache().is_some()
}

/// The verdicts kept for `globals` under their keys, each once. A global
/// with none is not in the answer. The passes must have run over the
/// globals: the key holds what they found.
///
/// # Cost
///
/// The identities of the globals not identified yet, and one lookup in the
/// store for each global.
pub fn offers(run: &mut Elaboration<'_, '_>, globals: &[GlobalId]) -> Vec<Offer> {
    let info = run.check_info().clone();
    crate::cache::verdict::offers(run.ctx_mut(), &info, globals)
}

/// Keeps what the kernel found, for a later run.
///
/// # Cost
///
/// One export of the ids of each verdict, and one write to the store for
/// all of them.
pub fn keep(run: &mut Elaboration<'_, '_>, found: Vec<Found>) {
    crate::cache::verdict::keep(run.ctx_mut(), found);
}
