//! The verdicts of the kernel an earlier run kept, offered to this run, and
//! those this run found, kept for a later one.
//!
//! The kernel owns what a verdict holds, in bytes of its own; this module
//! knows only which globals a verdict is for, what the kernel read while it
//! checked them, and how to move the ids its bytes name from the numbering
//! of one run to another. A verdict is offered only when every read it
//! made reads the same now, so the kernel may take it in place of checking
//! the globals again.

use lus_core::ids::{GlobalId, Relocate};
use lus_core::read_set::Read;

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
    /// `lus_core::read_set` noted it on the kernel's thread.
    pub reads: Vec<Read>,
    /// What the kernel keeps, written with the ids the map it is given
    /// moves them to; `None` when an id does not move.
    pub payload: lus_core::ids::Relocated,
}

/// Whether this run keeps verdicts: a run with no store checks every global
/// as the kernel does with no verdict to take.
pub fn kept(run: &Elaboration<'_, '_>) -> bool {
    run.ctx().cache().is_some()
}

/// The verdicts kept for `globals`, among those of this run, whose reads
/// read the same now. A global with none is not in the answer. A first
/// attempt over the same sources as an earlier run, up to the piece or to
/// the end, is offered what the record of that run keeps.
///
/// # Cost
///
/// With a record, one lookup in the store for each verdict. Else one
/// lookup for each global, and one check of the reads of each verdict
/// found.
pub fn offers(run: &mut Elaboration<'_, '_>, globals: &[GlobalId], at: At) -> Vec<Offer> {
    crate::cache::verdict_offers(run, globals, at)
}

/// When the kernel checks the globals a verdict is offered or kept for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum At {
    /// As their piece of a module goes to the kernel's thread: the kernel
    /// reads what the run made up to there, and a run made of the same
    /// sources up to there gives the same verdicts.
    Sent,
    /// At the end of the run, over all of it: a run made of the same
    /// sources gives the same verdicts.
    End,
}

/// Keeps what the kernel found, for a later run.
///
/// # Cost
///
/// One export of the ids of each verdict, and one write to the store for
/// all of them.
pub fn keep(run: &mut Elaboration<'_, '_>, found: Vec<Found>) {
    crate::cache::keep_verdicts(run, found);
}
