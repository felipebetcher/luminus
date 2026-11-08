//! The level scheme of a global (`lang.md` 1.4): what the check of the
//! global said of its own levels, kept in the signature. The checker makes
//! and reads schemes in `lus_core::instance`.

use crate::ids::LevelId;

/// What the check of a global said of its own levels, and how a mention of
/// it reads them.
///
/// # Invariants
///
/// `own` is sorted and holds no level twice. Each edge has at least one end
/// in `own`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Scheme {
    /// The levels of the global: the ones a mention renames.
    pub own: Vec<LevelId>,
    /// `(from, to, steps)`: `from + steps <= to`.
    pub edges: Vec<(LevelId, LevelId, u32)>,
    /// The own levels that tell two mentions apart (`lang.md` 1.4): of a
    /// `type`, those a field or a result of a constructor names; of a
    /// definition, those its body names. Two mentions with these one are
    /// one term. Sorted.
    pub kept: Vec<LevelId>,
    /// The inner levels, sorted: the levels of the statement a mention
    /// writes none of, which a read at the mention reads as levels of the
    /// mention (`lang.md` 1.4).
    pub inner: Vec<LevelId>,
    /// The own level that marks a mention, and so names the inner levels
    /// read at it: each mention stands at a new level for it. `None` with no
    /// inner level.
    pub mark: Option<LevelId>,
    /// What the check said of the own and the inner levels together: each
    /// constraint between two of them, or between one of them and another
    /// level, read through the rest, `(from, to, steps)`.
    pub within: Vec<(LevelId, LevelId, u32)>,
    /// The inner levels of the mentions the statement wrote that its terms
    /// name, by path: the level of the body, then each mark out to one the
    /// statement wrote; each at the inner level of this global that stands
    /// for it.
    pub aliases: Vec<(Vec<LevelId>, LevelId)>,
}
