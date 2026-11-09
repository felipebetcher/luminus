//! The level context of a block (`lang.md` 1.4): what the check of the
//! block said of its levels, kept in the signature and shared by every
//! global, former and constructor the block made. The checker writes it
//! (`lus_core::instance`); the kernel checks it (`docs/compiler.md` 3.5).

use crate::ids::{ContextId, LevelId};

/// How a level of a context is compared where two mentions of one head
/// meet (`lang.md` 1.4). The order of the variants is no order of the
/// lattice: `Binder` and `Covariant` are apart, and [`Variance::join`] is
/// the bound of both.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
#[repr(u8)]
pub enum Variance {
    /// No rule reads the level: two mentions are one at any two values of
    /// it.
    #[default]
    Irrelevant = 0,
    /// Named only in the types of the leading binders of a definition's
    /// body: irrelevant in a call that applies every one of them, invariant
    /// elsewhere.
    Binder = 1,
    /// Named only as a sort at a covariant place: a mention fits another
    /// where its level is at most the other's.
    Covariant = 2,
    /// Anywhere else: two mentions are one only where it is equal.
    Invariant = 3,
}

lus_image::image_enum!(Variance { 0 = Irrelevant, 1 = Binder, 2 = Covariant, 3 = Invariant });

impl Variance {
    /// The least variance at least both: the variance of a level named once
    /// at each.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn join(self, other: Variance) -> Variance {
        match (self, other) {
            (Variance::Irrelevant, other) | (other, Variance::Irrelevant) => other,
            (one, other) if one == other => one,
            _ => Variance::Invariant,
        }
    }

    /// True where `self` asks no more than `other`: a level declared at
    /// `other` may be named at `self`.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn within(self, other: Variance) -> bool {
        self.join(other) == other
    }
}

/// What the check of a block said of its levels, and how a mention of one
/// member of the block, a global or a former, reads them.
///
/// Each member of a block has a context of its own, and the contexts of one
/// block are added to the signature one after the other. They share the
/// levels of the block, `within`, `aliases` and the mark: they differ in
/// which levels a mention writes. A mention of a member writes the levels
/// its own type names and the mark; every other level of the block is an
/// inner level of that mention, read at its mark (`docs/compiler.md` 3.3).
/// So `levels` and `inner` together are the same levels for every member,
/// and a mention of a large block writes no more than its member names.
///
/// A level a term of the block names is one of: a level of the context
/// (`levels`, then `inner`), a level of the program (of a cell of static
/// memory, `lang.md` 1.4), or the lowest level. Edges are kept by
/// `LevelId`; a reader that needs them by position, as a hash does, reads
/// a level's place in `levels` or `inner`.
///
/// # Invariants
///
/// `levels` is sorted and holds no level twice; it is the order of an
/// instance. `variance` has one entry for each of `levels`. `inner` is
/// sorted and shares no level with `levels`. `mark` is one of `levels`.
/// Each edge of `edges` and `within` has at least one end among the
/// context's levels.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct LevelContext {
    /// The levels a mention writes, in the order of its instance.
    pub levels: Vec<LevelId>,
    /// `(from, to, steps)`, `from + steps <= to`: what an instance must
    /// satisfy, each edge between two of `levels`, or between one of them
    /// and a level outside the context.
    pub edges: Vec<(LevelId, LevelId, u32)>,
    /// The variance of each of `levels`, by place.
    pub variance: Vec<Variance>,
    /// The inner levels, sorted: the levels of the block a mention writes
    /// none of, which a read at the mention reads as levels of the mention
    /// (`docs/compiler.md` 3.3).
    pub inner: Vec<LevelId>,
    /// The level of `levels` that marks a mention, and so names the inner
    /// levels read at it: each mention stands at a new level for it. `None`
    /// with no inner level.
    pub mark: Option<LevelId>,
    /// What the check said of `levels` and `inner` together: each
    /// constraint between two of them, or between one of them and another
    /// level, read through the rest, `(from, to, steps)`.
    pub within: Vec<(LevelId, LevelId, u32)>,
    /// The inner levels of the mentions the block wrote that its terms
    /// name, by path: the level of the body, then each mark out to one the
    /// block wrote; each at the inner level of this context that stands
    /// for it.
    pub aliases: Vec<(Vec<LevelId>, LevelId)>,
    /// The context of the first member of the block, where this one is of
    /// another member; `None` for the first. Two mentions are inside one
    /// block where their contexts name one first context.
    pub block: Option<ContextId>,
    /// The levels the block's terms name only inside a proof: a decided
    /// hole, an `ap`, the proof a `cast` is along, or the body of a lemma,
    /// which never unfolds. No rule reads a proof (`lang.md` 1.5), so the
    /// check of the block reads each as a level it may choose, as a level no
    /// term names; sorted. A level only a lemma's body names is no inner
    /// level either: no mention reads it.
    pub held: Vec<LevelId>,
}

impl LevelContext {
    /// The place of `level` among the levels a mention writes.
    ///
    /// # Cost
    ///
    /// Logarithmic in the number of levels.
    pub fn place(&self, level: LevelId) -> Option<usize> {
        self.levels.binary_search(&level).ok()
    }

    /// The variance of `level`, `None` for a level a mention does not
    /// write.
    ///
    /// # Cost
    ///
    /// Logarithmic in the number of levels.
    pub fn variance_of(&self, level: LevelId) -> Option<Variance> {
        self.variance.get(self.place(level)?).copied()
    }

    /// The levels a mention writes whose variance is not irrelevant: those
    /// two mentions are compared at.
    ///
    /// # Cost
    ///
    /// Linear in the number of levels.
    pub fn relevant(&self) -> impl Iterator<Item = LevelId> + '_ {
        self.levels
            .iter()
            .zip(&self.variance)
            .filter(|(_, variance)| **variance != Variance::Irrelevant)
            .map(|(level, _)| *level)
    }
}
