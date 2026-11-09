//! The things of a run an entry names outside itself, by a slot each, and
//! the things of this run the slots stand for when a record is taken.

use lus_term::ids::{CtorId, DecidedId, GlobalId, LevelId, TypeConId};

/// A thing of the run an entry names by a slot.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Entity {
    Global(GlobalId),
    TypeCon(TypeConId),
    Ctor(CtorId),
    Level(LevelId),
    Decided(DecidedId),
}

/// The kinds of [`Entity`], numbered as a record writes them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EntityKind {
    Global = 2,
    TypeCon = 3,
    Ctor = 4,
    Level = 5,
    Decided = 6,
}

impl Entity {
    /// Its kind.
    pub(crate) fn kind(self) -> EntityKind {
        match self {
            Entity::Global(_) => EntityKind::Global,
            Entity::TypeCon(_) => EntityKind::TypeCon,
            Entity::Ctor(_) => EntityKind::Ctor,
            Entity::Level(_) => EntityKind::Level,
            Entity::Decided(_) => EntityKind::Decided,
        }
    }
}

/// The thing of this run each slot of an entry stands for.
#[derive(Clone, Default, Debug)]
pub(crate) struct Binding {
    to: Vec<Option<Entity>>,
}

impl Binding {
    /// The binding of each slot to `to`.
    pub(crate) fn known(to: Vec<Option<Entity>>) -> Binding {
        Binding { to }
    }

    /// What `slot` stands for.
    pub(crate) fn get(&self, slot: u32) -> Option<Entity> {
        self.to.get(slot as usize).copied().flatten()
    }
}
