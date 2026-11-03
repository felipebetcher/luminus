//! Reads in slots, and the binding that checks them.
//!
//! A kept record never names a thing of the run by its id, which another run
//! hands out otherwise, and never by its name. It names it by a slot: a
//! small number of the record, given in the order the record first meets
//! the thing. A record of reads says, for each read, the slot it read, the
//! hash of what it found, and the slots of what that names in turn.
//!
//! To check a record, a binding from slots to things of the run is built
//! read by read: a name looked up binds a slot to what the name reaches now,
//! and a value read binds the slots of what it names, or checks those
//! already bound. The binding is one to one: two slots that were two things
//! are two things still. When every read holds under one binding, what read
//! them read the same shapes and made the same comparisons of identity, so
//! it makes the same result up to the binding. Two types declared alike in
//! two modules hash alike, and stay two types: they are two slots.

use std::collections::BTreeMap;

use lus_core::ids::{CtorId, DecidedId, GlobalId, LevelId, TypeConId};
use lus_image::hash::Hash;

use crate::items::ItemRef;
use crate::session::ModuleId;

/// A thing of the run a record names by a slot.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Entity {
    Module(ModuleId),
    Item(ItemRef),
    Global(GlobalId),
    TypeCon(TypeConId),
    Ctor(CtorId),
    Level(LevelId),
    Decided(DecidedId),
}

impl Entity {
    /// The kind, as a record writes it.
    pub(crate) fn kind(self) -> u8 {
        match self {
            Entity::Module(_) => 0,
            Entity::Item(_) => 1,
            Entity::Global(_) => 2,
            Entity::TypeCon(_) => 3,
            Entity::Ctor(_) => 4,
            Entity::Level(_) => 5,
            Entity::Decided(_) => 6,
        }
    }
}

/// What a read finds: a hash, and the things it names, in order, shared
/// by every reader of the same value.
pub(crate) type Value = (Hash, std::rc::Rc<[Entity]>);

/// What a value read reads of a thing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Of {
    /// The declaration of a global: its type, kind and flags.
    Decl,
    /// The body of a global.
    Body,
    /// Whether a global has a body.
    Has,
    /// A type former.
    TypeCon,
    /// A constructor.
    Ctor,
    /// What `check::closed` derives of a global.
    Closed,
    /// What the tables of the passes say of a global.
    Info,
    /// What the plain function of an async function, this global, saw at
    /// each `await`: the other parts are built from it.
    Seen,
}

lus_image::image_enum!(Of {
    0 = Decl,
    1 = Body,
    2 = Has,
    3 = TypeCon,
    4 = Ctor,
    5 = Closed,
    6 = Info,
    7 = Seen
});

/// One read of a record, in slots.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Rec {
    /// A name looked up from the module at `scope`, or among its `pub`
    /// names when `member`: what it reached, or nothing.
    Name {
        member: bool,
        scope: u32,
        text: String,
        answer: Option<u32>,
    },
    /// What the item at `item` made: its global and its type former, and
    /// whether it failed and left no type.
    Made {
        item: u32,
        global: Option<u32>,
        type_con: Option<u32>,
        absent: bool,
    },
    /// A thing no read reaches, found by the module and name of the item
    /// that made it (`key`) and its place among the things of its kind that
    /// item made.
    Anchor {
        slot: u32,
        kind: u8,
        key: String,
        local: u32,
    },
    /// What a read of the thing at `at` found: a hash, and the slots of
    /// what it names, in order.
    Value {
        of: Of,
        at: u32,
        hash: Hash,
        outs: Vec<u32>,
    },
    /// What a table of the run holds.
    Table {
        name: String,
        hash: Hash,
        outs: Vec<u32>,
    },
    /// What a name of the table of builtins holds, by its place in the
    /// table: a store is of one compiler, whose table stays in one order.
    Builtin { at: u32, hash: Hash, outs: Vec<u32> },
}

lus_image::image_enum!(Rec {
    0 = Name { member, scope, text, answer },
    1 = Made { item, global, type_con, absent },
    2 = Anchor { slot, kind, key, local },
    3 = Value { of, at, hash, outs },
    4 = Table { name, hash, outs },
    5 = Builtin { at, hash, outs },
});

/// A record of reads: the reads in the order to check them, and how many
/// slots they use.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub(crate) struct Reads {
    pub(crate) recs: Vec<Rec>,
    pub(crate) slots: u32,
}

lus_image::image_struct!(Reads { recs, slots });

/// A map from slots to things of the run, one to one. A record has tens of
/// slots, so whether a thing is bound already is a scan of what is bound.
#[derive(Clone, Default, Debug)]
pub(crate) struct Binding {
    to: Vec<Option<Entity>>,
    bound: Vec<Entity>,
}

impl Binding {
    /// A binding of `slots` slots, the first `seeds` bound in order.
    pub(crate) fn new(slots: u32, seeds: &[Entity]) -> Option<Binding> {
        let mut binding = Binding {
            to: vec![None; slots as usize],
            bound: Vec::with_capacity(slots as usize),
        };
        for (at, seed) in seeds.iter().enumerate() {
            if !binding.bind(u32::try_from(at).ok()?, *seed) {
                return None;
            }
        }
        Some(binding)
    }

    /// What the slot is bound to.
    pub(crate) fn get(&self, slot: u32) -> Option<Entity> {
        self.to.get(slot as usize).copied().flatten()
    }

    /// Binds a slot, or checks it: false when it is bound to another thing,
    /// or the thing to another slot.
    pub(crate) fn bind(&mut self, slot: u32, entity: Entity) -> bool {
        let Some(place) = self.to.get_mut(slot as usize) else {
            return false;
        };
        match *place {
            Some(bound) => bound == entity,
            None => {
                if self.bound.contains(&entity) {
                    return false;
                }
                *place = Some(entity);
                self.bound.push(entity);
                true
            }
        }
    }
}

/// What a record is written against: the run's answers to each kind of read.
pub(crate) trait Answers {
    /// What `text` reaches from the module, or among its `pub` names.
    fn name(&mut self, member: bool, scope: ModuleId, text: &str) -> Option<Entity>;
    /// What an item made: its global, its type former, whether it is
    /// absent.
    fn made(&mut self, item: ItemRef) -> (Option<GlobalId>, Option<TypeConId>, bool);
    /// A thing by the module and name of the item that made it and its place.
    fn anchor(&mut self, kind: u8, key: &str, local: u32) -> Option<Entity>;
    /// The module and name of the item that made a thing, and its place.
    fn anchor_of(&mut self, entity: Entity) -> Option<(String, u32)>;
    /// The hash of what a read of a thing finds, and what it names.
    fn value(&mut self, of: Of, entity: Entity) -> Option<Value>;
    /// The hash of what a table holds, and what it names.
    fn table(&mut self, name: &str) -> Option<Value>;
    /// The hash of what a name of the table of builtins holds, by its
    /// place, and what it names.
    fn builtin(&mut self, at: u32) -> Option<Value>;
}

/// Checks a record against the run, from a binding with its seeds bound.
/// The binding, when every read holds.
///
/// # Cost
///
/// One answer for each read, and one bind for each slot it names.
pub(crate) fn check(reads: &Reads, seeds: &[Entity], answers: &mut dyn Answers) -> Option<Binding> {
    let mut binding = Binding::new(reads.slots, seeds)?;
    for rec in &reads.recs {
        if !holds(rec, &mut binding, answers) {
            return None;
        }
    }
    Some(binding)
}

/// The first read of a record that does not hold, for a message.
pub(crate) fn first_broken(
    reads: &Reads,
    seeds: &[Entity],
    answers: &mut dyn Answers,
) -> Option<String> {
    let Some(mut binding) = Binding::new(reads.slots, seeds) else {
        return Some("its seeds".to_string());
    };
    for rec in &reads.recs {
        if !holds(rec, &mut binding, answers) {
            // A value names the thing it is of, and what it finds now.
            if let Rec::Value { of, at, .. } = rec
                && let Some(entity) = binding.get(*at)
            {
                let found = answers.value(*of, entity).map(|(hash, _)| hash);
                let key = answers.anchor_of(entity);
                return Some(format!("{rec:?}, of {key:?}, now {found:?}"));
            }
            if let Rec::Table { name, .. } = rec {
                let found = answers.table(name);
                return Some(format!("{rec:?}, now {found:?}"));
            }
            if let Rec::Builtin { at, .. } = rec {
                let known = lus_core::library::Known::ALL.get(*at as usize);
                let found = answers.builtin(*at);
                return Some(format!("{rec:?} ({known:?}), now {found:?}"));
            }
            return Some(format!("{rec:?}"));
        }
    }
    None
}

fn holds(rec: &Rec, binding: &mut Binding, answers: &mut dyn Answers) -> bool {
    match rec {
        Rec::Name {
            member,
            scope,
            text,
            answer,
        } => {
            let Some(Entity::Module(module)) = binding.get(*scope) else {
                return false;
            };
            match (answer, answers.name(*member, module, text)) {
                (None, None) => true,
                (Some(slot), Some(found)) => binding.bind(*slot, found),
                _ => false,
            }
        }
        Rec::Made {
            item,
            global,
            type_con,
            absent,
        } => {
            let Some(Entity::Item(item)) = binding.get(*item) else {
                return false;
            };
            let (now_global, now_type, now_absent) = answers.made(item);
            now_absent == *absent
                && same(binding, *global, now_global.map(Entity::Global))
                && same(binding, *type_con, now_type.map(Entity::TypeCon))
        }
        Rec::Anchor {
            slot,
            kind,
            key,
            local,
        } => answers
            .anchor(*kind, key, *local)
            .is_some_and(|found| found.kind() == *kind && binding.bind(*slot, found)),
        Rec::Value { of, at, hash, outs } => {
            let Some(entity) = binding.get(*at) else {
                return false;
            };
            match answers.value(*of, entity) {
                Some((now, named)) => now == *hash && bind_all(binding, outs, &named),
                None => false,
            }
        }
        Rec::Table { name, hash, outs } => match answers.table(name) {
            Some((now, named)) => now == *hash && bind_all(binding, outs, &named),
            None => false,
        },
        Rec::Builtin { at, hash, outs } => match answers.builtin(*at) {
            Some((now, named)) => now == *hash && bind_all(binding, outs, &named),
            None => false,
        },
    }
}

fn same(binding: &mut Binding, slot: Option<u32>, now: Option<Entity>) -> bool {
    match (slot, now) {
        (None, None) => true,
        (Some(slot), Some(found)) => binding.bind(slot, found),
        _ => false,
    }
}

fn bind_all(binding: &mut Binding, slots: &[u32], named: &[Entity]) -> bool {
    slots.len() == named.len()
        && slots
            .iter()
            .zip(named)
            .all(|(slot, entity)| binding.bind(*slot, *entity))
}

/// A record being written, kept between two steps of a statement: the reads
/// are written when its body is, and what its terms name when they are
/// written out at the end of the run.
#[derive(Default)]
pub(crate) struct Parts {
    slots: BTreeMap<Entity, u32>,
    order: Vec<Entity>,
    recs: Vec<Rec>,
    made: std::collections::BTreeSet<ItemRef>,
    lost: bool,
}

/// Writes a record from the reads of the run, in slots: the thing each slot
/// stands for in this run is known, and the record says how to find it
/// again.
pub(crate) struct Recorder<'a> {
    answers: &'a mut dyn Answers,
    slots: BTreeMap<Entity, u32>,
    order: Vec<Entity>,
    recs: Vec<Rec>,
    /// Items whose `Made` is written.
    made: std::collections::BTreeSet<ItemRef>,
    /// What the record may not name by a slot: what the reader made itself.
    own: &'a dyn Fn(Entity) -> bool,
    /// Whether a thing could not be found again.
    lost: bool,
}

impl<'a> Recorder<'a> {
    /// A record whose first slots are `seeds`, in order.
    pub(crate) fn new(
        answers: &'a mut dyn Answers,
        seeds: &[Entity],
        own: &'a dyn Fn(Entity) -> bool,
    ) -> Recorder<'a> {
        let mut recorder = Recorder {
            answers,
            slots: BTreeMap::new(),
            order: Vec::new(),
            recs: Vec::new(),
            made: std::collections::BTreeSet::new(),
            own,
            lost: false,
        };
        for seed in seeds {
            recorder.fresh(*seed);
        }
        recorder
    }

    /// A record taken up again from its parts.
    pub(crate) fn resume(
        answers: &'a mut dyn Answers,
        parts: Parts,
        own: &'a dyn Fn(Entity) -> bool,
    ) -> Recorder<'a> {
        Recorder {
            answers,
            slots: parts.slots,
            order: parts.order,
            recs: parts.recs,
            made: parts.made,
            own,
            lost: parts.lost,
        }
    }

    /// The record so far, to take up again.
    pub(crate) fn into_parts(self) -> Parts {
        Parts {
            slots: self.slots,
            order: self.order,
            recs: self.recs,
            made: self.made,
            lost: self.lost,
        }
    }

    fn fresh(&mut self, entity: Entity) -> u32 {
        let slot = u32::try_from(self.order.len()).unwrap_or(u32::MAX);
        self.slots.insert(entity, slot);
        self.order.push(entity);
        slot
    }

    /// The slot of a thing already named.
    pub(crate) fn bound(&self, entity: Entity) -> Option<u32> {
        self.slots.get(&entity).copied()
    }

    /// The slot of a thing named by what a read found: a new slot the read
    /// binds, or the slot it has.
    fn named(&mut self, entity: Entity) -> u32 {
        match self.slots.get(&entity) {
            Some(slot) => *slot,
            None => self.fresh(entity),
        }
    }

    /// The slot of a thing a read is of: one a read before it bound, or one
    /// an anchor finds.
    pub(crate) fn reach(&mut self, entity: Entity) -> Option<u32> {
        if let Some(slot) = self.slots.get(&entity) {
            return Some(*slot);
        }
        let Some((key, local)) = self.answers.anchor_of(entity) else {
            self.lost = true;
            return None;
        };
        let slot = self.fresh(entity);
        self.recs.push(Rec::Anchor {
            slot,
            kind: entity.kind(),
            key,
            local,
        });
        if let Entity::Item(item) = entity {
            self.made_of(item);
        }
        Some(slot)
    }

    /// A name looked up, from a module the record reaches.
    pub(crate) fn name(
        &mut self,
        member: bool,
        scope: ModuleId,
        text: &str,
        answer: Option<Entity>,
    ) {
        let Some(scope) = self.reach(Entity::Module(scope)) else {
            return;
        };
        let answer = answer.map(|found| self.named(found));
        self.recs.push(Rec::Name {
            member,
            scope,
            text: text.to_string(),
            answer,
        });
        if let Some(Entity::Item(item)) =
            answer.and_then(|slot| self.order.get(slot as usize).copied())
        {
            self.made_of(item);
        }
    }

    /// What an item made, once for each item the record names.
    fn made_of(&mut self, item: ItemRef) {
        if !self.made.insert(item) {
            return;
        }
        let Some(at) = self.bound(Entity::Item(item)) else {
            return;
        };
        // What the reader's own item made gets a slot like any other: the
        // binding checks it is what the item made, and no read of it is
        // written.
        let (global, type_con, absent) = self.answers.made(item);
        let global = global.map(|found| self.named(Entity::Global(found)));
        let type_con = type_con.map(|found| self.named(Entity::TypeCon(found)));
        self.recs.push(Rec::Made {
            item: at,
            global,
            type_con,
            absent,
        });
    }

    /// A value read of a thing.
    pub(crate) fn value(&mut self, of: Of, entity: Entity) {
        if (self.own)(entity) {
            return;
        }
        let Some(at) = self.reach(entity) else {
            return;
        };
        let Some((hash, named)) = self.answers.value(of, entity) else {
            self.lost = true;
            return;
        };
        let outs = self.outs(&named);
        self.recs.push(Rec::Value { of, at, hash, outs });
    }

    /// A table read.
    pub(crate) fn table(&mut self, name: &str) {
        let Some((hash, named)) = self.answers.table(name) else {
            self.lost = true;
            return;
        };
        let outs = self.outs(&named);
        self.recs.push(Rec::Table {
            name: name.to_string(),
            hash,
            outs,
        });
    }

    /// A read of a name of the table of builtins, by its place.
    pub(crate) fn builtin(&mut self, at: u32) {
        let Some((hash, named)) = self.answers.builtin(at) else {
            self.lost = true;
            return;
        };
        let outs = self.outs(&named);
        self.recs.push(Rec::Builtin { at, hash, outs });
    }

    /// The slots of what a value names, which the check binds or checks.
    pub(crate) fn outs(&mut self, named: &[Entity]) -> Vec<u32> {
        let mut outs = Vec::with_capacity(named.len());
        for entity in named {
            if (self.own)(*entity) && self.bound(*entity).is_none() {
                // What the reader made is no slot, but for a seed: a read
                // that names it cannot be checked by slots alone.
                self.lost = true;
            }
            outs.push(self.named(*entity));
        }
        outs
    }

    /// The slot by which a kept term names a thing outside itself, reached
    /// as a read is.
    pub(crate) fn refer(&mut self, entity: Entity) -> Option<u32> {
        self.reach(entity)
    }

    /// Says the record cannot be checked: it read what no record holds.
    pub(crate) fn lose(&mut self) {
        self.lost = true;
    }

    /// The record, or `None` when a thing could not be found again.
    pub(crate) fn finish(self) -> Option<Reads> {
        if self.lost {
            return None;
        }
        Some(Reads {
            recs: self.recs,
            slots: u32::try_from(self.order.len()).ok()?,
        })
    }
}
