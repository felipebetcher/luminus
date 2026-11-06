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
use lus_core::read_set::Table;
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

/// The kinds of [`Entity`], numbered as a record writes them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EntityKind {
    Module = 0,
    Item = 1,
    Global = 2,
    TypeCon = 3,
    Ctor = 4,
    Level = 5,
    Decided = 6,
}

impl EntityKind {
    /// Every kind, by its number.
    const ALL: [EntityKind; 7] = [
        EntityKind::Module,
        EntityKind::Item,
        EntityKind::Global,
        EntityKind::TypeCon,
        EntityKind::Ctor,
        EntityKind::Level,
        EntityKind::Decided,
    ];

    /// The kind a record writes as `code`.
    fn of_code(code: u32) -> Option<EntityKind> {
        EntityKind::ALL.get(usize::try_from(code).ok()?).copied()
    }
}

impl Entity {
    /// Its kind.
    pub(crate) fn kind(self) -> EntityKind {
        match self {
            Entity::Module(_) => EntityKind::Module,
            Entity::Item(_) => EntityKind::Item,
            Entity::Global(_) => EntityKind::Global,
            Entity::TypeCon(_) => EntityKind::TypeCon,
            Entity::Ctor(_) => EntityKind::Ctor,
            Entity::Level(_) => EntityKind::Level,
            Entity::Decided(_) => EntityKind::Decided,
        }
    }

    /// The thing of `kind` at `index` among those of its kind; an item is
    /// none, as it is no index alone.
    pub(crate) fn of_index(kind: EntityKind, index: u32) -> Option<Entity> {
        Some(match kind {
            EntityKind::Module => Entity::Module(ModuleId::new(index)),
            EntityKind::Item => return None,
            EntityKind::Global => Entity::Global(GlobalId::new(index)),
            EntityKind::TypeCon => Entity::TypeCon(TypeConId::new(index)),
            EntityKind::Ctor => Entity::Ctor(CtorId::new(index)),
            EntityKind::Level => Entity::Level(LevelId::new(index)),
            EntityKind::Decided => Entity::Decided(DecidedId::new(index)),
        })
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
    /// That a global is no name of the table of builtins.
    NotBuiltin,
    /// Whether the body of a global is a function.
    Function,
}

impl Of {
    /// Every kind of value read, by the number a record writes.
    pub(crate) const ALL: [Of; 10] = [
        Of::Decl,
        Of::Body,
        Of::Has,
        Of::TypeCon,
        Of::Ctor,
        Of::Closed,
        Of::Info,
        Of::Seen,
        Of::NotBuiltin,
        Of::Function,
    ];
}

lus_image::image_enum!(Of {
    0 = Decl,
    1 = Body,
    2 = Has,
    3 = TypeCon,
    4 = Ctor,
    5 = Closed,
    6 = Info,
    7 = Seen,
    8 = NotBuiltin,
    9 = Function
});

/// One read of a record, in slots, as a record holds it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Rec<'a> {
    /// A name looked up from the module at `scope`, or among its `pub`
    /// names when `member`: what it reached, or nothing.
    Name {
        member: bool,
        scope: u32,
        text: &'a str,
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
        kind: EntityKind,
        key: &'a str,
        local: u32,
    },
    /// What a read of the thing at `at` found: a hash, and the slots of
    /// what it names, in order.
    Value {
        of: Of,
        at: u32,
        hash: &'a Hash,
        outs: &'a [u32],
    },
    /// What a table of the run holds.
    Table {
        table: Table,
        hash: &'a Hash,
        outs: &'a [u32],
    },
    /// What a name of the table of builtins holds, by its place in the
    /// table, which a store of one compiler keeps: the slot of what it
    /// declared, or none.
    Builtin { at: u32, found: Option<u32> },
    /// Where the parameters of the type of the global at `at`, or the
    /// binders of its body, have the name `text`, as a hash.
    Param {
        body: bool,
        at: u32,
        text: &'a str,
        hash: &'a Hash,
    },
}

/// The tag of each kind of read in a record.
const NAME: u32 = 0;
const MADE: u32 = 1;
const ANCHOR: u32 = 2;
const VALUE: u32 = 3;
const TABLE: u32 = 4;
const BUILTIN: u32 = 5;
const PARAM: u32 = 6;

/// What stands for no slot in a record.
const NONE: u32 = u32::MAX;

fn some(at: u32) -> Option<u32> {
    (at != NONE).then_some(at)
}

/// A record of reads, laid out flat: each read is a tag and its operands in
/// `data`, a hash by its place in `hashes`, a text by its place in `text`.
/// Read back, it is three arrays and a string, and checking it makes
/// nothing.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub(crate) struct Reads {
    data: Vec<u32>,
    hashes: Vec<Hash>,
    text: String,
    /// How many slots the reads use.
    pub(crate) slots: u32,
}

// The operands are read back in one pass over their bytes.
impl lus_image::Image for Reads {
    fn put(&self, w: &mut lus_image::Writer) {
        w.length(self.data.len());
        for word in &self.data {
            w.u32(*word);
        }
        self.hashes.put(w);
        self.text.put(w);
        self.slots.put(w);
    }
    fn get(r: &mut lus_image::Reader) -> lus_image::Read<Self> {
        Ok(Reads {
            data: lus_image::Words::get(r)?.0,
            hashes: Vec::get(r)?,
            text: String::get(r)?,
            slots: u32::get(r)?,
        })
    }
}

impl Reads {
    /// Calls `each` on every read in order, while it says true. False when
    /// a read said false, or the record is not well formed: a record cut
    /// short holds nothing.
    pub(crate) fn each<'a>(&'a self, mut each: impl FnMut(Rec<'a>) -> bool) -> bool {
        let mut at = 0;
        while at < self.data.len() {
            match self.read(&mut at) {
                Some(rec) if each(rec) => {}
                _ => return false,
            }
        }
        true
    }

    fn read(&self, at: &mut usize) -> Option<Rec<'_>> {
        let mut next = || {
            let found = *self.data.get(*at)?;
            *at += 1;
            Some(found)
        };
        let tag = next()?;
        let text = |start: u32, len: u32| {
            self.text
                .get(start as usize..start.checked_add(len)? as usize)
        };
        Some(match tag {
            NAME => {
                let (member, scope, start, len, answer) =
                    (next()?, next()?, next()?, next()?, next()?);
                Rec::Name {
                    member: member != 0,
                    scope,
                    text: text(start, len)?,
                    answer: some(answer),
                }
            }
            MADE => {
                let (item, global, type_con, absent) = (next()?, next()?, next()?, next()?);
                Rec::Made {
                    item,
                    global: some(global),
                    type_con: some(type_con),
                    absent: absent != 0,
                }
            }
            ANCHOR => {
                let (slot, kind, start, len, local) = (next()?, next()?, next()?, next()?, next()?);
                Rec::Anchor {
                    slot,
                    kind: EntityKind::of_code(kind)?,
                    key: text(start, len)?,
                    local,
                }
            }
            VALUE => {
                let (of, at_slot, hash, n) = (next()?, next()?, next()?, next()?);
                let of = Of::ALL.get(of as usize).copied()?;
                let outs = self.data.get(*at..at.checked_add(n as usize)?)?;
                *at += n as usize;
                Rec::Value {
                    of,
                    at: at_slot,
                    hash: self.hashes.get(hash as usize)?,
                    outs,
                }
            }
            TABLE => {
                let (table, hash, n) = (next()?, next()?, next()?);
                let outs = self.data.get(*at..at.checked_add(n as usize)?)?;
                *at += n as usize;
                Rec::Table {
                    table: Table::ALL.get(table as usize).copied()?,
                    hash: self.hashes.get(hash as usize)?,
                    outs,
                }
            }
            BUILTIN => {
                let (known, found) = (next()?, next()?);
                Rec::Builtin {
                    at: known,
                    found: some(found),
                }
            }
            PARAM => {
                let (body, at_slot, start, len, hash) =
                    (next()?, next()?, next()?, next()?, next()?);
                Rec::Param {
                    body: body != 0,
                    at: at_slot,
                    text: text(start, len)?,
                    hash: self.hashes.get(hash as usize)?,
                }
            }
            _ => return None,
        })
    }

    fn text_of(&mut self, text: &str) -> (u32, u32) {
        let start = u32::try_from(self.text.len()).unwrap_or(NONE);
        self.text.push_str(text);
        (start, u32::try_from(text.len()).unwrap_or(NONE))
    }

    fn hash_of(&mut self, hash: Hash) -> u32 {
        self.hashes.push(hash);
        u32::try_from(self.hashes.len() - 1).unwrap_or(NONE)
    }

    fn outs_of(&mut self, outs: &[u32]) {
        self.data.push(u32::try_from(outs.len()).unwrap_or(NONE));
        self.data.extend_from_slice(outs);
    }
}

thread_local! {
    /// For each kind of thing, by its index, the binding that bound it and
    /// its slot there. A binding is known by the number its check began
    /// with, so no mark is cleared between two checks.
    static MARKS: std::cell::RefCell<Marks> = std::cell::RefCell::new(Marks::default());
}

#[derive(Default)]
struct Marks {
    /// The number of the latest binding.
    latest: u32,
    /// By kind, for each index: the binding that bound it, and the slot.
    by_kind: [Vec<(u32, u32)>; EntityKind::ALL.len()],
}

/// What finds a thing in any run, whatever ids the run gave: a record of a
/// module keeps its bindings so, and holds wherever the run puts its module.
/// While a run lasts a statement is its place among the statements the run
/// went through, and a module its id; a record names both in a table of
/// names of its own.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Anchor {
    /// The thing of `kind` at `local` among what the statement `stmt` made,
    /// or, with no statement, at `local` among what the run made outside
    /// every statement.
    Made {
        kind: EntityKind,
        stmt: Option<u32>,
        local: u32,
    },
    /// A module.
    Module(u32),
    /// The item at its place in a module.
    Item(u32, u32),
    /// A decided hole, by its id: a table of the run holds it so.
    Decided(u32),
}

/// The word of an [`Anchor::Made`] made outside every statement.
const OUTSIDE: u32 = u32::MAX;

impl Anchor {
    fn words(self) -> [u32; 3] {
        match self {
            Anchor::Made { kind, stmt, local } => [kind as u32, stmt.unwrap_or(OUTSIDE), local],
            Anchor::Module(module) => [EntityKind::Module as u32, module, 0],
            Anchor::Item(module, index) => [EntityKind::Item as u32, module, index],
            Anchor::Decided(id) => [EntityKind::Decided as u32, id, 0],
        }
    }

    fn of_words([kind, a, b]: [u32; 3]) -> Option<Anchor> {
        Some(match EntityKind::of_code(kind)? {
            EntityKind::Module => Anchor::Module(a),
            EntityKind::Item => Anchor::Item(a, b),
            EntityKind::Decided => Anchor::Decided(a),
            kind => Anchor::Made {
                kind,
                stmt: (a != OUTSIDE).then_some(a),
                local: b,
            },
        })
    }
}

/// A map from slots to things of the run, one to one. Whether a thing is
/// bound already is a look in the marks of its kind, by its index.
#[derive(Clone, Default, Debug)]
pub(crate) struct Binding {
    to: Vec<Option<Entity>>,
    /// The number of this binding among the marks.
    number: u32,
}

impl Entity {
    /// The index of the thing among those of its kind, but for an item.
    pub(crate) fn index(self) -> Option<u32> {
        self.mark().and_then(|at| u32::try_from(at).ok())
    }

    /// The place of the thing among the marks of its kind. An item counts
    /// by its module and its place, which no mark holds: items are few, and
    /// a scan finds them.
    fn mark(self) -> Option<usize> {
        match self {
            Entity::Module(id) => Some(id.index() as usize),
            Entity::Global(id) => Some(id.index() as usize),
            Entity::TypeCon(id) => Some(id.index() as usize),
            Entity::Ctor(id) => Some(id.index() as usize),
            Entity::Level(id) => Some(id.index() as usize),
            Entity::Decided(id) => Some(id.index() as usize),
            Entity::Item(_) => None,
        }
    }
}

impl Binding {
    /// A binding of `slots` slots, the first `seeds` bound in order.
    pub(crate) fn new(slots: u32, seeds: &[Entity]) -> Option<Binding> {
        let number = MARKS.with(|marks| {
            let mut marks = marks.borrow_mut();
            marks.latest = marks.latest.wrapping_add(1);
            marks.latest
        });
        let mut binding = Binding {
            to: vec![None; slots as usize],
            number,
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

    /// What each slot is bound to, in order.
    pub(crate) fn bound(&self) -> &[Option<Entity>] {
        &self.to
    }

    /// A binding known already, as a record of a module keeps one: no read
    /// binds it, and none is checked against it.
    pub(crate) fn known(to: Vec<Option<Entity>>) -> Binding {
        Binding { to, number: 0 }
    }

    /// The binding as numbers: three for each slot, its kind and its ids.
    pub(crate) fn words(bound: &[Option<Entity>]) -> Vec<u32> {
        let mut words = Vec::with_capacity(bound.len() * 3);
        for entity in bound {
            let (kind, a, b) = match *entity {
                None => (NONE, 0, 0),
                Some(Entity::Item(item)) => {
                    (EntityKind::Item as u32, item.module.index(), item.index)
                }
                Some(entity) => (entity.kind() as u32, entity.index().unwrap_or(NONE), 0),
            };
            words.extend_from_slice(&[kind, a, b]);
        }
        words
    }

    /// The binding as numbers by what finds each thing in any run, three
    /// for each slot: its kind and the two numbers of its [`Anchor`].
    /// `None` when `anchor` finds nothing for a thing.
    pub(crate) fn anchor_words(
        bound: &[Option<Entity>],
        anchor: &mut dyn FnMut(Entity) -> Option<Anchor>,
    ) -> Option<Vec<u32>> {
        let mut words = Vec::with_capacity(bound.len() * 3);
        for entity in bound {
            let triple = match *entity {
                None => [NONE, 0, 0],
                Some(entity) => anchor(entity)?.words(),
            };
            words.extend_from_slice(&triple);
        }
        Some(words)
    }

    /// Each anchor of [`Binding::anchor_words`] given to `each`, which may
    /// rewrite it; `None` when the words are no such binding or `each`
    /// gives up on one.
    pub(crate) fn map_anchors(
        words: &mut [u32],
        each: &mut dyn FnMut(Anchor) -> Option<Anchor>,
    ) -> Option<()> {
        let mut triples = words.chunks_exact_mut(3);
        for triple in &mut triples {
            if triple[0] == NONE {
                continue;
            }
            let anchor = Anchor::of_words([triple[0], triple[1], triple[2]])?;
            triple.copy_from_slice(&each(anchor)?.words());
        }
        triples.into_remainder().is_empty().then_some(())
    }

    /// A binding read back from [`Binding::anchor_words`], each anchor
    /// found by `find`.
    pub(crate) fn of_anchor_words(
        words: &[u32],
        find: &mut dyn FnMut(Anchor) -> Option<Entity>,
    ) -> Option<Vec<Option<Entity>>> {
        let triples = words.chunks_exact(3);
        if !triples.remainder().is_empty() {
            return None;
        }
        triples
            .map(|triple| {
                if triple[0] == NONE {
                    return Some(None);
                }
                find(Anchor::of_words([triple[0], triple[1], triple[2]])?).map(Some)
            })
            .collect()
    }

    /// A binding read back from [`Binding::words`].
    pub(crate) fn of_words(words: &[u32]) -> Option<Vec<Option<Entity>>> {
        let triples = words.chunks_exact(3);
        if !triples.remainder().is_empty() {
            return None;
        }
        triples
            .map(|triple| {
                let (kind, a, b) = (triple[0], triple[1], triple[2]);
                if kind == NONE {
                    return Some(None);
                }
                Some(Some(match EntityKind::of_code(kind)? {
                    EntityKind::Item => Entity::Item(ItemRef {
                        module: ModuleId::new(a),
                        index: b,
                    }),
                    kind => Entity::of_index(kind, a)?,
                }))
            })
            .collect()
    }

    /// Binds a slot, or checks it: false when it is bound to another thing,
    /// or the thing to another slot.
    ///
    /// # Cost
    ///
    /// Constant, by the marks, while this is the latest binding; a scan of
    /// its slots for an item, or once a later binding began.
    pub(crate) fn bind(&mut self, slot: u32, entity: Entity) -> bool {
        let Some(place) = self.to.get(slot as usize).copied() else {
            return false;
        };
        if let Some(bound) = place {
            return bound == entity;
        }
        let number = self.number;
        let marked = MARKS.with(|marks| {
            let mut marks = marks.borrow_mut();
            if marks.latest != number {
                return None;
            }
            let index = entity.mark()?;
            let kind = &mut marks.by_kind[entity.kind() as usize];
            if kind.len() <= index {
                kind.resize(index + 1, (0, 0));
            }
            let mark = &mut kind[index];
            if mark.0 == number {
                return Some(false);
            }
            *mark = (number, slot);
            Some(true)
        });
        let free = match marked {
            Some(free) => free,
            None => !self.to.contains(&Some(entity)),
        };
        if free {
            self.to[slot as usize] = Some(entity);
        }
        free
    }
}

/// What a record is written against: the run's answers to each kind of read.
pub(crate) trait Answers {
    /// What `text` reaches from the module, or among its `pub` names.
    fn name(&mut self, member: bool, scope: ModuleId, text: &str) -> Option<Entity>;
    /// Where the parameters of the type of a global have a name, or the
    /// binders of its body when `body`, as a hash.
    fn param(&mut self, entity: Entity, text: &str, body: bool) -> Option<Hash>;
    /// What an item made: its global, its type former, whether it is
    /// absent; `None` when the run cannot say.
    fn made(&mut self, item: ItemRef) -> Option<(Option<GlobalId>, Option<TypeConId>, bool)>;
    /// A thing by the module and name of the item that made it and its place.
    fn anchor(&mut self, kind: EntityKind, key: &str, local: u32) -> Option<Entity>;
    /// The module and name of the item that made a thing, and its place.
    fn anchor_of(&mut self, entity: Entity) -> Option<(String, u32)>;
    /// The hash of what a read of a thing finds, and what it names.
    fn value(&mut self, of: Of, entity: Entity) -> Option<Value>;
    /// The hash of what a table holds, and what it names.
    fn table(&mut self, table: Table) -> Option<Value>;
    /// What a name of the table of builtins, by its place, declared;
    /// `None` for no name of the table.
    fn builtin(&mut self, at: u32) -> Option<Option<Entity>>;
}

/// Checks a record against the run, from a binding with its seeds bound.
/// The binding, when every read holds.
///
/// # Cost
///
/// One answer for each read, and one bind for each slot it names.
pub(crate) fn check(reads: &Reads, seeds: &[Entity], answers: &mut dyn Answers) -> Option<Binding> {
    let mut binding = Binding::new(reads.slots, seeds)?;
    reads
        .each(|rec| holds(rec, &mut binding, answers))
        .then_some(binding)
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
    let mut broken = None;
    let held = reads.each(|rec| {
        if holds(rec, &mut binding, answers) {
            return true;
        }
        broken = Some(match rec {
            // A value names the thing it is of, and what it finds now.
            Rec::Value { of, at, .. } => match binding.get(at) {
                Some(entity) => {
                    let found = answers.value(of, entity).map(|(hash, _)| hash);
                    let key = answers.anchor_of(entity);
                    format!("{rec:?}, of {key:?}, now {found:?}")
                }
                None => format!("{rec:?}"),
            },
            Rec::Table { table, .. } => format!("{rec:?}, now {:?}", answers.table(table)),
            Rec::Builtin { at, .. } => {
                let known = lus_core::library::Known::ALL.get(at as usize);
                format!("{rec:?} ({known:?}), now {:?}", answers.builtin(at))
            }
            _ => format!("{rec:?}"),
        });
        false
    });
    match (held, broken) {
        (true, _) => None,
        (false, Some(broken)) => Some(broken),
        (false, None) => Some("a record not well formed".to_string()),
    }
}

fn holds(rec: Rec<'_>, binding: &mut Binding, answers: &mut dyn Answers) -> bool {
    match rec {
        Rec::Name {
            member,
            scope,
            text,
            answer,
        } => {
            let Some(Entity::Module(module)) = binding.get(scope) else {
                return false;
            };
            match (answer, answers.name(member, module, text)) {
                (None, None) => true,
                (Some(slot), Some(found)) => binding.bind(slot, found),
                _ => false,
            }
        }
        Rec::Made {
            item,
            global,
            type_con,
            absent,
        } => {
            let Some(Entity::Item(item)) = binding.get(item) else {
                return false;
            };
            let Some((now_global, now_type, now_absent)) = answers.made(item) else {
                return false;
            };
            now_absent == absent
                && same(binding, global, now_global.map(Entity::Global))
                && same(binding, type_con, now_type.map(Entity::TypeCon))
        }
        Rec::Anchor {
            slot,
            kind,
            key,
            local,
        } => answers
            .anchor(kind, key, local)
            .is_some_and(|found| found.kind() == kind && binding.bind(slot, found)),
        Rec::Value { of, at, hash, outs } => {
            let Some(entity) = binding.get(at) else {
                return false;
            };
            match answers.value(of, entity) {
                Some((now, named)) => now == *hash && bind_all(binding, outs, &named),
                None => false,
            }
        }
        Rec::Table { table, hash, outs } => match answers.table(table) {
            Some((now, named)) => now == *hash && bind_all(binding, outs, &named),
            None => false,
        },
        Rec::Builtin { at, found } => match answers.builtin(at) {
            Some(now) => same(binding, found, now),
            None => false,
        },
        Rec::Param {
            body,
            at,
            text,
            hash,
        } => binding
            .get(at)
            .and_then(|entity| answers.param(entity, text, body))
            .is_some_and(|now| now == *hash),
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
    /// The slot of each thing named.
    slots: BTreeMap<Entity, u32>,
    /// The thing of each slot, in order.
    order: Vec<Entity>,
    recs: Reads,
    /// Items whose `Made` is written.
    made: std::collections::BTreeSet<ItemRef>,
    /// Whether a thing could not be found again.
    lost: bool,
}

/// Writes a record from the reads of the run, in slots: the thing each slot
/// stands for in this run is known, and the record says how to find it
/// again.
pub(crate) struct Recorder<'a> {
    answers: &'a mut dyn Answers,
    parts: Parts,
    /// What the record may not name by a slot: what the reader made itself.
    own: &'a dyn Fn(Entity) -> bool,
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
            parts: Parts::default(),
            own,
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
            parts,
            own,
        }
    }

    /// The record so far, to take up again.
    pub(crate) fn into_parts(self) -> Parts {
        self.parts
    }

    fn fresh(&mut self, entity: Entity) -> u32 {
        let slot = u32::try_from(self.parts.order.len()).unwrap_or(u32::MAX);
        self.parts.slots.insert(entity, slot);
        self.parts.order.push(entity);
        slot
    }

    /// The slot of a thing already named.
    pub(crate) fn bound(&self, entity: Entity) -> Option<u32> {
        self.parts.slots.get(&entity).copied()
    }

    /// The things given a slot so far, in the order of their slots.
    pub(crate) fn slotted(&self) -> &[Entity] {
        &self.parts.order
    }

    /// The globals whose bodies the record reads so far.
    pub(crate) fn bodies_read(&self) -> Vec<GlobalId> {
        let mut found = Vec::new();
        self.parts.recs.each(|rec| {
            if let Rec::Value {
                of: Of::Body, at, ..
            } = rec
                && let Some(Entity::Global(id)) = self.parts.order.get(at as usize)
            {
                found.push(*id);
            }
            true
        });
        found
    }

    /// The slot of a thing named by what a read found: a new slot the read
    /// binds, or the slot it has.
    fn named(&mut self, entity: Entity) -> u32 {
        match self.parts.slots.get(&entity) {
            Some(slot) => *slot,
            None => self.fresh(entity),
        }
    }

    /// The slot of a thing a read is of: one a read before it bound, or one
    /// an anchor finds.
    pub(crate) fn reach(&mut self, entity: Entity) -> Option<u32> {
        if let Some(slot) = self.parts.slots.get(&entity) {
            return Some(*slot);
        }
        let Some((key, local)) = self.answers.anchor_of(entity) else {
            self.parts.lost = true;
            return None;
        };
        let slot = self.fresh(entity);
        let (start, len) = self.parts.recs.text_of(&key);
        self.parts.recs.data.extend_from_slice(&[
            ANCHOR,
            slot,
            entity.kind() as u32,
            start,
            len,
            local,
        ]);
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
        let (start, len) = self.parts.recs.text_of(text);
        self.parts.recs.data.extend_from_slice(&[
            NAME,
            u32::from(member),
            scope,
            start,
            len,
            answer.unwrap_or(NONE),
        ]);
        if let Some(Entity::Item(item)) =
            answer.and_then(|slot| self.parts.order.get(slot as usize).copied())
        {
            self.made_of(item);
        }
    }

    /// What an item made, once for each item the record names.
    fn made_of(&mut self, item: ItemRef) {
        if !self.parts.made.insert(item) {
            return;
        }
        let Some(at) = self.bound(Entity::Item(item)) else {
            return;
        };
        // What the reader's own item made gets a slot like any other: the
        // binding checks it is what the item made, and no read of it is
        // written.
        let Some((global, type_con, absent)) = self.answers.made(item) else {
            self.parts.lost = true;
            return;
        };
        let global = global.map(|found| self.named(Entity::Global(found)));
        let type_con = type_con.map(|found| self.named(Entity::TypeCon(found)));
        self.parts.recs.data.extend_from_slice(&[
            MADE,
            at,
            global.unwrap_or(NONE),
            type_con.unwrap_or(NONE),
            u32::from(absent),
        ]);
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
            self.parts.lost = true;
            return;
        };
        let outs = self.outs(&named);
        let hash = self.parts.recs.hash_of(hash);
        self.parts
            .recs
            .data
            .extend_from_slice(&[VALUE, of as u32, at, hash]);
        self.parts.recs.outs_of(&outs);
    }

    /// A read of where the parameters of a global have a name, or the
    /// binders of its body when `body`.
    pub(crate) fn param(&mut self, entity: Entity, text: &str, body: bool) {
        if (self.own)(entity) {
            return;
        }
        let Some(at) = self.reach(entity) else {
            return;
        };
        let Some(hash) = self.answers.param(entity, text, body) else {
            self.parts.lost = true;
            return;
        };
        let hash = self.parts.recs.hash_of(hash);
        let (start, len) = self.parts.recs.text_of(text);
        self.parts
            .recs
            .data
            .extend_from_slice(&[PARAM, u32::from(body), at, start, len, hash]);
    }

    /// A table read.
    pub(crate) fn table(&mut self, table: Table) {
        let Some((hash, named)) = self.answers.table(table) else {
            self.parts.lost = true;
            return;
        };
        let outs = self.outs(&named);
        let hash = self.parts.recs.hash_of(hash);
        self.parts
            .recs
            .data
            .extend_from_slice(&[TABLE, table as u32, hash]);
        self.parts.recs.outs_of(&outs);
    }

    /// A read of a name of the table of builtins, by its place.
    pub(crate) fn builtin(&mut self, at: u32) {
        let Some(found) = self.answers.builtin(at) else {
            self.parts.lost = true;
            return;
        };
        let found = match found {
            Some(entity) => self.outs(&[entity]).first().copied().unwrap_or(NONE),
            None => NONE,
        };
        self.parts
            .recs
            .data
            .extend_from_slice(&[BUILTIN, at, found]);
    }

    /// The slots of what a value names, which the check binds or checks.
    pub(crate) fn outs(&mut self, named: &[Entity]) -> Vec<u32> {
        let mut outs = Vec::with_capacity(named.len());
        for entity in named {
            if (self.own)(*entity) && self.bound(*entity).is_none() {
                // What the reader made is no slot, but for a seed: a read
                // that names it cannot be checked by slots alone.
                self.parts.lost = true;
            }
            outs.push(self.named(*entity));
        }
        outs
    }

    /// The record, with the thing of this run each of its slots stands
    /// for, or `None` when a thing could not be found again.
    pub(crate) fn finish_bound(self) -> Option<(Reads, Vec<Entity>)> {
        let order = self.parts.order.clone();
        Some((self.finish()?, order))
    }

    /// The record, or `None` when a thing could not be found again.
    pub(crate) fn finish(self) -> Option<Reads> {
        let parts = self.parts;
        if parts.lost {
            return None;
        }
        Some(Reads {
            slots: u32::try_from(parts.order.len()).ok()?,
            ..parts.recs
        })
    }
}
