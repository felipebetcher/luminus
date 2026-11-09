//! Records of blocks keyed by identity (`docs/compiler.md` 3.10).
//!
//! A block is taken in place of elaborating it when a record is found under
//! its key, with no read checked: the key holds what elaborating it reads.
//! That is its tokens, its module and the name of its item (the statement
//! key), what each name it writes reaches from its module and, through each
//! module so reached, among that module's names, each by its identity
//! (`super::known`), and the tables of the signature as the block begins.
//! Every other thing the block reads is reached through what those name, so
//! their identities hold it (a Merkle hash).
//!
//! The record is the entry of the statement whole, which names each thing
//! outside it by a place in a list of identities: taking it maps the list to
//! the things of this run by those identities.

use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};
use lus_term::identity::Thing;
use lus_term::ids::LevelId;
use lus_term::read_set;

use super::known::{Known, equation_identity, equations, lowest_identity};
use super::slots::{Entity, EntityKind};
use crate::ctx::Ctx;
use crate::items::ItemRef;
use crate::lookup::{Head, MemberError};
use crate::session::ModuleId;

/// The most modules a block's names may reach through other modules: a key
/// that would need more is not made.
const MODULES: usize = 64;

/// A block as the store keeps it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct BlockRecord {
    /// The things the entry names outside the block, each by its kind (as
    /// [`EntityKind`] numbers it) and its identity, by the slot it names it
    /// by.
    pub(crate) things: Vec<(u8, Hash)>,
    /// The fuels of its definition, from the place of its value.
    pub(crate) fuels: Vec<i64>,
    /// The entry of the statement whole.
    pub(crate) entry: lus_image::Bytes,
}

lus_image::image_struct!(BlockRecord {
    things,
    fuels,
    entry
});

impl BlockRecord {
    /// The record `bytes` hold.
    pub(crate) fn read(bytes: &[u8]) -> Option<BlockRecord> {
        let mut reader = Reader::new(bytes);
        let record = BlockRecord::get(&mut reader).ok()?;
        (reader.left() == 0).then_some(record)
    }

    /// Its bytes.
    pub(crate) fn bytes(&self) -> Option<Vec<u8>> {
        let mut writer = Writer::new();
        self.put(&mut writer);
        writer.finish().ok()
    }
}

/// The key of the block of `item`, whose statement key is `statement` and
/// whose text is `text`, as it begins; `None` when a name it writes reaches
/// a thing with no identity.
///
/// # Cost
///
/// One lexing of the text, one lookup of each name it writes from its
/// module, one of each in each module those reach, and one hash of the
/// tables of the signature.
pub(crate) fn key(ctx: &Ctx<'_, '_>, item: ItemRef, statement: &Hash, text: &str) -> Option<Hash> {
    let elab = &ctx.cache()?.elab;
    let paused = read_set::pause();
    let found = key_unnoted(ctx, elab, item, statement, text);
    read_set::resume(paused);
    found
}

fn key_unnoted(
    ctx: &Ctx<'_, '_>,
    elab: &Known,
    item: ItemRef,
    statement: &Hash,
    text: &str,
) -> Option<Hash> {
    let session = ctx.session();
    let names = super::key::names_of(text);
    let at = ctx.statement();
    let mut hasher = Hasher::new("luminus block key");
    let Some(tables) = elab.tables(ctx) else {
        if ctx.cache().is_some_and(|state| state.cache.debug) {
            eprintln!("cache: no block key: a table names a thing with no identity");
        }
        return None;
    };
    hasher.hash(statement).hash(&tables);
    hasher.u64(names.len() as u64);
    let mut modules: Vec<ModuleId> = Vec::new();
    for name in &names {
        hasher.text(name);
        let found = session
            .interner
            .find(name)
            .and_then(|sym| session.lookup(item.module, at, sym));
        if head(ctx, elab, item, found, &mut hasher, &mut modules).is_none() {
            if ctx.cache().is_some_and(|state| state.cache.debug) {
                eprintln!("cache: no block key: {name} reaches a thing with no identity");
            }
            return None;
        }
    }
    let mut next = 0;
    while let Some(&target) = modules.get(next) {
        next += 1;
        hasher.u8(0xfe).text(session.name_of(target));
        for name in &names {
            let Some(sym) = session.interner.find(name) else {
                hasher.u8(0);
                continue;
            };
            match session.member(target, sym) {
                Ok(found) => head(ctx, elab, item, Some(found), &mut hasher, &mut modules)?,
                Err(MemberError::Unknown) => {
                    hasher.u8(4);
                }
                Err(MemberError::NotPub { .. }) => {
                    hasher.u8(5);
                }
                Err(MemberError::NotChecked) => {
                    hasher.u8(6);
                }
            }
        }
    }
    Some(hasher.finish_hash())
}

/// What a name reaches, into `hasher`: nothing, a module by its name (which
/// joins `modules`), the block's own item, or an item by the identities of
/// what it made. `None` when the item made a thing with no identity, or the
/// names reach too many modules.
fn head(
    ctx: &Ctx<'_, '_>,
    elab: &Known,
    own: ItemRef,
    found: Option<Head>,
    hasher: &mut Hasher,
    modules: &mut Vec<ModuleId>,
) -> Option<()> {
    let session = ctx.session();
    match found {
        None => {
            hasher.u8(0);
        }
        Some(Head::Module(module)) => {
            if !modules.contains(&module) {
                if modules.len() == MODULES {
                    return None;
                }
                modules.push(module);
            }
            hasher.u8(1).text(session.name_of(module));
        }
        Some(Head::Item(item)) if item == own => {
            hasher.u8(2);
        }
        Some(Head::Item(item)) => {
            hasher.u8(3);
            let global = ctx.global_of_item(item).map(Thing::Global);
            let former = ctx.type_of_item(item).map(Thing::TypeCon);
            if global.is_none() && former.is_none() {
                // An item that made nothing failed: what reads it fails too.
                hasher
                    .u8(0)
                    .text(session.name_of(item.module))
                    .u32(item.index);
            }
            for thing in global.into_iter().chain(former) {
                hasher.u8(1).hash(&elab.things.of(thing)?);
            }
        }
    }
    Some(())
}

/// The identity of a thing an entry names outside its block, with its kind.
/// A module or an item is named only by the reads of the old records, never
/// by an entry's terms, and counts by its kind alone.
pub(crate) fn thing_identity(
    ctx: &Ctx<'_, '_>,
    elab: &Known,
    entity: Entity,
) -> Option<(u8, Hash)> {
    let kind = entity.kind() as u8;
    let identity = match entity {
        Entity::Global(id) => elab.things.of(Thing::Global(id))?,
        Entity::TypeCon(id) => elab.things.of(Thing::TypeCon(id))?,
        Entity::Ctor(id) => elab.things.of(Thing::Ctor(id))?,
        Entity::Level(id) if Some(id) == ctx.levels().lowest() => lowest_identity(),
        Entity::Level(id) => *elab.levels.get(&id)?,
        Entity::Decided(id) => {
            equation_identity(equations(ctx).iter().position(|found| *found == id)?)
        }
        Entity::Module(_) | Entity::Item(_) => Hash::default(),
    };
    Some((kind, identity))
}

/// The thing of this run each identity of `things` names; `None` when one
/// names none. A module or an item stands for nothing.
pub(crate) fn binding(
    ctx: &Ctx<'_, '_>,
    elab: &Known,
    things: &[(u8, Hash)],
) -> Option<Vec<Option<Entity>>> {
    let table = equations(ctx);
    let lowest = ctx.levels().lowest();
    let mut bound = Vec::with_capacity(things.len());
    for (kind, identity) in things {
        let found = if *kind == EntityKind::Module as u8 || *kind == EntityKind::Item as u8 {
            None
        } else if *kind == EntityKind::Level as u8 {
            let level: Option<LevelId> = if *identity == lowest_identity() {
                lowest
            } else {
                elab.level_of.get(identity).copied()
            };
            Some(Entity::Level(level?))
        } else if *kind == EntityKind::Decided as u8 {
            let at = (0..table.len()).find(|at| equation_identity(*at) == *identity)?;
            Some(Entity::Decided(*table.get(at)?))
        } else {
            let entity = match elab.things.find(identity)? {
                Thing::Global(id) => Entity::Global(id),
                Thing::TypeCon(id) => Entity::TypeCon(id),
                Thing::Ctor(id) => Entity::Ctor(id),
            };
            (entity.kind() as u8 == *kind).then_some(entity)?;
            Some(entity)
        };
        bound.push(found);
    }
    Some(bound)
}
