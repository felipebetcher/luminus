//! Verdicts of the kernel kept by identity (`docs/compiler.md` 3.10).
//!
//! The kernel reads the core and the tables of the passes, never the
//! source. So a verdict is keyed by the identity the kernel reads of what it
//! checks (`lus_term::identity`, with the tables of the passes): every body,
//! every decision, what the tables say, over the same identities of what it
//! names, and the tables of the signature as they went to the kernel. A run
//! that computes the key finds the verdict with one lookup and reads nothing
//! again. The kernel's bytes of a verdict name globals, type formers,
//! constructors and levels of the run that kept it; the record names each
//! by its place in a list of identities, which this run maps back to its
//! own things.
//!
//! A global of the run gets its identity once its piece goes to the
//! kernel: the passes have run over it, and nothing of it changes after.
//! Globals and type formers are hashed by strongly connected components of
//! what they name, so a cycle through a forward declaration is one unit.

use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};
use lus_term::check::CheckInfo;
use lus_term::identity::Thing;
use lus_term::ids::{
    CtorId, DecidedId, FixId, GlobalId, IdMap, LetId, LevelId, MatchId, Name, Relocate,
    TelescopeId, TermId, TypeConId,
};
use lus_term::read_set::{self, Read};
use lus_term::store::portable::{Export, Outside};

use super::known::{Known, Node, equations, lowest_identity, name_text, names};
use crate::ctx::Ctx;

/// What the run knows of the identities the kernel reads, and of the
/// verdicts it was offered and found.
#[derive(Default)]
pub(crate) struct Verdicts {
    /// The identities the kernel reads.
    kernel: Known,
    /// The key of the verdict of each global sent to the kernel.
    keys: IdMap<GlobalId, Hash>,
    /// Under `verify`: what a verdict found under each key holds, to compare
    /// with what the run keeps.
    would: Vec<(Hash, Vec<u8>)>,
    /// How many verdicts were offered and kept, and the time spent on
    /// identities, for `LUS_CACHE_SAY`.
    offered: u32,
    kept: u32,
    identifying: std::time::Duration,
}

/// A verdict as the store keeps it.
#[derive(Clone, PartialEq, Eq, Debug)]
struct KeptVerdict {
    /// The identity of each member, in order.
    members: Vec<Hash>,
    /// The things the kernel's bytes name: a kind (global, type former,
    /// constructor, level) and an identity, by the number the bytes name it
    /// by.
    things: Vec<(u8, Hash)>,
    /// The kernel's bytes.
    payload: lus_image::Bytes,
}

lus_image::image_struct!(KeptVerdict {
    members,
    things,
    payload
});

const GLOBAL: u8 = 0;
const FORMER: u8 = 1;
const CTOR: u8 = 2;
const LEVEL: u8 = 3;

impl Verdicts {
    /// The hash of the tables of the signature as the kernel reads them now:
    /// the names of the table of builtins, the equations, the first thread
    /// and the some-type, the cells of static memory, the devices and
    /// whether the program declares an action, each thing by its identity.
    /// `None` when one has none.
    fn tables(&self, ctx: &Ctx<'_, '_>) -> Option<Hash> {
        let paused = read_set::pause();
        let found = self.tables_unnoted(ctx);
        read_set::resume(paused);
        found
    }

    fn tables_unnoted(&self, ctx: &Ctx<'_, '_>) -> Option<Hash> {
        let store = ctx.cx().store();
        let signature = ctx.cx().signature();
        let builtins = signature.builtins();
        let global = |id: GlobalId| self.kernel.things.of(Thing::Global(id));
        let mut hasher = Hasher::new("luminus verdict tables");
        for known in lus_term::library::Known::ALL {
            match builtins.found_unnoted(*known) {
                None => {
                    hasher.u8(0);
                }
                Some(lus_term::library::Found::Global(id)) => {
                    hasher.u8(1).hash(&global(id)?);
                }
                Some(lus_term::library::Found::Type(id)) => {
                    hasher
                        .u8(2)
                        .hash(&self.kernel.things.of(Thing::TypeCon(id))?);
                }
                Some(lus_term::library::Found::Ctor(id)) => {
                    hasher.u8(3).hash(&self.kernel.things.of(Thing::Ctor(id))?);
                }
            }
        }
        let table = equations(ctx);
        let text = |name: Name| name_text(ctx, name);
        let identified = |_: DecidedId| false;
        let identify = |outside: Outside| match outside {
            Outside::Global(id) => self.kernel.things.of(Thing::Global(id)),
            Outside::TypeCon(id) => self.kernel.things.of(Thing::TypeCon(id)),
            Outside::Ctor(id) => self.kernel.things.of(Thing::Ctor(id)),
            Outside::Level(id) => {
                if Some(id) == ctx.levels().lowest() {
                    Some(lowest_identity())
                } else {
                    self.kernel.levels.get(&id).copied()
                }
            }
            Outside::Decided(_) | Outside::Name(_) => None,
        };
        let mut export = Export::new(store, &text, &identified).with_identities(&identify);
        let mut term = |id: TermId, hasher: &mut Hasher| -> Option<()> {
            let at = export.term(id).ok()?;
            hasher.hash(&export.hash_of(at)?);
            Some(())
        };
        hasher.u64(table.len() as u64);
        for id in &table {
            let decided = store.decided(*id)?;
            term(decided.goal, &mut hasher)?;
        }
        let (_, roots, some_value) = builtins.parts_unnoted();
        for part in [roots, some_value] {
            match part {
                Some(id) => hasher.u8(1).hash(&global(id)?),
                None => hasher.u8(0),
            };
        }
        for (id, cell) in signature.statics() {
            hasher.hash(&global(id)?).hash(&global(cell.access)?);
            term(cell.ty, &mut hasher)?;
            term(cell.value, &mut hasher)?;
        }
        hasher.u8(0xff);
        for (id, device) in signature.devices() {
            hasher.hash(&global(id)?).hash(&global(device)?);
        }
        hasher.u8(u8::from(signature.has_actions()));
        if export.unidentified() {
            return None;
        }
        Some(hasher.finish_hash())
    }
}

/// The key of the verdict of a global of identity `identity` under tables
/// of hash `tables`.
fn key(tables: &Hash, identity: &Hash) -> Hash {
    Hasher::new("luminus verdict key")
        .hash(tables)
        .hash(identity)
        .finish_hash()
}

/// Moves the ids of a verdict this run checked into the places of a list of
/// identities.
struct IntoThings<'a> {
    verdicts: &'a Verdicts,
    things: Vec<(u8, Hash)>,
    places: IdMap<(u8, u32), u32>,
}

impl IntoThings<'_> {
    fn place(&mut self, kind: u8, index: u32, identity: Option<Hash>) -> Option<u32> {
        if let Some(&at) = self.places.get(&(kind, index)) {
            return Some(at);
        }
        let at = u32::try_from(self.things.len()).ok()?;
        self.things.push((kind, identity?));
        self.places.insert((kind, index), at);
        Some(at)
    }
}

impl Relocate for IntoThings<'_> {
    fn global(&mut self, id: GlobalId) -> Option<GlobalId> {
        let identity = self.verdicts.kernel.things.of(Thing::Global(id));
        self.place(GLOBAL, id.index(), identity).map(GlobalId::new)
    }
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
        let identity = self.verdicts.kernel.things.of(Thing::TypeCon(id));
        self.place(FORMER, id.index(), identity).map(TypeConId::new)
    }
    fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
        let identity = self.verdicts.kernel.things.of(Thing::Ctor(id));
        self.place(CTOR, id.index(), identity).map(CtorId::new)
    }
    fn level(&mut self, id: LevelId) -> Option<LevelId> {
        let identity = self.verdicts.kernel.levels.get(&id).copied();
        self.place(LEVEL, id.index(), identity).map(LevelId::new)
    }
    fn term(&mut self, _: TermId) -> Option<TermId> {
        None
    }
    fn telescope(&mut self, _: TelescopeId) -> Option<TelescopeId> {
        None
    }
    fn let_id(&mut self, _: LetId) -> Option<LetId> {
        None
    }
    fn match_id(&mut self, _: MatchId) -> Option<MatchId> {
        None
    }
    fn fix(&mut self, _: FixId) -> Option<FixId> {
        None
    }
    fn decided(&mut self, _: DecidedId) -> Option<DecidedId> {
        None
    }
}

/// Moves the places of a kept verdict to the things of this run.
struct IntoRun(Vec<(u8, u32)>);

impl IntoRun {
    fn get(&self, kind: u8, at: u32) -> Option<u32> {
        let (found, index) = *self.0.get(at as usize)?;
        (found == kind).then_some(index)
    }
}

impl Relocate for IntoRun {
    fn global(&mut self, id: GlobalId) -> Option<GlobalId> {
        self.get(GLOBAL, id.index()).map(GlobalId::new)
    }
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
        self.get(FORMER, id.index()).map(TypeConId::new)
    }
    fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
        self.get(CTOR, id.index()).map(CtorId::new)
    }
    fn level(&mut self, id: LevelId) -> Option<LevelId> {
        self.get(LEVEL, id.index()).map(LevelId::new)
    }
    fn term(&mut self, _: TermId) -> Option<TermId> {
        None
    }
    fn telescope(&mut self, _: TelescopeId) -> Option<TelescopeId> {
        None
    }
    fn let_id(&mut self, _: LetId) -> Option<LetId> {
        None
    }
    fn match_id(&mut self, _: MatchId) -> Option<MatchId> {
        None
    }
    fn fix(&mut self, _: FixId) -> Option<FixId> {
        None
    }
    fn decided(&mut self, _: DecidedId) -> Option<DecidedId> {
        None
    }
}

impl Verdicts {
    /// How many globals have an identity.
    fn kernel_count(&self, globals: u32) -> usize {
        (0..globals)
            .filter(|at| {
                self.kernel
                    .things
                    .of(Thing::Global(GlobalId::new(*at)))
                    .is_some()
            })
            .count()
    }

    /// The thing of this run a kept verdict names by `kind` and `identity`.
    fn thing(&self, kind: u8, identity: &Hash) -> Option<u32> {
        match (kind, self.kernel.things.find(identity)?) {
            (GLOBAL, Thing::Global(id)) => Some(id.index()),
            (FORMER, Thing::TypeCon(id)) => Some(id.index()),
            (CTOR, Thing::Ctor(id)) => Some(id.index()),
            _ => None,
        }
    }

    fn thing_or_level(&self, kind: u8, identity: &Hash) -> Option<u32> {
        if kind == LEVEL {
            return self.kernel.level_of.get(identity).map(|id| id.index());
        }
        self.thing(kind, identity)
    }
}

/// The verdicts kept for `globals`, each once: the globals get their
/// identities and their keys, and each key is looked up once. Under
/// `verify` nothing is offered, and what would have been is kept to compare.
///
/// # Cost
///
/// The identities of the globals not identified yet, one hash of the
/// tables, and one lookup in the store for each global.
pub(crate) fn offers(
    ctx: &mut Ctx<'_, '_>,
    info: &CheckInfo,
    globals: &[GlobalId],
) -> Vec<crate::verdicts::Offer> {
    let Some(end) = globals.iter().map(|id| id.index() + 1).max() else {
        return Vec::new();
    };
    let Some(verify) = ctx.cache().map(|state| state.cache.verify) else {
        return Vec::new();
    };
    let mut verdicts = match ctx.cache_mut() {
        Some(state) => std::mem::take(&mut state.verdicts),
        None => return Vec::new(),
    };
    let clock = std::time::Instant::now();
    if verify && verdicts.kernel.names.is_none() {
        verdicts.kernel = std::mem::take(&mut verdicts.kernel).keeping_names();
    }
    verdicts.kernel.identify(ctx, Some(info), end);
    let tables = verdicts.tables(ctx);
    verdicts.identifying += clock.elapsed();
    let mut asked: Vec<(GlobalId, Hash)> = Vec::new();
    if let Some(tables) = tables {
        for id in globals {
            if let Some(identity) = verdicts.kernel.things.of(Thing::Global(*id)) {
                let key = key(&tables, &identity);
                verdicts.keys.insert(*id, key);
                asked.push((*id, key));
            }
        }
    }
    let mut offers = Vec::new();
    if let Some(state) = ctx.cache() {
        let keys: Vec<Hash> = asked.iter().map(|(_, key)| *key).collect();
        let found = state.cache.store.results(&keys);
        let mut seen: std::collections::BTreeSet<Vec<GlobalId>> = Default::default();
        for ((_, key), bytes) in asked.iter().zip(found) {
            let Some(bytes) = bytes else {
                continue;
            };
            if verify {
                verdicts.would.push((*key, bytes));
                continue;
            }
            let Some(kept) = read_kept(&bytes) else {
                continue;
            };
            let members: Option<Vec<GlobalId>> = kept
                .members
                .iter()
                .map(|identity| verdicts.thing(GLOBAL, identity).map(GlobalId::new))
                .collect();
            let Some(members) = members else {
                continue;
            };
            if !seen.insert(members.clone()) {
                continue;
            }
            let places: Option<Vec<(u8, u32)>> = kept
                .things
                .iter()
                .map(|(kind, identity)| Some((*kind, verdicts.thing_or_level(*kind, identity)?)))
                .collect();
            let Some(places) = places else {
                continue;
            };
            offers.push(crate::verdicts::Offer {
                globals: members,
                payload: kept.payload.0,
                relocate: Box::new(IntoRun(places)),
            });
        }
    }
    verdicts.offered += u32::try_from(offers.len()).unwrap_or(u32::MAX);
    if let Some(state) = ctx.cache_mut() {
        state.verdicts = verdicts;
    }
    offers
}

/// The verdict `bytes` hold.
fn read_kept(bytes: &[u8]) -> Option<KeptVerdict> {
    let mut reader = Reader::new(bytes);
    let kept = KeptVerdict::get(&mut reader).ok()?;
    (reader.left() == 0).then_some(kept)
}

/// Keeps each verdict the kernel found whose members all went to it with a
/// key, under the key of each member. Under `verify`, a verdict that differs
/// from the one kept under its key, and a read of the kernel the key does not
/// hold, are differences.
///
/// # Cost
///
/// One relocation of the kernel's bytes of each verdict, and one write for
/// each member, sent to the writer thread.
pub(crate) fn keep(ctx: &mut Ctx<'_, '_>, found: Vec<crate::verdicts::Found>) {
    let Some(state) = ctx.cache() else {
        return;
    };
    let cache = state.cache.clone();
    let verdicts = &state.verdicts;
    let mut kept = 0u32;
    for verdict in found {
        let keys: Option<Vec<Hash>> = verdict
            .globals
            .iter()
            .map(|id| verdicts.keys.get(id).copied())
            .collect();
        let members: Option<Vec<Hash>> = verdict
            .globals
            .iter()
            .map(|id| verdicts.kernel.things.of(Thing::Global(*id)))
            .collect();
        let (Some(keys), Some(members)) = (keys, members) else {
            continue;
        };
        if cache.verify
            && let Some(read) = uncovered(ctx, verdicts, &verdict.globals, &verdict.reads)
        {
            cache.differ(format!(
                "a verdict of {} reads {read:?}, which its key does not hold",
                names(ctx, &verdict.globals)
            ));
        }
        let mut into = IntoThings {
            verdicts,
            things: Vec::new(),
            places: IdMap::default(),
        };
        let Some(payload) = (verdict.payload)(&mut into) else {
            continue;
        };
        let record = KeptVerdict {
            members,
            things: into.things,
            payload: lus_image::Bytes(payload),
        };
        let mut writer = Writer::new();
        record.put(&mut writer);
        let Ok(bytes) = writer.finish() else {
            continue;
        };
        for key in &keys {
            if cache.verify {
                if let Some((_, would)) = verdicts.would.iter().find(|(found, _)| found == key)
                    && *would != bytes
                {
                    cache.differ(format!(
                        "the verdict of {} differs from the one kept",
                        names(ctx, &verdict.globals)
                    ));
                }
                continue;
            }
            cache.store.keep(key, bytes.clone());
        }
        kept += 1;
    }
    // The verdicts are the last the run keeps: they are written before the
    // process can end.
    cache.store.flush();
    let globals = ctx.cx().signature().global_count();
    if let Some(state) = ctx.cache_mut() {
        let verdicts = &mut state.verdicts;
        verdicts.kept += kept;
        if state.cache.say {
            eprintln!(
                "lus: cache: verdicts: {} offered, {} kept, {} globals identified in {:?}",
                verdicts.offered,
                verdicts.kept,
                verdicts.kernel_count(globals),
                verdicts.identifying
            );
        }
    }
}

/// A read of the kernel's check of `members` that names a global outside
/// what the members and the tables of the signature name, through the
/// globals and type formers each names: what their key does not hold.
fn uncovered(
    ctx: &Ctx<'_, '_>,
    verdicts: &Verdicts,
    members: &[GlobalId],
    reads: &read_set::Packed,
) -> Option<Read> {
    let mut reached: std::collections::BTreeSet<Node> = Default::default();
    let mut work: Vec<Node> = members.iter().map(|id| Node::Global(id.index())).collect();
    let paused = read_set::pause();
    let signature = ctx.cx().signature();
    let builtins = signature.builtins();
    for known in lus_term::library::Known::ALL {
        match builtins.found_unnoted(*known) {
            Some(lus_term::library::Found::Global(id)) => work.push(Node::Global(id.index())),
            Some(lus_term::library::Found::Type(id)) => work.push(Node::Former(id.index())),
            Some(lus_term::library::Found::Ctor(id)) => {
                if let Some(ctor) = signature.ctor(id) {
                    work.push(Node::Former(ctor.type_con.index()));
                }
            }
            None => {}
        }
    }
    let (_, roots, some_value) = builtins.parts_unnoted();
    work.extend(
        roots
            .into_iter()
            .chain(some_value)
            .map(|id| Node::Global(id.index())),
    );
    for (id, cell) in signature.statics() {
        work.extend([Node::Global(id.index()), Node::Global(cell.access.index())]);
    }
    for (id, device) in signature.devices() {
        work.extend([Node::Global(id.index()), Node::Global(device.index())]);
    }
    read_set::resume(paused);
    while let Some(node) = work.pop() {
        if !reached.insert(node) {
            continue;
        }
        if let Some(named) = verdicts
            .kernel
            .names
            .as_ref()
            .and_then(|names| names.get(&node))
        {
            work.extend(named.iter().copied());
        }
    }
    reads.iter().find(|read| match read {
        Read::Decl(id) | Read::Body(id) | Read::HasBody(id) | Read::Derived(_, id) => {
            !reached.contains(&Node::Global(id.index()))
        }
        Read::TypeCon(id) => !reached.contains(&Node::Former(id.index())),
        _ => false,
    })
}
