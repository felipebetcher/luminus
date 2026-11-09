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
//! The identity names everything outside by the identity the kernel reads
//! of it, so it covers every body and table the check can reach, and the
//! kernel notes no reads for it (`lus_kernel::Checking::trace_reads`).
//! Globals and type formers are hashed by strongly connected components of
//! what they name, so a cycle through a forward declaration is one unit.

use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};
use lus_term::check::CheckInfo;
use lus_term::identity::{Identities, Thing};
use lus_term::ids::{
    CtorId, DecidedId, FixId, GlobalId, IdMap, LetId, LevelId, MatchId, Name, Relocate,
    TelescopeId, TermId, TypeConId,
};
use lus_term::read_set::{self, Read};
use lus_term::store::portable::{Export, Outside};

use super::known::{Known, equation_identity, equations, lowest_identity, name_text, names};
use crate::ctx::Ctx;

/// What the run knows of the identities the kernel reads, and of the
/// verdicts it was offered and found.
#[derive(Default)]
pub(crate) struct Verdicts {
    /// The identity the kernel reads of each global, type former and
    /// constructor identified so far.
    kernel: Identities,
    /// The globals and type formers below these counts were identified,
    /// with an identity or with none.
    done: (u32, u32),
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
    /// The identity of each global and type former the kernel read: a read
    /// through a memo filled in another check names what the key does not.
    /// The verdict is offered only where each is in the run.
    read: Vec<Hash>,
}

lus_image::image_struct!(KeptVerdict {
    members,
    things,
    payload,
    read
});

const GLOBAL: u8 = 0;
const FORMER: u8 = 1;
const CTOR: u8 = 2;
const LEVEL: u8 = 3;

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
    elab: &'a Known,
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
        let identity = self.verdicts.kernel.of(Thing::Global(id));
        self.place(GLOBAL, id.index(), identity).map(GlobalId::new)
    }
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
        let identity = self.verdicts.kernel.of(Thing::TypeCon(id));
        self.place(FORMER, id.index(), identity).map(TypeConId::new)
    }
    fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
        let identity = self.verdicts.kernel.of(Thing::Ctor(id));
        self.place(CTOR, id.index(), identity).map(CtorId::new)
    }
    fn level(&mut self, id: LevelId) -> Option<LevelId> {
        let identity = self.elab.levels.get(&id).copied();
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
    /// Gives each global below `globals` and each type former not
    /// identified yet the identity the kernel reads. It is a Merkle hash:
    /// the elaboration identity, the type, the body with what its decisions
    /// found, and what the tables of the passes say of it, with each thing
    /// it names by the identity the kernel reads of that thing. So it covers
    /// every body and every table the check of the global can reach, and the
    /// verdict needs no list of what the kernel read. What is new is hashed
    /// by strongly connected components of what it names, callees first; a
    /// member of a component names another by its place.
    ///
    /// # Cost
    ///
    /// Two walks of the type, the body and the cell of each new global and
    /// of the telescopes of each new type former: one to find what it names,
    /// one to hash it.
    fn identify(&mut self, ctx: &Ctx<'_, '_>, info: &CheckInfo, elab: &Known, globals: u32) {
        let paused = read_set::pause();
        let signature = ctx.cx().signature();
        let formers = signature.type_con_count();
        let mut nodes: Vec<Thing> = (self.done.0..globals)
            .map(|at| Thing::Global(GlobalId::new(at)))
            .collect();
        nodes.extend((self.done.1..formers).map(|at| Thing::TypeCon(TypeConId::new(at))));
        let mut place: IdMap<Thing, usize> = IdMap::default();
        for (at, node) in nodes.iter().enumerate() {
            place.insert(*node, at);
        }
        // What each new thing names among the new ones.
        let node_of = |outside: Outside| -> Option<usize> {
            let thing = match outside {
                Outside::Global(id) => Thing::Global(id),
                Outside::TypeCon(id) => Thing::TypeCon(id),
                Outside::Ctor(id) => Thing::TypeCon(signature.ctor(id)?.type_con),
                _ => return None,
            };
            place.get(&thing).copied()
        };
        let edges: Vec<Vec<usize>> = nodes
            .iter()
            .map(|node| {
                let mut found: Vec<usize> = names_of(ctx, *node)
                    .into_iter()
                    .filter_map(node_of)
                    .collect();
                found.sort_unstable();
                found.dedup();
                found
            })
            .collect();
        for component in components(&edges) {
            self.identify_component(ctx, info, elab, &nodes, &component);
        }
        self.done = (globals.max(self.done.0), formers.max(self.done.1));
        read_set::resume(paused);
    }

    /// Hashes the component of the places `component` of `nodes`, whose
    /// callees outside it are identified. A member with no identity leaves
    /// the whole component with none.
    fn identify_component(
        &mut self,
        ctx: &Ctx<'_, '_>,
        info: &CheckInfo,
        elab: &Known,
        nodes: &[Thing],
        component: &[usize],
    ) {
        let store = ctx.cx().store();
        let signature = ctx.cx().signature();
        let table = equations(ctx);
        let lowest = ctx.levels().lowest();
        let text = |name: Name| name_text(ctx, name);
        let identified = |id: DecidedId| table.contains(&id);
        let members: Vec<Thing> = component
            .iter()
            .filter_map(|at| nodes.get(*at))
            .copied()
            .collect();
        let local = |thing: Thing| -> Option<Hash> {
            let (at, number) = match thing {
                Thing::Ctor(id) => {
                    let ctor = signature.ctor(id)?;
                    let former = Thing::TypeCon(ctor.type_con);
                    (members.iter().position(|m| *m == former)?, ctor.number)
                }
                other => (members.iter().position(|m| *m == other)?, 0),
            };
            Some(
                Hasher::new("luminus kernel member")
                    .u64(at as u64)
                    .u32(number)
                    .finish_hash(),
            )
        };
        let kernel = &self.kernel;
        let mut hasher = Hasher::new("luminus kernel component");
        hasher.u64(members.len() as u64);
        for member in &members {
            let later: std::cell::RefCell<Vec<LevelId>> = std::cell::RefCell::new(Vec::new());
            let identify = |outside: Outside| match outside {
                Outside::Global(id) => {
                    local(Thing::Global(id)).or_else(|| kernel.of(Thing::Global(id)))
                }
                Outside::TypeCon(id) => {
                    local(Thing::TypeCon(id)).or_else(|| kernel.of(Thing::TypeCon(id)))
                }
                Outside::Ctor(id) => local(Thing::Ctor(id)).or_else(|| kernel.of(Thing::Ctor(id))),
                Outside::Level(id) if Some(id) == lowest => Some(lowest_identity()),
                Outside::Level(id) => match elab.levels.get(&id) {
                    Some(found) if id.index() < lus_term::ids::WRITTEN_BASE => Some(*found),
                    _ => {
                        let mut seen = later.borrow_mut();
                        let place = match seen.iter().position(|level| *level == id) {
                            Some(place) => place,
                            None => {
                                seen.push(id);
                                seen.len() - 1
                            }
                        };
                        Some(
                            Hasher::new("luminus kernel level")
                                .u64(place as u64)
                                .finish_hash(),
                        )
                    }
                },
                Outside::Decided(id) => table
                    .iter()
                    .position(|found| *found == id)
                    .map(equation_identity),
                Outside::Name(_) => None,
            };
            let Some(base) = elab.things.of(*member) else {
                return;
            };
            hasher.hash(&base);
            match *member {
                Thing::Global(id) => {
                    hasher.u8(0).hash(&info.global_hash(id));
                }
                Thing::TypeCon(id) => {
                    hasher.u8(1).hash(&info.type_con_hash(id));
                    for &ctor in signature.type_con(id).map_or(&[][..], |decl| &decl.ctors) {
                        hasher.hash(&info.ctor_hash(ctor));
                    }
                }
                Thing::Ctor(_) => {}
            }
            let mut export = Export::new(store, &text, &identified).with_identities(&identify);
            let Some(found) = roots_of(ctx, *member).hash(&mut export) else {
                return;
            };
            hasher.hash(&found);
            let mut lets: Vec<(u32, Hash)> = export
                .let_places()
                .into_iter()
                .map(|(id, place)| (place, info.let_hash(id)))
                .collect();
            lets.sort_unstable();
            let mut fixes: Vec<(u32, Hash)> = export
                .fix_places()
                .into_iter()
                .map(|(id, place)| (place, info.fix_hash(id)))
                .collect();
            fixes.sort_unstable();
            for (place, found) in lets.iter().chain(&fixes) {
                hasher.u32(*place).hash(found);
            }
            if export.unidentified() {
                return;
            }
        }
        let block = hasher.finish_hash();
        for (at, member) in members.iter().enumerate() {
            let identity = Hasher::new("luminus kernel identity")
                .hash(&block)
                .u64(at as u64)
                .finish_hash();
            self.kernel.set(*member, identity);
            if let Thing::TypeCon(id) = *member {
                for &ctor in signature.type_con(id).map_or(&[][..], |decl| &decl.ctors) {
                    let number = signature.ctor(ctor).map_or(0, |found| found.number);
                    let identity = Hasher::new("luminus kernel ctor")
                        .hash(&identity)
                        .u32(number)
                        .finish_hash();
                    self.kernel.set(Thing::Ctor(ctor), identity);
                }
            }
        }
    }

    /// How many globals have an identity.
    fn kernel_count(&self, globals: u32) -> usize {
        (0..globals)
            .filter(|at| self.kernel.of(Thing::Global(GlobalId::new(*at))).is_some())
            .count()
    }

    /// The thing of this run a kept verdict names by `kind` and `identity`.
    fn thing(&self, kind: u8, identity: &Hash) -> Option<u32> {
        match (kind, self.kernel.find(identity)?) {
            (GLOBAL, Thing::Global(id)) => Some(id.index()),
            (FORMER, Thing::TypeCon(id)) => Some(id.index()),
            (CTOR, Thing::Ctor(id)) => Some(id.index()),
            _ => None,
        }
    }

    fn thing_or_level(&self, elab: &Known, kind: u8, identity: &Hash) -> Option<u32> {
        if kind == LEVEL {
            return elab.level_of.get(identity).map(|id| id.index());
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
    let Some(elab) = ctx.cache().map(|state| &state.elab) else {
        return Vec::new();
    };
    verdicts.identify(ctx, info, elab, end);
    let tables = elab.tables(ctx);
    verdicts.identifying += clock.elapsed();
    let mut asked: Vec<(GlobalId, Hash)> = Vec::new();
    if let Some(tables) = tables {
        for id in globals {
            if let Some(identity) = verdicts.kernel.of(Thing::Global(*id)) {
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
            if !kept
                .read
                .iter()
                .all(|identity| verdicts.kernel.find(identity).is_some())
            {
                continue;
            }
            if !seen.insert(members.clone()) {
                continue;
            }
            let places: Option<Vec<(u8, u32)>> = kept
                .things
                .iter()
                .map(|(kind, identity)| {
                    Some((*kind, verdicts.thing_or_level(elab, *kind, identity)?))
                })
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
            .map(|id| verdicts.kernel.of(Thing::Global(*id)))
            .collect();
        let (Some(keys), Some(members)) = (keys, members) else {
            continue;
        };
        let Some(read) = read_identities(verdicts, &verdict.reads) else {
            continue;
        };
        let mut into = IntoThings {
            verdicts,
            elab: &state.elab,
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
            read,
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
                    let held = KeptVerdict::get(&mut lus_image::Reader::new(would)).ok();
                    let parts: Vec<&str> = match &held {
                        Some(held) => [
                            ("members", held.members == record.members),
                            ("things", held.things == record.things),
                            ("payload", held.payload == record.payload),
                            ("reads", held.read == record.read),
                        ]
                        .iter()
                        .filter(|(_, same)| !same)
                        .map(|(name, _)| *name)
                        .collect(),
                        None => vec!["bytes"],
                    };
                    cache.differ(format!(
                        "the verdict of {} differs from the one kept: {}",
                        names(ctx, &verdict.globals),
                        parts.join(", ")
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

/// The identity of each global and type former `reads` names, each once,
/// in order; `None` when one has none.
fn read_identities(verdicts: &Verdicts, reads: &read_set::Packed) -> Option<Vec<Hash>> {
    let mut found: Vec<Hash> = Vec::new();
    for read in reads.iter() {
        let thing = match read {
            Read::Decl(id) | Read::Body(id) | Read::HasBody(id) | Read::Derived(_, id) => {
                Thing::Global(id)
            }
            Read::TypeCon(id) => Thing::TypeCon(id),
            Read::Ctor(id) => Thing::Ctor(id),
            _ => continue,
        };
        let identity = verdicts.kernel.of(thing)?;
        if !found.contains(&identity) {
            found.push(identity);
        }
    }
    Some(found)
}

/// The roots of the terms of one global or type former.
#[derive(Default)]
struct Roots {
    terms: Vec<TermId>,
    telescopes: Vec<TelescopeId>,
    lists: Vec<lus_term::term::Range<TermId>>,
}

impl Roots {
    /// The hash of the roots, in order; `None` when one has none.
    fn hash(&self, export: &mut Export<'_>) -> Option<Hash> {
        let mut places: Vec<u32> = Vec::new();
        for term in &self.terms {
            places.push(export.term(*term).ok()?);
        }
        for telescope in &self.telescopes {
            places.push(export.telescope(*telescope).ok()?);
        }
        for list in &self.lists {
            places.push(export.list(*list).ok()?);
        }
        let mut hasher = Hasher::new("luminus kernel roots");
        hasher.u64(places.len() as u64);
        for place in places {
            hasher.hash(&export.hash_of(place)?);
        }
        Some(hasher.finish_hash())
    }
}

/// The roots of the terms of `node`: of a global its type, its body and
/// its cell; of a type former its telescopes and each constructor's fields
/// and indices.
fn roots_of(ctx: &Ctx<'_, '_>, node: Thing) -> Roots {
    let signature = ctx.cx().signature();
    let mut roots = Roots::default();
    match node {
        Thing::Global(id) => {
            if let Some(decl) = signature.global(id) {
                roots.terms.push(decl.ty);
                roots.terms.extend(decl.body_unnoted());
            }
            if let Some(cell) = signature.static_cell(id) {
                roots.terms.extend([cell.ty, cell.value]);
            }
        }
        Thing::TypeCon(id) => {
            if let Some(decl) = signature.type_con(id) {
                roots.telescopes.extend([decl.own_params, decl.own_indices]);
                for &ctor in &decl.ctors {
                    if let Some(found) = signature.ctor(ctor) {
                        roots.telescopes.push(found.own_fields);
                        roots.lists.push(found.own_result_indices);
                    }
                }
            }
        }
        Thing::Ctor(_) => {}
    }
    roots
}

/// What the terms of `node` name outside themselves.
fn names_of(ctx: &Ctx<'_, '_>, node: Thing) -> Vec<Outside> {
    let table = equations(ctx);
    let text = |name: Name| name_text(ctx, name);
    let identified = |id: DecidedId| table.contains(&id);
    let mut export = Export::new(ctx.cx().store(), &text, &identified).without_hashes();
    let roots = roots_of(ctx, node);
    for term in &roots.terms {
        let _ = export.term(*term);
    }
    for telescope in &roots.telescopes {
        let _ = export.telescope(*telescope);
    }
    for list in &roots.lists {
        let _ = export.list(*list);
    }
    export.outside_list().to_vec()
}

/// The strongly connected components of the graph whose node `at` has the
/// edges `edges[at]`, each sorted, callees first (Tarjan's, with a stack of
/// its own in place of recursion).
fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let count = edges.len();
    let mut index = vec![usize::MAX; count];
    let mut low = vec![0; count];
    let mut on_stack = vec![false; count];
    let mut stack: Vec<usize> = Vec::new();
    let mut found: Vec<Vec<usize>> = Vec::new();
    let mut next = 0;
    for root in 0..count {
        if index[root] != usize::MAX {
            continue;
        }
        let mut work: Vec<(usize, usize)> = vec![(root, 0)];
        while let Some(top) = work.last_mut() {
            let (node, edge) = *top;
            if edge == 0 && index[node] == usize::MAX {
                index[node] = next;
                low[node] = next;
                next += 1;
                stack.push(node);
                on_stack[node] = true;
            }
            if let Some(&to) = edges[node].get(edge) {
                top.1 += 1;
                if index[to] == usize::MAX {
                    work.push((to, 0));
                } else if on_stack[to] {
                    low[node] = low[node].min(index[to]);
                }
                continue;
            }
            work.pop();
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == index[node] {
                let mut component = Vec::new();
                while let Some(member) = stack.pop() {
                    on_stack[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                component.sort_unstable();
                found.push(component);
            }
        }
    }
    found
}
