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
use lus_term::identity::{self, Block, Identities, Thing};
use lus_term::ids::{
    CtorId, DecidedId, FixId, GlobalId, IdMap, LetId, LevelId, MatchId, Name, Relocate,
    TelescopeId, TermId, TypeConId,
};
use lus_term::read_set::{self, Read};
use lus_term::store::portable::{Export, Outside};

use crate::ctx::Ctx;
use crate::session::ModuleId;

/// A global or a type former, as the components of identities number them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Node {
    Global(u32),
    Former(u32),
}

/// What the run knows of the identities the kernel reads, and of the
/// verdicts it was offered and found.
#[derive(Default)]
pub(crate) struct Verdicts {
    /// The identity of each global, type former and constructor identified.
    kernel: Identities,
    /// The identity of each level of the context of an identified block,
    /// and the level of each such identity.
    levels: IdMap<LevelId, Hash>,
    #[allow(clippy::disallowed_types)]
    level_of: std::collections::HashMap<Hash, LevelId>,
    /// The globals and type formers below these counts were hashed, with an
    /// identity or with none.
    done: (u32, u32),
    /// The key of the verdict of each global sent to the kernel.
    keys: IdMap<GlobalId, Hash>,
    /// Under `verify`: what a verdict found under each key holds, to compare
    /// with what the run keeps.
    would: Vec<(Hash, Vec<u8>)>,
    /// Under `verify`: the globals and type formers each one names, to tell
    /// a read of the kernel the key does not hold.
    names: IdMap<Node, Vec<Node>>,
    /// The levels each node not hashed yet names, in the order its terms
    /// first name them.
    node_levels: IdMap<Node, Vec<LevelId>>,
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

/// The text of a name of the run.
fn name_text(ctx: &Ctx<'_, '_>, name: Name) -> String {
    ctx.text_of(name)
}

/// The name of a module, by its number in the run.
fn module_name(ctx: &Ctx<'_, '_>, module: u32) -> Option<String> {
    Some(ctx.session().name_of(ModuleId::new(module)).to_string())
}

/// The decided holes the table of the library holds by their ids, each with
/// its place in the table.
fn equations(ctx: &Ctx<'_, '_>) -> Vec<DecidedId> {
    super::equations(ctx)
        .into_iter()
        .filter_map(|(_, found)| found)
        .collect()
}

/// The identity of a decided hole of the table of the library: its place.
fn equation_identity(at: usize) -> Hash {
    Hasher::new("luminus verdict equation")
        .u64(at as u64)
        .finish_hash()
}

/// The identity of the lowest level.
fn lowest_identity() -> Hash {
    Hasher::new("luminus verdict lowest level").finish_hash()
}

impl Verdicts {
    /// Gives an identity to every global below `globals` and every type
    /// former of the signature not hashed yet, component by component.
    /// What names a thing with no identity gets none either.
    ///
    /// # Cost
    ///
    /// Two walks of the nodes the new globals and formers reach: one for
    /// what each names, one for the hashes.
    fn identify(&mut self, ctx: &Ctx<'_, '_>, info: &CheckInfo, globals: u32, verify: bool) {
        let paused = read_set::pause();
        self.identify_unnoted(ctx, info, globals, verify);
        read_set::resume(paused);
    }

    fn identify_unnoted(
        &mut self,
        ctx: &Ctx<'_, '_>,
        info: &CheckInfo,
        globals: u32,
        verify: bool,
    ) {
        let store = ctx.cx().store();
        let signature = ctx.cx().signature();
        let formers = signature.type_con_count();
        let (from_global, from_former) = self.done;
        if globals <= from_global && formers <= from_former {
            return;
        }
        let mut nodes: Vec<Node> = (from_global..globals).map(Node::Global).collect();
        nodes.extend((from_former..formers).map(Node::Former));
        let place: IdMap<Node, usize> = nodes
            .iter()
            .enumerate()
            .map(|(at, node)| (*node, at))
            .collect();
        let text = |name: Name| name_text(ctx, name);
        let table = equations(ctx);
        let identified = |id: DecidedId| table.contains(&id);
        // What each new node names among the new nodes.
        let mut edges: Vec<Vec<usize>> = Vec::with_capacity(nodes.len());
        for node in &nodes {
            let mut export = Export::new(store, &text, &identified).without_hashes();
            let mut extra = Vec::new();
            match *node {
                Node::Global(at) => {
                    let id = GlobalId::new(at);
                    if let Some(decl) = signature.global(id) {
                        let _ = export.term(decl.ty);
                        if let Some(body) = decl.body_unnoted() {
                            let _ = export.term(body);
                        }
                    }
                }
                Node::Former(at) => {
                    let id = TypeConId::new(at);
                    if let Some(decl) = signature.type_con(id) {
                        let _ = export.telescope(decl.own_params);
                        let _ = export.telescope(decl.own_indices);
                        for ctor in &decl.ctors {
                            if let Some(ctor) = signature.ctor(*ctor) {
                                let _ = export.telescope(ctor.own_fields);
                                let _ = export.list(ctor.own_result_indices);
                            }
                        }
                    }
                    if let Some(global) = signature.former_global(id) {
                        extra.push(Node::Global(global.index()));
                    }
                }
            }
            let mut named: Vec<Node> = extra;
            let mut levels = Vec::new();
            for outside in export.outside_list() {
                match *outside {
                    Outside::Level(id) => levels.push(id),
                    Outside::Global(id) => named.push(Node::Global(id.index())),
                    Outside::TypeCon(id) => named.push(Node::Former(id.index())),
                    Outside::Ctor(id) => {
                        if let Some(ctor) = signature.ctor(id) {
                            named.push(Node::Former(ctor.type_con.index()));
                        }
                    }
                    _ => {}
                }
            }
            named.sort_unstable();
            named.dedup();
            self.node_levels.insert(*node, levels);
            if verify {
                self.names.insert(*node, named.clone());
            }
            edges.push(
                named
                    .iter()
                    .filter_map(|named| place.get(named).copied())
                    .collect(),
            );
        }
        for component in components(&edges) {
            self.identify_component(ctx, info, &nodes, &component, &table);
        }
        self.node_levels.clear();
        self.done = (globals.max(from_global), formers.max(from_former));
    }

    /// Hashes one component, whose members are the places `component` of
    /// `nodes`.
    fn identify_component(
        &mut self,
        ctx: &Ctx<'_, '_>,
        info: &CheckInfo,
        nodes: &[Node],
        component: &[usize],
        table: &[DecidedId],
    ) {
        let store = ctx.cx().store();
        let signature = ctx.cx().signature();
        let mut globals = Vec::new();
        let mut formers = Vec::new();
        for &at in component {
            match nodes.get(at) {
                Some(Node::Global(id)) => globals.push(GlobalId::new(*id)),
                Some(Node::Former(id)) => formers.push(TypeConId::new(*id)),
                None => {}
            }
        }
        globals.sort_unstable();
        formers.sort_unstable();
        let qualified = |module: Option<u32>, name: Name| {
            let module = module
                .and_then(|module| module_name(ctx, module))
                .unwrap_or_default();
            format!("{module}.{}", name_text(ctx, name))
        };
        let global_names: Vec<String> = globals
            .iter()
            .map(|id| {
                let module = signature.marks_of(*id).and_then(|marks| marks.module);
                let name = signature.global(*id).map_or(Name(0), |decl| decl.name);
                qualified(module, name)
            })
            .collect();
        let former_names: Vec<String> = formers
            .iter()
            .map(|id| {
                let module = signature
                    .former_global(*id)
                    .and_then(|global| signature.marks_of(global))
                    .and_then(|marks| marks.module);
                let name = signature.type_con(*id).map_or(Name(0), |decl| decl.name);
                qualified(module, name)
            })
            .collect();
        // The levels of the contexts of the members, each once, in order;
        // then each other level the members name that no block before holds
        // and that is not the lowest, by where it is first named: a level of
        // a former, an end of an edge of a context, a level of a term. The
        // levels design leaves none of these (`lang.md` 1.4).
        let lowest = ctx.levels().lowest();
        let mut levels: Vec<LevelId> = Vec::new();
        let contexts: Vec<&lus_term::level::LevelContext> = globals
            .iter()
            .filter_map(|id| signature.level_context(*id))
            .chain(
                formers
                    .iter()
                    .filter_map(|id| signature.former_context(*id)),
            )
            .collect();
        let add = |level: LevelId, levels: &mut Vec<LevelId>| {
            if Some(level) != lowest
                && !self.levels.contains_key(&level)
                && !levels.contains(&level)
            {
                levels.push(level);
            }
        };
        for context in &contexts {
            for level in context.levels.iter().chain(&context.inner) {
                add(*level, &mut levels);
            }
        }
        for id in &formers {
            if let Some(decl) = signature.type_con(*id) {
                add(decl.own_level, &mut levels);
            }
        }
        for context in &contexts {
            let ends = context
                .edges
                .iter()
                .chain(&context.within)
                .flat_map(|(from, to, _)| [*from, *to])
                .chain(context.mark)
                .chain(
                    context
                        .aliases
                        .iter()
                        .flat_map(|(path, inner)| path.iter().copied().chain([*inner])),
                );
            for level in ends {
                add(level, &mut levels);
            }
        }
        for &at in component {
            let Some(named) = nodes.get(at).and_then(|node| self.node_levels.get(node)) else {
                continue;
            };
            for level in named {
                add(*level, &mut levels);
            }
        }
        let known_levels = &self.levels;
        let level = |id: LevelId| {
            if Some(id) == lowest {
                return Some(lowest_identity());
            }
            known_levels.get(&id).copied()
        };
        let text = |name: Name| name_text(ctx, name);
        let module = |at: u32| module_name(ctx, at);
        let identified = |id: DecidedId| table.contains(&id);
        let decided = |id: DecidedId| {
            table
                .iter()
                .position(|found| *found == id)
                .map(equation_identity)
        };
        let derived = |_: GlobalId| None;
        let block = Block {
            globals: &globals,
            global_names: &global_names,
            type_cons: &formers,
            type_con_names: &former_names,
            levels: &levels,
            name_text: &text,
            module_name: &module,
            level: &level,
            identified: &identified,
            decided: &decided,
            derived: &derived,
            info: Some(info),
        };
        let Ok(Some(found)) = identity::block(store, signature, &block, &self.kernel) else {
            if ctx.cache().is_some_and(|state| state.cache.debug) {
                let why = self.why_unidentified(ctx, &globals, &formers, &levels, table);
                eprintln!("cache: no identity for {}: {why}", names(ctx, &globals));
            }
            return;
        };
        for (id, hash) in globals.iter().zip(&found.globals) {
            self.kernel.set(Thing::Global(*id), *hash);
        }
        for (id, hash) in formers.iter().zip(&found.type_cons) {
            self.kernel.set(Thing::TypeCon(*id), *hash);
        }
        for (id, hash) in &found.ctors {
            self.kernel.set(Thing::Ctor(*id), *hash);
        }
        for (at, id) in levels.iter().enumerate() {
            let hash = Hasher::new("luminus verdict level")
                .hash(&found.block)
                .u64(at as u64)
                .finish_hash();
            if !self.levels.contains_key(id) && !self.level_of.contains_key(&hash) {
                self.levels.insert(*id, hash);
                self.level_of.insert(hash, *id);
            }
        }
    }

    /// What a component with no identity names that has none, to say.
    fn why_unidentified(
        &self,
        ctx: &Ctx<'_, '_>,
        globals: &[GlobalId],
        formers: &[TypeConId],
        levels: &[LevelId],
        table: &[DecidedId],
    ) -> String {
        let store = ctx.cx().store();
        let signature = ctx.cx().signature();
        let text = |name: Name| name_text(ctx, name);
        let identified = |id: DecidedId| table.contains(&id);
        let mut export = Export::new(store, &text, &identified).without_hashes();
        for id in globals {
            if let Some(decl) = signature.global(*id) {
                let _ = export.term(decl.ty);
                if let Some(body) = decl.body_unnoted() {
                    let _ = export.term(body);
                }
            }
        }
        for id in formers {
            if let Some(decl) = signature.type_con(*id) {
                let _ = export.telescope(decl.own_params);
                let _ = export.telescope(decl.own_indices);
            }
        }
        let lowest = ctx.levels().lowest();
        let mut missing = Vec::new();
        for outside in export.outside_list() {
            let lacks = match *outside {
                Outside::Global(id) => {
                    !globals.contains(&id) && self.kernel.of(Thing::Global(id)).is_none()
                }
                Outside::TypeCon(id) => {
                    !formers.contains(&id) && self.kernel.of(Thing::TypeCon(id)).is_none()
                }
                Outside::Ctor(id) => {
                    self.kernel.of(Thing::Ctor(id)).is_none()
                        && signature
                            .ctor(id)
                            .is_none_or(|ctor| !formers.contains(&ctor.type_con))
                }
                Outside::Level(id) => {
                    !levels.contains(&id) && Some(id) != lowest && !self.levels.contains_key(&id)
                }
                Outside::Decided(_) | Outside::Name(_) => false,
            };
            if lacks {
                missing.push(format!("{outside:?}"));
            }
        }
        let contexts = globals
            .iter()
            .filter_map(|id| signature.level_context(*id))
            .chain(
                formers
                    .iter()
                    .filter_map(|id| signature.former_context(*id)),
            );
        for context in contexts {
            let named = context
                .edges
                .iter()
                .chain(&context.within)
                .flat_map(|(from, to, _)| [*from, *to])
                .chain(
                    context
                        .aliases
                        .iter()
                        .flat_map(|(path, inner)| path.iter().copied().chain([*inner])),
                );
            for id in named {
                if !levels.contains(&id) && Some(id) != lowest && !self.levels.contains_key(&id) {
                    missing.push(format!("context level {id:?}"));
                }
            }
        }
        for id in formers {
            if let Some(global) = signature.former_global(*id)
                && !globals.contains(&global)
                && self.kernel.of(Thing::Global(global)).is_none()
            {
                missing.push(format!("the global {global:?} of the former {id:?}"));
            }
        }
        if missing.is_empty() {
            "a set of the table of identities failed".to_owned()
        } else {
            missing.truncate(6);
            missing.join(", ")
        }
    }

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
        let global = |id: GlobalId| self.kernel.of(Thing::Global(id));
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
                    hasher.u8(2).hash(&self.kernel.of(Thing::TypeCon(id))?);
                }
                Some(lus_term::library::Found::Ctor(id)) => {
                    hasher.u8(3).hash(&self.kernel.of(Thing::Ctor(id))?);
                }
            }
        }
        let table = equations(ctx);
        let text = |name: Name| name_text(ctx, name);
        let identified = |_: DecidedId| false;
        let identify = |outside: Outside| match outside {
            Outside::Global(id) => self.kernel.of(Thing::Global(id)),
            Outside::TypeCon(id) => self.kernel.of(Thing::TypeCon(id)),
            Outside::Ctor(id) => self.kernel.of(Thing::Ctor(id)),
            Outside::Level(id) => {
                if Some(id) == ctx.levels().lowest() {
                    Some(lowest_identity())
                } else {
                    self.levels.get(&id).copied()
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

/// The strongly connected components of the graph `edges`, each a list of
/// places, those a component names before it: Tarjan's algorithm, with an
/// explicit stack.
///
/// # Cost
///
/// Linear in the nodes and the edges.
fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const NONE: usize = usize::MAX;
    let count = edges.len();
    let mut index = vec![NONE; count];
    let mut low = vec![0usize; count];
    let mut on_stack = vec![false; count];
    let mut stack: Vec<usize> = Vec::new();
    let mut found: Vec<Vec<usize>> = Vec::new();
    let mut next = 0usize;
    for root in 0..count {
        if index[root] != NONE {
            continue;
        }
        // Each frame: a node and the place of its next edge.
        let mut frames: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (node, ref mut at)) = frames.last_mut() {
            if let Some(&child) = edges[node].get(*at) {
                *at += 1;
                if index[child] == NONE {
                    index[child] = next;
                    low[child] = next;
                    next += 1;
                    stack.push(child);
                    on_stack[child] = true;
                    frames.push((child, 0));
                } else if on_stack[child] {
                    low[node] = low[node].min(index[child]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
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
                found.push(component);
            }
        }
    }
    found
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
        let identity = self.verdicts.levels.get(&id).copied();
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
    fn kernel_count(&self) -> usize {
        (0..self.done.0)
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

    fn thing_or_level(&self, kind: u8, identity: &Hash) -> Option<u32> {
        if kind == LEVEL {
            return self.level_of.get(identity).map(|id| id.index());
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
    verdicts.identify(ctx, info, end, verify);
    let tables = verdicts.tables(ctx);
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
            .map(|id| verdicts.kernel.of(Thing::Global(*id)))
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
    if let Some(state) = ctx.cache_mut() {
        let verdicts = &mut state.verdicts;
        verdicts.kept += kept;
        if state.cache.say {
            eprintln!(
                "lus: cache: verdicts: {} offered, {} kept, {} globals identified in {:?}",
                verdicts.offered,
                verdicts.kept,
                verdicts.kernel_count(),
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
        if let Some(named) = verdicts.names.get(&node) {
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

/// The names of `globals`, to say.
fn names(ctx: &Ctx<'_, '_>, globals: &[GlobalId]) -> String {
    let signature = ctx.cx().signature();
    let paused = read_set::pause();
    let found: Vec<String> = globals
        .iter()
        .map(|id| {
            signature
                .global(*id)
                .map_or_else(|| format!("{id:?}"), |decl| ctx.text_of(decl.name))
        })
        .collect();
    read_set::resume(paused);
    found.join(", ")
}

#[cfg(test)]
mod tests {
    use super::components;

    #[test]
    fn components_come_after_what_they_name() {
        // 0 -> 1 -> 2 -> 1, 3 alone, 4 -> 0.
        let edges = vec![vec![1], vec![2], vec![1], vec![], vec![0]];
        let found: Vec<Vec<usize>> = components(&edges)
            .into_iter()
            .map(|mut component| {
                component.sort_unstable();
                component
            })
            .collect();
        assert_eq!(found, vec![vec![1, 2], vec![0], vec![3], vec![4]]);
    }
}
