//! The identities of the things of a run (`docs/compiler.md` 3.10), as the
//! cache's records name them: those a later block's elaboration reads, and
//! those the kernel reads (`lus_term::identity`).
//!
//! Globals and type formers not hashed yet are hashed by strongly connected
//! components of what they name, so a cycle through a forward declaration
//! is one unit. A global declared ahead and not given its body waits: what
//! names it has no identity until its body comes.

use lus_image::hash::{Hash, Hasher};
use lus_term::check::CheckInfo;
use lus_term::identity::{self, Block, Identities, Thing};
use lus_term::ids::{DecidedId, GlobalId, IdMap, LevelId, Name, TypeConId};
use lus_term::read_set;
use lus_term::signature::GlobalKind;
use lus_term::store::portable::{Export, Outside};

use crate::ctx::Ctx;
use crate::session::ModuleId;

/// A global or a type former, as the components of identities number them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) enum Node {
    Global(u32),
    Former(u32),
}

/// The identities a run gave its things, of one kind: for elaboration or
/// for the kernel.
#[derive(Default)]
pub(crate) struct Known {
    /// The identity of each global, type former and constructor identified.
    pub(crate) things: Identities,
    /// The identity of each level of an identified block, and the level of
    /// each such identity.
    pub(crate) levels: IdMap<LevelId, Hash>,
    #[allow(clippy::disallowed_types)]
    pub(crate) level_of: std::collections::HashMap<Hash, LevelId>,
    /// The globals and type formers below these counts were hashed, with an
    /// identity or with none, but for those of `waiting`.
    done: (u32, u32),
    /// The globals declared ahead whose body has not come yet.
    waiting: Vec<GlobalId>,
    /// When kept: the globals and type formers each one names, to tell a
    /// read outside what an identity holds.
    pub(crate) names: Option<IdMap<Node, Vec<Node>>>,
    /// The levels each node not hashed yet names, in the order its terms
    /// first name them.
    node_levels: IdMap<Node, Vec<LevelId>>,
}

/// The text of a name of the run.
pub(crate) fn name_text(ctx: &Ctx<'_, '_>, name: Name) -> String {
    ctx.text_of(name)
}

/// The name of a module, by its number in the run.
pub(crate) fn module_name(ctx: &Ctx<'_, '_>, module: u32) -> Option<String> {
    Some(ctx.session().name_of(ModuleId::new(module)).to_string())
}

/// The decided holes the table of the library holds by their ids, each with
/// its place in the table.
pub(crate) fn equations(ctx: &Ctx<'_, '_>) -> Vec<DecidedId> {
    super::equations(ctx)
        .into_iter()
        .filter_map(|(_, found)| found)
        .collect()
}

/// The identity of a decided hole of the table of the library: its place.
pub(crate) fn equation_identity(at: usize) -> Hash {
    Hasher::new("luminus identity equation")
        .u64(at as u64)
        .finish_hash()
}

/// The identity of the lowest level.
pub(crate) fn lowest_identity() -> Hash {
    Hasher::new("luminus identity lowest level").finish_hash()
}

impl Known {
    /// Keeps what each node hashed from now on names, to tell a read
    /// outside what an identity holds.
    pub(crate) fn keeping_names(mut self) -> Known {
        self.names = Some(IdMap::default());
        self
    }

    /// Gives an identity to every global below `globals` and every type
    /// former of the signature not hashed yet, component by component: the
    /// identity the kernel reads with `info`, the one elaboration reads
    /// without. What names a thing with no identity gets none either, and a
    /// global declared ahead with no body yet waits.
    ///
    /// # Cost
    ///
    /// Two walks of the nodes the new globals and formers reach: one for
    /// what each names, one for the hashes.
    pub(crate) fn identify(&mut self, ctx: &Ctx<'_, '_>, info: Option<&CheckInfo>, globals: u32) {
        let paused = read_set::pause();
        self.identify_unnoted(ctx, info, globals);
        read_set::resume(paused);
    }

    fn identify_unnoted(&mut self, ctx: &Ctx<'_, '_>, info: Option<&CheckInfo>, globals: u32) {
        let store = ctx.cx().store();
        let signature = ctx.cx().signature();
        let formers = signature.type_con_count();
        let (from_global, from_former) = self.done;
        let waiting = std::mem::take(&mut self.waiting);
        if globals <= from_global && formers <= from_former && waiting.is_empty() {
            return;
        }
        let mut new: Vec<GlobalId> = waiting;
        new.extend((from_global..globals).map(GlobalId::new));
        // A definition declared ahead whose body has not come waits for it.
        let (ready, waits): (Vec<GlobalId>, Vec<GlobalId>) = new.into_iter().partition(|id| {
            signature
                .global(*id)
                .is_none_or(|decl| decl.kind != GlobalKind::Def || decl.body_unnoted().is_some())
        });
        self.waiting = waits;
        let mut nodes: Vec<Node> = ready.iter().map(|id| Node::Global(id.index())).collect();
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
            if let Some(names) = &mut self.names {
                names.insert(*node, named.clone());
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
        info: Option<&CheckInfo>,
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
            info,
        };
        let Ok(Some(found)) = identity::block(store, signature, &block, &self.things) else {
            if ctx.cache().is_some_and(|state| state.cache.debug) {
                let why = self.why_unidentified(ctx, &globals, &formers, &levels, table);
                eprintln!("cache: no identity for {}: {why}", names(ctx, &globals));
            }
            return;
        };
        for (id, hash) in globals.iter().zip(&found.globals) {
            self.things.set(Thing::Global(*id), *hash);
        }
        for (id, hash) in formers.iter().zip(&found.type_cons) {
            self.things.set(Thing::TypeCon(*id), *hash);
        }
        for (id, hash) in &found.ctors {
            self.things.set(Thing::Ctor(*id), *hash);
        }
        for (at, id) in levels.iter().enumerate() {
            let hash = Hasher::new("luminus identity level")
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
                    !globals.contains(&id) && self.things.of(Thing::Global(id)).is_none()
                }
                Outside::TypeCon(id) => {
                    !formers.contains(&id) && self.things.of(Thing::TypeCon(id)).is_none()
                }
                Outside::Ctor(id) => {
                    self.things.of(Thing::Ctor(id)).is_none()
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
                && self.things.of(Thing::Global(global)).is_none()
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
}

/// The strongly connected components of the graph `edges`, each a list of
/// places, those a component names before it: Tarjan's algorithm, with an
/// explicit stack.
///
/// # Cost
///
/// Linear in the nodes and the edges.
pub(crate) fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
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

/// The names of `globals`, to say.
pub(crate) fn names(ctx: &Ctx<'_, '_>, globals: &[GlobalId]) -> String {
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
