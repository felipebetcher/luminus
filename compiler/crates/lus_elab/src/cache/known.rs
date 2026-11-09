//! The identities of the things of a run (`docs/compiler.md` 3.10), as the
//! cache's records name them: those a later block's elaboration reads, and
//! those the kernel reads (`lus_term::identity`).
//!
//! What a block made is hashed as one unit when the block ends. A global
//! declared ahead and not given its body waits: what names it has no
//! identity, and the global joins the block that gives its body.

use lus_image::hash::{Hash, Hasher};
use lus_term::identity::{self, Block, Identities, Thing};
use lus_term::ids::{DecidedId, GlobalId, IdMap, LevelId, Name, TermId, TypeConId};
use lus_term::read_set;
use lus_term::signature::GlobalKind;
use lus_term::store::portable::{Export, Outside};

use crate::ctx::Ctx;
use crate::session::ModuleId;

/// A global or a type former, as the components of identities number them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Node {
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
    /// identity or with none; those of `waiting` by their declaration.
    done: (u32, u32),
    /// The globals declared ahead whose body has not come yet: each is
    /// hashed again when it comes.
    waiting: Vec<GlobalId>,
    /// The hash of each node a block hashed that names nothing of its block,
    /// which every later block reuses.
    memo: std::cell::RefCell<lus_term::store::portable::NodeHashes>,
    /// The hash of the tables last made with every thing they name
    /// identified, with what it was made of: the version of the table of
    /// builtins and how many cells, devices and actions there were. An
    /// identity once given does not change, so that hash stands while those
    /// do.
    tables: std::cell::Cell<Option<(TablesOf, Hash)>>,
}

/// What the tables of the signature are made of, as [`Known`] counts them.
type TablesOf = (u32, usize, usize, bool);

/// The text of a name of the run as an identity counts it. A name the
/// checker makes, with `#`, counts only up to the `#`: its number is the
/// run's, and no program writes it (`docs/compiler.md` 3.10).
pub(crate) fn name_text(ctx: &Ctx<'_, '_>, name: Name) -> String {
    let mut text = ctx.text_of(name);
    if let Some(at) = text.find('#') {
        text.truncate(at + 1);
    }
    text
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
    pub(crate) fn identify(&mut self, ctx: &Ctx<'_, '_>, globals: u32) {
        let paused = read_set::pause();
        self.identify_unnoted(ctx, globals);
        read_set::resume(paused);
    }

    fn identify_unnoted(&mut self, ctx: &Ctx<'_, '_>, globals: u32) {
        let signature = ctx.cx().signature();
        let formers = signature.type_con_count();
        let (from_global, from_former) = self.done;
        let waiting = std::mem::take(&mut self.waiting);
        if globals <= from_global && formers <= from_former && waiting.is_empty() {
            return;
        }
        // A definition declared ahead is known by its declaration until its
        // body comes, which is all a block before its body reads of it, and
        // is known again with its body in the block that gives it.
        let has_body = |id: &GlobalId| {
            signature
                .global(*id)
                .is_none_or(|decl| decl.kind != GlobalKind::Def || decl.body_unnoted().is_some())
        };
        let (came, still): (Vec<GlobalId>, Vec<GlobalId>) = waiting.into_iter().partition(has_body);
        let mut ready = came;
        let mut waits = still;
        for id in (from_global..globals).map(GlobalId::new) {
            if !has_body(&id) {
                waits.push(id);
            }
            ready.push(id);
        }
        self.waiting = waits;
        let mut nodes: Vec<Node> = ready.iter().map(|id| Node::Global(id.index())).collect();
        nodes.extend((from_former..formers).map(Node::Former));
        let table = equations(ctx);
        // What is new is one block: a statement, or the cycle a definition
        // given late closes with it.
        let component: Vec<usize> = (0..nodes.len()).collect();
        if !nodes.is_empty() {
            self.identify_component(ctx, &nodes, &component, &table);
        }
        self.done = (globals.max(from_global), formers.max(from_former));
    }

    /// Hashes one component, whose members are the places `component` of
    /// `nodes`.
    fn identify_component(
        &mut self,
        ctx: &Ctx<'_, '_>,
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
            format!("{module}.{}", ctx.text_of(name))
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
        let known_levels = &self.levels;
        // Any other level the block's terms name, of no block before, counts
        // by where the walk first names it, after those above.
        let later: std::cell::RefCell<Vec<LevelId>> = std::cell::RefCell::new(Vec::new());
        let level = |id: LevelId| {
            if Some(id) == lowest {
                return Some(lowest_identity());
            }
            if id.index() < lus_term::ids::WRITTEN_BASE
                && let Some(found) = known_levels.get(&id)
            {
                return Some(*found);
            }
            let mut seen = later.borrow_mut();
            let at = match seen.iter().position(|level| *level == id) {
                Some(at) => at,
                None => {
                    seen.push(id);
                    seen.len() - 1
                }
            };
            Some(
                Hasher::new("luminus identity later level")
                    .u64(at as u64)
                    .finish_hash(),
            )
        };
        let level_local = |id: LevelId| {
            Some(id) != lowest
                && (id.index() >= lus_term::ids::WRITTEN_BASE || !known_levels.contains_key(&id))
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
            level_local: &level_local,
            memo: Some(&self.memo),
        };
        let Ok(Some(found)) = identity::block(store, signature, &block, &self.things) else {
            if ctx.cache().is_some_and(|state| state.cache.debug) {
                let why = self.why_unidentified(ctx, &globals, &formers, &levels, table);
                eprintln!("cache: no identity for {}: {why}", names(ctx, &globals));
            }
            return;
        };
        for (id, hash) in globals.iter().zip(&found.globals) {
            let thing = Thing::Global(*id);
            match self.things.of(thing) {
                Some(_) => self.things.replace(thing, *hash),
                None => self.things.set(thing, *hash),
            };
        }
        for (id, hash) in formers.iter().zip(&found.type_cons) {
            self.things.set(Thing::TypeCon(*id), *hash);
        }
        for (id, hash) in &found.ctors {
            self.things.set(Thing::Ctor(*id), *hash);
        }
        let levels: Vec<LevelId> = levels.into_iter().chain(later.into_inner()).collect();
        for (at, id) in levels.iter().enumerate() {
            let hash = Hasher::new("luminus identity level")
                .hash(&found.block)
                .u64(at as u64)
                .finish_hash();
            // A level named in the table of one statement is an index of
            // that table, not a level of the run: the same number in another
            // block is another level, so it is never known by its id.
            if id.index() < lus_term::ids::WRITTEN_BASE
                && !self.levels.contains_key(id)
                && !self.level_of.contains_key(&hash)
            {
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

    /// The hash of the tables of the signature as a block or the kernel reads them now:
    /// the names of the table of builtins, the equations, the first thread
    /// and the some-type, the cells of static memory, the devices and
    /// whether the program declares an action, each thing by its identity.
    /// `None` when one has none.
    pub(crate) fn tables(&self, ctx: &Ctx<'_, '_>) -> Option<Hash> {
        let paused = read_set::pause();
        let signature = ctx.cx().signature();
        let version = (
            signature.builtins().version(),
            signature.statics().count(),
            signature.devices().count(),
            signature.has_actions(),
        );
        let found = match self.tables.get() {
            Some((made, hash)) if made == version => Some(hash),
            _ => {
                let found = self.tables_unnoted(ctx);
                if let Some(hash) = found {
                    self.tables.set(Some((version, hash)));
                }
                found
            }
        };
        read_set::resume(paused);
        found
    }

    fn tables_unnoted(&self, ctx: &Ctx<'_, '_>) -> Option<Hash> {
        let store = ctx.cx().store();
        let signature = ctx.cx().signature();
        let builtins = signature.builtins();
        let global = |id: GlobalId| self.things.of(Thing::Global(id));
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
                    hasher.u8(2).hash(&self.things.of(Thing::TypeCon(id))?);
                }
                Some(lus_term::library::Found::Ctor(id)) => {
                    hasher.u8(3).hash(&self.things.of(Thing::Ctor(id))?);
                }
            }
        }
        let table = equations(ctx);
        let text = |name: Name| name_text(ctx, name);
        let identified = |_: DecidedId| false;
        let own_levels: std::cell::RefCell<Vec<LevelId>> = std::cell::RefCell::new(Vec::new());
        let identify = |outside: Outside| match outside {
            Outside::Global(id) => self.things.of(Thing::Global(id)),
            Outside::TypeCon(id) => self.things.of(Thing::TypeCon(id)),
            Outside::Ctor(id) => self.things.of(Thing::Ctor(id)),
            // A level of no block, as one an equation's goal names, counts
            // by where the tables first name it.
            Outside::Level(id) => {
                if Some(id) == ctx.levels().lowest() {
                    Some(lowest_identity())
                } else if let Some(found) = self.levels.get(&id) {
                    Some(*found)
                } else {
                    let mut seen = own_levels.borrow_mut();
                    let at = match seen.iter().position(|level| *level == id) {
                        Some(at) => at,
                        None => {
                            seen.push(id);
                            seen.len() - 1
                        }
                    };
                    Some(
                        Hasher::new("luminus identity table level")
                            .u64(at as u64)
                            .finish_hash(),
                    )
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
