//! What the run answers to each read a record checks: the hash of what a
//! read finds now, and the things that names, as entities.
//!
//! A value is the shape of the terms read (`Export`, which hashes a term by
//! what it is and by the place of each thing it names outside), with the
//! flags and the small data around them. The things named outside come out
//! as entities, in the order the shape names them, for the binding to bind
//! or check. Reading a value notes no read: the record checks what was read,
//! it does not read again.

use lus_core::check::closed::Table;
use lus_core::ids::{CtorId, GlobalId, LevelId, Name, TypeConId};
use lus_core::library::{Found, Known};
use lus_core::read_set;
use lus_core::signature::Visible;
use lus_core::store::portable::{Export, Outside};
use lus_image::hash::{Hash, Hasher};

use super::slots::{Answers, Entity, Of, Value};
use super::{Kind, State};
use crate::ctx::Ctx;
use crate::lookup::Head;
use crate::session::ModuleId;

/// The run's answers, for the statement being elaborated.
pub(crate) struct Run<'c, 's, 'r> {
    pub(crate) ctx: &'c Ctx<'s, 'r>,
    /// The table of what may not end, where a read of it may be checked.
    pub(crate) closed: Option<&'c mut Table>,
    pub(crate) state: &'c State,
    /// The tables of the passes, where a read of them may be checked.
    pub(crate) info: Option<&'c lus_core::check::CheckInfo>,
    /// What the tables held when a module went to the kernel, for a read
    /// the kernel made of them there; `None` reads them as they are now.
    pub(crate) sent: Option<&'c Sent>,
}

/// What the tables a read may name held when a module went to the kernel:
/// the table of builtins, the module, and the tables of the signature. The
/// kernel reads them as they were then, and a verdict of the module is
/// kept with what it read, though the run goes on to change them.
#[derive(Clone)]
pub(crate) struct Sent {
    /// The globals of the module, from the first to past the last.
    pub(crate) globals: (u32, u32),
    builtins: lus_core::signature::Builtins,
    module: ModuleId,
    statics: Vec<GlobalId>,
    devices: Vec<(GlobalId, GlobalId)>,
    actions: bool,
}

impl Sent {
    /// What the tables hold now, for the module of the globals `globals`.
    pub(crate) fn now(ctx: &Ctx<'_, '_>, globals: (u32, u32)) -> Sent {
        let was = read_set::pause();
        let signature = ctx.cx().signature();
        let sent = Sent {
            globals,
            builtins: *signature.builtins(),
            module: ctx.module(),
            statics: signature.statics().map(|(id, _)| id).collect(),
            devices: signature.devices().collect(),
            actions: signature.has_actions(),
        };
        read_set::resume(was);
        sent
    }
}

/// What a thing outside a piece is as an entity; a name is none.
pub(crate) fn entity_of(outside: Outside) -> Option<Entity> {
    match outside {
        Outside::Global(id) => Some(Entity::Global(id)),
        Outside::TypeCon(id) => Some(Entity::TypeCon(id)),
        Outside::Ctor(id) => Some(Entity::Ctor(id)),
        Outside::Level(id) => Some(Entity::Level(id)),
        Outside::Decided(id) => Some(Entity::Decided(id)),
        Outside::Name(_) => None,
    }
}

/// The text of a name of the run.
pub(crate) fn name_text(ctx: &Ctx<'_, '_>, name: Name) -> String {
    ctx.text_of(name)
}

/// Whether a table of the run holds the decided hole by its id.
pub(crate) fn identified(ctx: &Ctx<'_, '_>, id: lus_core::ids::DecidedId) -> bool {
    super::equations(ctx)
        .iter()
        .any(|(_, found)| *found == Some(id))
}

/// The table a read of a name of the table of builtins is: the name by
/// what it is in the table, since two names of the library may share a
/// text, as the type `Array` and the constructor `Array` of `Layout` do.
pub(crate) fn known_table(known: Known) -> String {
    format!("builtin {known:?}")
}

/// A name of the table of builtins, by what [`known_table`] writes of it.
pub(crate) fn known_by_name(text: &str) -> Option<&'static Known> {
    static BY_NAME: std::sync::OnceLock<std::collections::BTreeMap<String, usize>> =
        std::sync::OnceLock::new();
    let by_name = BY_NAME.get_or_init(|| {
        Known::ALL
            .iter()
            .enumerate()
            .map(|(at, known)| (format!("{known:?}"), at))
            .collect()
    });
    by_name.get(text).and_then(|at| Known::ALL.get(*at))
}

/// The entity a head of a lookup is.
pub(crate) fn head_entity(head: Head) -> Entity {
    match head {
        Head::Item(item) => Entity::Item(item),
        Head::Module(module) => Entity::Module(module),
    }
}

impl Run<'_, '_, '_> {
    /// A new export of the run's store.
    fn shapes<T>(
        &self,
        work: impl FnOnce(&mut Export<'_>) -> Option<T>,
    ) -> Option<(T, Vec<Entity>)> {
        let text = |name: Name| name_text(self.ctx, name);
        let known = |id| identified(self.ctx, id);
        let mut export = Export::new(self.ctx.cx().store(), &text, &known);
        let found = work(&mut export)?;
        let named = export
            .outside_list()
            .iter()
            .filter_map(|outside| entity_of(*outside))
            .collect();
        Some((found, named))
    }

    fn computed(&mut self, of: Of, entity: Entity) -> Option<(Hash, Vec<Entity>)> {
        let signature = self.ctx.cx().signature();
        match (of, entity) {
            (Of::Decl, Entity::Global(id)) => {
                let decl = *signature.global(id)?;
                // The shape of the type is kept once its statement ended; the
                // flags are read each time, since the passes mark actions
                // after the statement.
                let kept = self.state.final_entity(entity);
                let found = kept
                    .then(|| self.state.type_shapes.borrow().get(&id).cloned())
                    .flatten();
                let found = match found {
                    Some(found) => found,
                    None => {
                        let found = self.shapes(|export| {
                            let at = export.term(decl.ty).ok()?;
                            Some(export.hash_of(at))
                        });
                        if kept {
                            self.state
                                .type_shapes
                                .borrow_mut()
                                .insert(id, found.clone());
                        }
                        found
                    }
                };
                let (shape, named) = found?;
                let mut hasher = Hasher::new("luminus cache 1 decl");
                hasher
                    .hash(&shape)
                    .text(&format!("{:?} {:?}", decl.kind, decl.unfold))
                    .u8(u8::from(signature.is_action(id)))
                    .u8(u8::from(signature.is_ghost(id)))
                    .u8(u8::from(signature.runs_in_checker(id)))
                    .text(&format!("{:?}", signature.variadic(id)))
                    .text(&format!("{:?}", signature.compile(id)));
                Some((hasher.finish_hash(), named))
            }
            (Of::Body, Entity::Global(id)) => {
                let decl = *signature.global(id)?;
                match decl.body_unnoted() {
                    Some(body) => {
                        let (shape, named) = self.shapes(|export| {
                            let at = export.term(body).ok()?;
                            Some(export.hash_of(at))
                        })?;
                        let mut hasher = Hasher::new("luminus cache 1 body");
                        Some((hasher.hash(&shape).finish_hash(), named))
                    }
                    None => Some((
                        Hasher::new("luminus cache 1 no body").finish_hash(),
                        Vec::new(),
                    )),
                }
            }
            (Of::Has, Entity::Global(id)) => {
                let has = signature.global(id)?.body_unnoted().is_some();
                let mut hasher = Hasher::new("luminus cache 1 has");
                Some((hasher.u8(u8::from(has)).finish_hash(), Vec::new()))
            }
            (Of::TypeCon, Entity::TypeCon(id)) => {
                let decl = signature.type_con(id)?.clone();
                let ((params, indices), mut named) = self.shapes(|export| {
                    let params = export.telescope(decl.params).ok()?;
                    let indices = export.telescope(decl.indices).ok()?;
                    Some((export.hash_of(params), export.hash_of(indices)))
                })?;
                named.push(Entity::Level(decl.level));
                named.extend(decl.ctors.iter().map(|ctor| Entity::Ctor(*ctor)));
                let mut hasher = Hasher::new("luminus cache 1 type former");
                hasher
                    .hash(&params)
                    .hash(&indices)
                    .text(&format!("{:?} {:?}", decl.class, decl.tagged))
                    .text(&self.ctx.text_of(decl.name))
                    .u64(decl.ctors.len() as u64);
                Some((hasher.finish_hash(), named))
            }
            (Of::Ctor, Entity::Ctor(id)) => {
                let decl = *signature.ctor(id)?;
                let store = self.ctx.cx().store();
                let indices: Vec<_> = store.terms(decl.result_indices).to_vec();
                let ((fields, results), mut named) = self.shapes(|export| {
                    let fields = export.telescope(decl.fields).ok()?;
                    let fields = export.hash_of(fields);
                    let mut results = Vec::with_capacity(indices.len());
                    for term in &indices {
                        let at = export.term(*term).ok()?;
                        results.push(export.hash_of(at));
                    }
                    Some((fields, results))
                })?;
                named.push(Entity::TypeCon(decl.type_con));
                let mut hasher = Hasher::new("luminus cache 1 constructor");
                hasher.hash(&fields).u64(results.len() as u64);
                for result in &results {
                    hasher.hash(result);
                }
                hasher.u32(decl.number).text(&self.ctx.text_of(decl.name));
                match decl.visible {
                    Visible::Everywhere => {
                        hasher.u8(0);
                    }
                    Visible::Module(module) => {
                        hasher.u8(1);
                        named.push(Entity::Module(ModuleId::new(module)));
                    }
                }
                Some((hasher.finish_hash(), named))
            }
            (Of::Info, Entity::Global(id)) => Some((self.info?.global_hash(id), Vec::new())),
            (Of::Seen, Entity::Global(id)) => {
                let key = crate::machine::of_plain(self.ctx, id)?;
                // Each term counts by its shape, in the order the kept form
                // names it; a site is where the text puts it.
                let mut shapes = Vec::new();
                let (bytes, named) = self.shapes(|export| {
                    let kept = crate::machine::kept_seen(
                        self.ctx,
                        key,
                        &mut |term| {
                            let at = export.term(term).ok()?;
                            shapes.push(export.hash_of(at));
                            u32::try_from(shapes.len() - 1).ok()
                        },
                        &|_| Some((0, 0)),
                    )?;
                    let mut writer = lus_image::Writer::new();
                    lus_image::Image::put(&kept, &mut writer);
                    writer.finish().ok()
                })?;
                let mut hasher = Hasher::new("luminus cache 1 seen");
                hasher.sized(&bytes);
                for shape in &shapes {
                    hasher.hash(shape);
                }
                Some((hasher.finish_hash(), named))
            }
            (Of::Closed, Entity::Global(id)) => {
                let closed = self.closed.as_deref_mut()?;
                let facts = (
                    closed.may_not_end(self.ctx.cx(), id).ok(),
                    closed.blocked(self.ctx.cx(), id).ok(),
                );
                let mut hasher = Hasher::new("luminus cache 1 closed");
                Some((hasher.text(&format!("{facts:?}")).finish_hash(), Vec::new()))
            }
            _ => None,
        }
    }

    /// Whether the module `here` reaches `module`: its own, the silent
    /// ones, and what they import, all the way down.
    fn reaches(&self, here: ModuleId, module: ModuleId) -> bool {
        let session = self.ctx.session();
        let found = self.state.reaches.borrow().get(&here).cloned();
        let reaches = found.unwrap_or_else(|| {
            let mut seen = std::collections::BTreeSet::new();
            let mut todo = vec![here];
            while let Some(at) = todo.pop() {
                if !seen.insert(at) {
                    continue;
                }
                if let Some(found) = session.module(at) {
                    todo.extend(found.imports.iter().filter_map(|import| import.target));
                }
            }
            let made = std::rc::Rc::new(seen);
            self.state.reaches.borrow_mut().insert(here, made.clone());
            made
        });
        reaches.contains(&module)
    }

    /// The module of the item that made a thing, when a statement made it.
    fn module_of(&self, entity: Entity) -> Option<ModuleId> {
        let (key, _) = self.state.anchor_key(entity)?;
        let head = key.split('/').next()?;
        let module = head.rfind('.').map(|at| &head[..at])?;
        self.ctx.session().module_by_name(module)
    }
}

impl Answers for Run<'_, '_, '_> {
    fn name(&mut self, member: bool, scope: ModuleId, text: &str) -> Option<Entity> {
        let session = self.ctx.session();
        let sym = session.interner.find(text)?;
        let was = read_set::pause();
        let found = if member {
            session.member(scope, sym).ok()
        } else {
            session.lookup(scope, self.ctx.statement(), sym)
        };
        read_set::resume(was);
        found.map(head_entity)
    }

    fn made(&mut self, item: crate::items::ItemRef) -> (Option<GlobalId>, Option<TypeConId>, bool) {
        (
            self.ctx.global_of_item(item),
            self.ctx.type_of_item(item),
            self.ctx.is_absent(item),
        )
    }

    fn anchor(&mut self, kind: u8, key: &str, local: u32) -> Option<Entity> {
        let signature = self.ctx.cx().signature();
        let count = |kind: Kind| match kind {
            Kind::Global => signature.global_count(),
            Kind::TypeCon => signature.type_con_count(),
            Kind::Ctor => signature.ctor_count(),
            Kind::Level => self.ctx.levels().level_count(),
        };
        let session = self.ctx.session();
        match kind {
            0 => session.module_by_name(key).map(Entity::Module),
            1 => {
                let (module, name) = key.rsplit_once('.')?;
                let module = session.module_by_name(module)?;
                let index = session
                    .items(module)
                    .iter()
                    .position(|item| session.interner.get(item.name.sym) == name)?;
                let index = u32::try_from(index).ok()?;
                (index == local).then_some(Entity::Item(crate::items::ItemRef { module, index }))
            }
            2 => self
                .state
                .resolve(Kind::Global, key, local, count(Kind::Global))
                .map(|at| Entity::Global(GlobalId::new(at))),
            3 => self
                .state
                .resolve(Kind::TypeCon, key, local, count(Kind::TypeCon))
                .map(|at| Entity::TypeCon(TypeConId::new(at))),
            4 => self
                .state
                .resolve(Kind::Ctor, key, local, count(Kind::Ctor))
                .map(|at| Entity::Ctor(CtorId::new(at))),
            5 => self
                .state
                .resolve(Kind::Level, key, local, count(Kind::Level))
                .map(|at| Entity::Level(LevelId::new(at))),
            6 => super::equations(self.ctx)
                .into_iter()
                .find(|(name, _)| name == key)
                .and_then(|(_, id)| id)
                .map(Entity::Decided),
            _ => None,
        }
    }

    fn anchor_of(&mut self, entity: Entity) -> Option<(String, u32)> {
        self.state.anchor_key(entity).or_else(|| match entity {
            Entity::Module(module) => Some((self.ctx.session().name_of(module).to_string(), 0)),
            Entity::Item(item) => {
                let session = self.ctx.session();
                let found = session.items(item.module).get(item.index as usize)?;
                Some((
                    format!(
                        "{}.{}",
                        session.name_of(item.module),
                        session.interner.get(found.name.sym)
                    ),
                    item.index,
                ))
            }
            Entity::Decided(id) => super::equations(self.ctx)
                .into_iter()
                .find(|(_, found)| *found == Some(id))
                .map(|(name, _)| (name, 0)),
            _ => None,
        })
    }

    fn value(&mut self, of: Of, entity: Entity) -> Option<Value> {
        // What the tables of the passes say, and a declaration's flags,
        // change after the statement: neither is kept whole.
        let kept = !matches!(of, Of::Info | Of::Decl) && self.state.final_entity(entity);
        if kept && let Some(found) = self.state.values.borrow().get(&(of, entity)) {
            return found.clone();
        }
        let was = read_set::pause();
        let found = self
            .computed(of, entity)
            .map(|(hash, named)| (hash, std::rc::Rc::from(named)));
        read_set::resume(was);
        if kept {
            self.state
                .values
                .borrow_mut()
                .insert((of, entity), found.clone());
        }
        found
    }

    fn table(&mut self, name: &str) -> Option<Value> {
        // What a name of the builtins holds moves only with the names of
        // the table, which its version counts, and what the statement
        // reaches with its module. The parts of the table change with no
        // new version, and are read afresh: each is a few fields.
        let (builtins, module) = match self.sent {
            Some(sent) => (sent.builtins, sent.module),
            None => (*self.ctx.cx().signature().builtins(), self.ctx.module()),
        };
        let memo = name
            .strip_prefix("builtin ")
            .and_then(known_by_name)
            .map(|known| (*known as u32, builtins.version(), module));
        if let Some(at) = memo
            && let Some(found) = self.state.tables.borrow().get(&at)
        {
            return found.clone();
        }
        let found = self.table_now(name, &builtins, module);
        if let Some(at) = memo {
            self.state.tables.borrow_mut().insert(at, found.clone());
        }
        found
    }
}

impl Run<'_, '_, '_> {
    /// What the table `name` holds, with the table of builtins `builtins`
    /// as the module `here` reads it.
    fn table_now(
        &mut self,
        name: &str,
        builtins: &lus_core::signature::Builtins,
        here: ModuleId,
    ) -> Option<Value> {
        let signature = self.ctx.cx().signature();
        let was = read_set::pause();
        let mut hasher = Hasher::new("luminus cache 1 table");
        hasher.text(name);
        let mut named = Vec::new();
        let found = match name {
            // What the table holds past its names, each of which is a read
            // of its own.
            "builtins" => {
                hasher.text(&format!(
                    "{:?}",
                    signature.some_value().map(|name| self.ctx.text_of(name))
                ));
                for (name, found) in super::equations_in(builtins) {
                    hasher.text(&name).u8(u8::from(found.is_some()));
                }
                for global in [builtins.first_root(), builtins.first_blocking()] {
                    match global {
                        Some(id) => {
                            hasher.u8(1);
                            named.push(Entity::Global(id));
                        }
                        None => {
                            hasher.u8(0);
                        }
                    }
                }
                Some(())
            }
            "statics" => {
                match self.sent {
                    Some(sent) => named.extend(sent.statics.iter().map(|id| Entity::Global(*id))),
                    None => named.extend(signature.statics().map(|(id, _)| Entity::Global(id))),
                }
                Some(())
            }
            "devices" => {
                let devices = match self.sent {
                    Some(sent) => sent.devices.clone(),
                    None => signature.devices().collect(),
                };
                for (value, device) in devices {
                    named.push(Entity::Global(value));
                    named.push(Entity::Global(device));
                }
                Some(())
            }
            // The decided holes of the equations of machine externs, which
            // a reader compares by id.
            "equations" => {
                for (name, found) in super::equations_in(builtins) {
                    hasher.text(&name);
                    match found {
                        Some(id) => {
                            hasher.u8(1);
                            named.push(Entity::Decided(id));
                        }
                        None => {
                            hasher.u8(0);
                        }
                    }
                }
                Some(())
            }
            // The tokens a program's first thread starts with.
            "roots" => {
                for global in [builtins.first_root(), builtins.first_blocking()] {
                    match global {
                        Some(id) => {
                            hasher.u8(1);
                            named.push(Entity::Global(id));
                        }
                        None => {
                            hasher.u8(0);
                        }
                    }
                }
                Some(())
            }
            // The name a tuple type ends with when it is a some-type.
            "some value" => {
                hasher.text(&format!(
                    "{:?}",
                    signature.some_value().map(|name| self.ctx.text_of(name))
                ));
                Some(())
            }
            // What a reader of the table asks is whether there is an action.
            "actions" => {
                let actions = self
                    .sent
                    .map_or_else(|| signature.has_actions(), |sent| sent.actions);
                hasher.u8(u8::from(actions));
                Some(())
            }
            _ => match name.strip_prefix("builtin ") {
                Some(known) => {
                    let known = known_by_name(known)?;
                    let entity = builtins.found(*known).map(|found| match found {
                        Found::Global(id) => Entity::Global(id),
                        Found::Type(id) => Entity::TypeCon(id),
                        Found::Ctor(id) => Entity::Ctor(id),
                    });
                    // A name of a module the statement does not reach is one
                    // it cannot meet: the run that has it and the run that
                    // has not read the same for the statement.
                    let entity = entity.filter(|entity| {
                        self.module_of(*entity)
                            .is_none_or(|module| self.reaches(here, module))
                    });
                    match entity {
                        Some(entity) => {
                            hasher.u8(1);
                            named.push(entity);
                        }
                        None => {
                            hasher.u8(0);
                        }
                    }
                    Some(())
                }
                None => None,
            },
        };
        read_set::resume(was);
        found.map(|()| (hasher.finish_hash(), std::rc::Rc::from(named)))
    }
}
