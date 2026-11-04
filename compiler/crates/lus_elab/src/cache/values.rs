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
use lus_core::eval::Cx;
use lus_core::ids::{CtorId, GlobalId, LevelId, Name, TypeConId};
use lus_core::library::{Found, Known};
use lus_core::read_set;
use lus_core::signature::Visible;
use lus_core::store::portable::{Export, Outside};
use lus_image::hash::{Hash, Hasher};

use super::slots::{Answers, Entity, EntityKind, Of, Value};
use super::{Kind, State};
use crate::ctx::Ctx;
use crate::lookup::Head;
use crate::session::{ModuleId, Session};

/// What the answers of a run read of the elaborator: the whole context, or,
/// while a hole is decided, the parts of it the decider does not hold. A
/// read that only the whole context answers is answered by nothing there,
/// and a record that holds one does not hold.
pub(crate) trait View<'s, 'r> {
    /// The context of the core.
    fn cx(&self) -> &Cx<'r>;
    /// The session of the run.
    fn session(&self) -> &'s Session;
    /// The top-level statement being elaborated.
    fn statement(&self) -> u32;
    /// The text of a name of the run.
    fn text_of(&self, name: Name) -> String;
    /// The name of the run with this text (see [`named`]).
    fn find_name(&self, text: &str) -> Option<Name>;
    /// How many levels the run made.
    fn level_count(&self) -> u32;
    /// The cache of the run, when it has one.
    fn cache(&self) -> Option<&State>;
    /// The whole context, when this is it.
    fn whole(&self) -> Option<&Ctx<'s, 'r>>;
}

impl<'s, 'r> View<'s, 'r> for Ctx<'s, 'r> {
    fn cx(&self) -> &Cx<'r> {
        Ctx::cx(self)
    }
    fn session(&self) -> &'s Session {
        Ctx::session(self)
    }
    fn statement(&self) -> u32 {
        Ctx::statement(self)
    }
    fn text_of(&self, name: Name) -> String {
        Ctx::text_of(self, name)
    }
    fn find_name(&self, text: &str) -> Option<Name> {
        named(Ctx::find_name(self, text), text)
    }
    fn level_count(&self) -> u32 {
        self.levels().level_count()
    }
    fn cache(&self) -> Option<&State> {
        Ctx::cache(self)
    }
    fn whole(&self) -> Option<&Ctx<'s, 'r>> {
        Some(self)
    }
}

/// The name of the run with the text `text`, from the one the run made for
/// it, `found`: the name of a binding the checker made prints as `_`, and
/// the run makes no other for that text before a binding of the source is
/// named so.
pub(crate) fn named(found: Option<Name>, text: &str) -> Option<Name> {
    found.or_else(|| (text == "_").then_some(Name(0)))
}

/// The run's answers, for the statement being elaborated.
pub(crate) struct Run<'c, 's, 'r> {
    pub(crate) ctx: &'c dyn View<'s, 'r>,
    /// The table of what may not end, where a read of it may be checked.
    pub(crate) closed: Option<&'c mut Table>,
    pub(crate) state: &'c State,
    /// The tables of the passes, where a read of them may be checked.
    pub(crate) info: Option<&'c lus_core::check::CheckInfo>,
    /// What the tables held when a module went to the kernel, for a read
    /// the kernel made of them there; `None` reads them as they are now.
    pub(crate) sent: Option<&'c Sent>,
}

/// What a read finds of each thing a statement that ended made, by the
/// index of the thing: filled as a statement taken whole is made again, or
/// as a read first asks, and kept while the thing stays as it is.
#[derive(Default)]
pub(crate) struct Finds {
    /// By what is read, then by the index of the thing.
    by_of: [Vec<Option<Option<Value>>>; Of::ALL.len()],
    /// The shape of the type of each global.
    types: Vec<Option<Option<super::Shape>>>,
    /// What a read of the declaration of each global found, with the flags
    /// it found.
    decls: Vec<Option<(DeclFlags, Value)>>,
}

fn at<T>(list: &[Option<T>], index: u32) -> Option<&T> {
    list.get(index as usize).and_then(Option::as_ref)
}

fn put<T>(list: &mut Vec<Option<T>>, index: u32, value: T) {
    let index = index as usize;
    if list.len() <= index {
        list.resize_with(index + 1, || None);
    }
    list[index] = Some(value);
}

impl Finds {
    /// What a read of `of` of the thing found, when it was asked.
    pub(crate) fn get(&self, of: Of, entity: Entity) -> Option<&Option<Value>> {
        at(&self.by_of[of as usize], entity.index()?)
    }

    pub(crate) fn set(&mut self, of: Of, entity: Entity, value: Option<Value>) {
        if let Some(index) = entity.index() {
            put(&mut self.by_of[of as usize], index, value);
        }
    }

    pub(crate) fn ty(&self, global: GlobalId) -> Option<&Option<super::Shape>> {
        at(&self.types, global.index())
    }

    pub(crate) fn set_type(&mut self, global: GlobalId, shape: Option<super::Shape>) {
        put(&mut self.types, global.index(), shape);
    }

    pub(crate) fn decl(&self, global: GlobalId) -> Option<&(DeclFlags, Value)> {
        at(&self.decls, global.index())
    }

    pub(crate) fn set_decl(&mut self, global: GlobalId, value: (DeclFlags, Value)) {
        put(&mut self.decls, global.index(), value);
    }

    /// Forgets what was read of a global whose definition came after its
    /// declaration.
    pub(crate) fn forget(&mut self, global: GlobalId) {
        let index = global.index() as usize;
        for list in &mut self.by_of {
            if let Some(found) = list.get_mut(index) {
                *found = None;
            }
        }
        if let Some(found) = self.types.get_mut(index) {
            *found = None;
        }
        if let Some(found) = self.decls.get_mut(index) {
            *found = None;
        }
    }
}

/// What a read of a declaration finds beside the shape of its type: its
/// kind, how it unfolds, and its flags.
pub(crate) type DeclFlags = (
    lus_core::signature::GlobalKind,
    lus_core::term::Unfold,
    bool,
    bool,
    bool,
    Option<u32>,
    lus_core::signature::Compile,
);

fn decl_flags(
    signature: &lus_core::signature::Signature,
    id: GlobalId,
    decl: &lus_core::signature::GlobalDecl,
) -> DeclFlags {
    (
        decl.kind,
        decl.unfold,
        signature.is_action(id),
        signature.is_ghost(id),
        signature.runs_in_checker(id),
        signature.variadic(id),
        signature.compile(id),
    )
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
pub(crate) fn name_text(ctx: &dyn View<'_, '_>, name: Name) -> String {
    ctx.text_of(name)
}

/// Whether a table of the run holds the decided hole by its id.
pub(crate) fn identified(ctx: &dyn View<'_, '_>, id: lus_core::ids::DecidedId) -> bool {
    super::equations(ctx)
        .iter()
        .any(|(_, found)| *found == Some(id))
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
                let (shape, named) = self.type_shape(id)?;
                let mut hasher = Hasher::new("luminus cache 1 decl");
                hasher.hash(&shape);
                std::hash::Hash::hash(&decl_flags(signature, id, &decl), &mut hasher);
                Some((hasher.finish_hash(), named))
            }
            (Of::Body, Entity::Global(id)) => {
                let decl = *signature.global(id)?;
                match decl.body_unnoted() {
                    Some(body) => {
                        let (shape, named) = self.shapes(|export| {
                            let at = export.term(body).ok()?;
                            export.hash_of(at)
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
                    Some((export.hash_of(params)?, export.hash_of(indices)?))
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
                    let fields = export.hash_of(fields)?;
                    let mut results = Vec::with_capacity(indices.len());
                    for term in &indices {
                        let at = export.term(*term).ok()?;
                        results.push(export.hash_of(at)?);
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
            (Of::NotBuiltin, Entity::Global(id)) => {
                let builtins = match self.sent {
                    Some(sent) => &sent.builtins,
                    None => self.ctx.cx().signature().builtins(),
                };
                let not = Known::ALL
                    .iter()
                    .all(|known| builtins.found_unnoted(*known) != Some(Found::Global(id)));
                let mut hasher = Hasher::new("luminus cache 1 not builtin");
                hasher.u8(u8::from(not));
                Some((hasher.finish_hash(), Vec::new()))
            }
            (Of::Seen, Entity::Global(id)) => {
                let whole = self.ctx.whole()?;
                let key = crate::machine::of_plain(whole, id)?;
                // Each term counts by its shape, in the order the kept form
                // names it; a site is where the text puts it.
                let mut shapes = Vec::new();
                let (bytes, named) = self.shapes(|export| {
                    let kept = crate::machine::kept_seen(
                        whole,
                        key,
                        &mut |term| {
                            let at = export.term(term).ok()?;
                            shapes.push(export.hash_of(at)?);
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
}

impl Run<'_, '_, '_> {
    /// The shape of the type of `global`, kept once its statement ended.
    pub(crate) fn type_shape(&self, global: GlobalId) -> Option<super::Shape> {
        let ty = self.ctx.cx().signature().global(global)?.ty;
        let kept = self.state.final_entity(Entity::Global(global));
        let found = kept
            .then(|| self.state.found.borrow().ty(global).cloned())
            .flatten();
        if let Some(found) = found {
            return found;
        }
        let found = self.shapes(|export| {
            let at = export.term(ty).ok()?;
            export.hash_of(at)
        });
        if kept {
            self.state
                .found
                .borrow_mut()
                .set_type(global, found.clone());
        }
        found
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

    fn made(
        &mut self,
        item: crate::items::ItemRef,
    ) -> Option<(Option<GlobalId>, Option<TypeConId>, bool)> {
        let ctx = self.ctx.whole()?;
        Some((
            ctx.global_of_item(item),
            ctx.type_of_item(item),
            ctx.is_absent(item),
        ))
    }

    fn anchor(&mut self, kind: EntityKind, key: &str, local: u32) -> Option<Entity> {
        let signature = self.ctx.cx().signature();
        let count = |kind: Kind| match kind {
            Kind::Global => signature.global_count(),
            Kind::TypeCon => signature.type_con_count(),
            Kind::Ctor => signature.ctor_count(),
            Kind::Level => self.ctx.level_count(),
        };
        let session = self.ctx.session();
        match kind {
            EntityKind::Module => session.module_by_name(key).map(Entity::Module),
            EntityKind::Item => {
                let (module, name) = key.rsplit_once('.')?;
                let module = session.module_by_name(module)?;
                let index = session
                    .items(module)
                    .iter()
                    .position(|item| session.interner.get(item.name.sym) == name)?;
                let index = u32::try_from(index).ok()?;
                (index == local).then_some(Entity::Item(crate::items::ItemRef { module, index }))
            }
            EntityKind::Global => self
                .state
                .resolve(Kind::Global, key, local, count(Kind::Global))
                .map(|at| Entity::Global(GlobalId::new(at))),
            EntityKind::TypeCon => self
                .state
                .resolve(Kind::TypeCon, key, local, count(Kind::TypeCon))
                .map(|at| Entity::TypeCon(TypeConId::new(at))),
            EntityKind::Ctor => self
                .state
                .resolve(Kind::Ctor, key, local, count(Kind::Ctor))
                .map(|at| Entity::Ctor(CtorId::new(at))),
            EntityKind::Level => self
                .state
                .resolve(Kind::Level, key, local, count(Kind::Level))
                .map(|at| Entity::Level(LevelId::new(at))),
            EntityKind::Decided => super::equations(self.ctx)
                .into_iter()
                .find(|(name, _)| name == key)
                .and_then(|(_, id)| id)
                .map(Entity::Decided),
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
        // A declaration is kept with its flags, which the passes change
        // after the statement: it holds while they are the same.
        if let (Of::Decl, Entity::Global(id)) = (of, entity)
            && self.state.final_entity(entity)
        {
            let signature = self.ctx.cx().signature();
            let was = read_set::pause();
            let flags = signature
                .global(id)
                .map(|decl| decl_flags(signature, id, decl));
            read_set::resume(was);
            let flags = flags?;
            if let Some((kept, value)) = self.state.found.borrow().decl(id)
                && *kept == flags
            {
                return Some(value.clone());
            }
            let was = read_set::pause();
            let found = self
                .computed(of, entity)
                .map(|(hash, named)| (hash, std::rc::Rc::from(named)));
            read_set::resume(was);
            if let Some(value) = &found {
                self.state
                    .found
                    .borrow_mut()
                    .set_decl(id, (flags, value.clone()));
            }
            return found;
        }
        // What the tables of the passes say changes after the statement: it
        // is not kept.
        let kept = !matches!(of, Of::Info | Of::Decl) && self.state.final_entity(entity);
        if kept && let Some(found) = self.state.found.borrow().get(of, entity) {
            return found.clone();
        }
        let was = read_set::pause();
        let found = self
            .computed(of, entity)
            .map(|(hash, named)| (hash, std::rc::Rc::from(named)));
        read_set::resume(was);
        if kept {
            self.state.found.borrow_mut().set(of, entity, found.clone());
        }
        found
    }

    fn table(&mut self, table: read_set::Table) -> Option<Value> {
        if table == read_set::Table::Names {
            // The names as the statement began, before what it declares
            // itself: what its run read of them.
            let builtins = match (self.sent, self.state.current()) {
                (Some(sent), _) => sent.builtins,
                (None, Some(current)) => current.builtins,
                (None, None) => *self.ctx.cx().signature().builtins(),
            };
            let version = builtins.version() as usize;
            if let Some(Some(found)) = self.state.names_values.borrow().get(version) {
                return Some(found.clone());
            }
            let found = self.table_now(table, &builtins);
            let mut kept = self.state.names_values.borrow_mut();
            if kept.len() <= version {
                kept.resize(version + 1, None);
            }
            if let Some(slot) = kept.get_mut(version) {
                *slot = Some(found.clone());
            }
            return Some(found);
        }
        let builtins = match self.sent {
            Some(sent) => &sent.builtins,
            None => self.ctx.cx().signature().builtins(),
        };
        Some(self.table_now(table, builtins))
    }

    fn builtin(&mut self, at: u32) -> Option<Option<Entity>> {
        let builtins = match self.sent {
            Some(sent) => &sent.builtins,
            None => self.ctx.cx().signature().builtins(),
        };
        // What the table holds is what a reader meets, whether or not the
        // statement reaches the module that declared it: the core reads
        // the table for forms and literals with no import, and compares
        // what it finds by id.
        let known = *Known::ALL.get(at as usize)?;
        Some(builtins.found_unnoted(known).map(|found| match found {
            Found::Global(id) => Entity::Global(id),
            Found::Type(id) => Entity::TypeCon(id),
            Found::Ctor(id) => Entity::Ctor(id),
        }))
    }
}

impl Run<'_, '_, '_> {
    /// What `table` holds, with the table of builtins `builtins`.
    fn table_now(
        &mut self,
        table: read_set::Table,
        builtins: &lus_core::signature::Builtins,
    ) -> Value {
        use read_set::Table as T;
        let signature = self.ctx.cx().signature();
        let was = read_set::pause();
        let mut hasher = Hasher::new("luminus cache 1 table");
        hasher.text(table.name());
        let mut named = Vec::new();
        match table {
            // What the table holds past its names, each of which is a read
            // of its own.
            T::Builtins => {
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
            }
            T::Statics => match self.sent {
                Some(sent) => named.extend(sent.statics.iter().map(|id| Entity::Global(*id))),
                None => named.extend(signature.statics().map(|(id, _)| Entity::Global(id))),
            },
            T::Devices => {
                let devices = match self.sent {
                    Some(sent) => sent.devices.clone(),
                    None => signature.devices().collect(),
                };
                for (value, device) in devices {
                    named.push(Entity::Global(value));
                    named.push(Entity::Global(device));
                }
            }
            // The decided holes of the equations of machine externs, which
            // a reader compares by id.
            T::Equations => {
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
            }
            // The tokens a program's first thread starts with.
            T::Roots => {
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
            }
            // Which declaration each name of the table names, by the key a
            // later run finds it by.
            T::Names => {
                for known in Known::ALL {
                    let found = builtins.found_unnoted(*known).map(|found| match found {
                        Found::Global(id) => (super::Kind::Global, id.index()),
                        Found::Type(id) => (super::Kind::TypeCon, id.index()),
                        Found::Ctor(id) => (super::Kind::Ctor, id.index()),
                    });
                    match found {
                        Some((kind, index)) => {
                            let (name, place) = self.state.key_of(kind, index);
                            hasher.u8(1).text(&name).u32(place);
                        }
                        None => {
                            hasher.u8(0);
                        }
                    }
                }
            }
            // The name a tuple type ends with when it is a some-type.
            T::SomeValue => {
                hasher.text(&format!(
                    "{:?}",
                    signature.some_value().map(|name| self.ctx.text_of(name))
                ));
            }
            // What a reader of the table asks is whether there is an action.
            T::Actions => {
                let actions = self
                    .sent
                    .map_or_else(|| signature.has_actions(), |sent| sent.actions);
                hasher.u8(u8::from(actions));
            }
        }
        read_set::resume(was);
        (hasher.finish_hash(), std::rc::Rc::from(named))
    }
}
