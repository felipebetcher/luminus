//! What the run answers to each read a record checks: the hash of what a
//! read finds now, and the things that names, as entities.
//!
//! A value is the shape of the terms read (`Export`, which hashes a term by
//! what it is and by the place of each thing it names outside), with the
//! flags and the small data around them. The things named outside come out
//! as entities, in the order the shape names them, for the binding to bind
//! or check. Reading a value notes no read: the record checks what was read,
//! it does not read again.

use std::collections::BTreeSet;
use std::rc::Rc;

use lus_core::check::closed::Table;
use lus_image::hash::{Hash, Hasher};
use lus_term::ids::{CtorId, GlobalId, LevelId, Name, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::read_set;
use lus_term::signature::Visible;
use lus_term::store::portable::{Export, Outside};

use super::slots::{Answers, Entity, EntityKind, Of, Value};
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
    pub(crate) info: Option<&'c lus_term::check::CheckInfo>,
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
    lus_term::signature::GlobalKind,
    lus_term::term::Unfold,
    bool,
    bool,
    bool,
    Option<u32>,
    lus_term::signature::Compile,
);

fn decl_flags(
    signature: &lus_term::signature::Signature,
    id: GlobalId,
    decl: &lus_term::signature::GlobalDecl,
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
    builtins: lus_term::signature::Builtins,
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

/// Hashes a scheme of levels (`lang.md` 1.4) into `hasher` whole, by
/// position: a level of the scheme, own or inner, by its place among them,
/// and a level outside it into `named`, in its order, as an entity. Naming
/// every level of the scheme made each statement's entities as many as its
/// levels.
///
/// # Cost
///
/// Linear in the size of the scheme, with a binary search of the own and the
/// inner levels at each level an edge, an alias or the mark names.
fn hash_scheme(
    hasher: &mut Hasher,
    named: &mut Vec<Entity>,
    scheme: Option<&lus_term::level::LevelContext>,
) {
    let Some(scheme) = scheme else {
        hasher.u8(0);
        return;
    };
    // A level as its place in the scheme, or as an entity named outside it.
    let mut level = |hasher: &mut Hasher, id: LevelId| {
        if let Ok(place) = scheme.levels.binary_search(&id) {
            hasher.u8(0).u64(place as u64);
        } else if let Ok(place) = scheme.inner.binary_search(&id) {
            hasher.u8(1).u64(place as u64);
        } else {
            hasher.u8(2);
            named.push(Entity::Level(id));
        }
    };
    hasher
        .u8(1)
        .u64(scheme.levels.len() as u64)
        .u64(scheme.inner.len() as u64);
    for &variance in &scheme.variance {
        hasher.u8(variance as u8);
    }
    match scheme.mark {
        Some(mark) => {
            hasher.u8(1);
            level(hasher, mark);
        }
        None => {
            hasher.u8(0);
        }
    }
    for edges in [&scheme.edges, &scheme.within] {
        hasher.u64(edges.len() as u64);
        for &(from, to, steps) in edges {
            hasher.u64(u64::from(steps));
            level(hasher, from);
            level(hasher, to);
        }
    }
    hasher.u64(scheme.aliases.len() as u64);
    for (path, stands) in &scheme.aliases {
        hasher.u64(path.len() as u64);
        for &on in path {
            level(hasher, on);
        }
        level(hasher, *stands);
    }
}

/// The text of a name of the run.
pub(crate) fn name_text(ctx: &Ctx<'_, '_>, name: Name) -> String {
    ctx.text_of(name)
}

/// Whether a table of the run holds the decided hole by its id.
pub(crate) fn identified(ctx: &Ctx<'_, '_>, id: lus_term::ids::DecidedId) -> bool {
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
        self.shapes_named(&text, work)
    }

    /// The same, with the names hashed as `text` gives them.
    fn shapes_named<T>(
        &self,
        text: &dyn Fn(Name) -> String,
        work: impl FnOnce(&mut Export<'_>) -> Option<T>,
    ) -> Option<(T, Vec<Entity>)> {
        let known = |id| identified(self.ctx, id);
        let mut export = Export::new(self.ctx.cx().store(), text, &known);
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
                let (shape, mut named) = self.type_shape(id)?;
                let mut hasher = Hasher::new("luminus cache 1 decl");
                hasher.hash(&shape);
                std::hash::Hash::hash(&decl_flags(signature, id, &decl), &mut hasher);
                // Its levels are read by each mention of it (`lang.md` 1.4).
                hash_scheme(&mut hasher, &mut named, signature.level_context(id));
                Some((hasher.finish_hash(), named))
            }
            (Of::Body, Entity::Global(id)) => {
                let decl = *signature.global(id)?;
                match decl.body_unnoted() {
                    // The names of the binders of a body are no part of it,
                    // as the evaluation that unfolds it reads none: a name
                    // copied out of it is read by itself ([`Answers::param`]).
                    Some(body) => {
                        let (shape, named) = self.shapes_named(&|_| String::new(), |export| {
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
            (Of::Function, Entity::Global(id)) => {
                let function = signature.body_is_function(self.ctx.cx().store(), id);
                let mut hasher = Hasher::new("luminus cache 1 function");
                let tag = match function {
                    None => 0,
                    Some(true) => 1,
                    Some(false) => 2,
                };
                Some((hasher.u8(tag).finish_hash(), Vec::new()))
            }
            (Of::TypeCon, Entity::TypeCon(id)) => {
                let decl = signature.type_con(id)?.clone();
                let ((params, indices), mut named) = self.shapes(|export| {
                    let params = export.telescope(decl.own_params).ok()?;
                    let indices = export.telescope(decl.own_indices).ok()?;
                    Some((export.hash_of(params)?, export.hash_of(indices)?))
                })?;
                named.push(Entity::Level(decl.own_level));
                named.extend(decl.ctors.iter().map(|ctor| Entity::Ctor(*ctor)));
                let mut hasher = Hasher::new("luminus cache 1 type former");
                hasher
                    .hash(&params)
                    .hash(&indices)
                    .text(&format!(
                        "{:?} {:?} {:?}",
                        decl.class, decl.tagged, decl.claim
                    ))
                    .text(&self.ctx.text_of(decl.name))
                    .u64(decl.ctors.len() as u64);
                hash_scheme(&mut hasher, &mut named, signature.former_context(id));
                Some((hasher.finish_hash(), named))
            }
            (Of::Ctor, Entity::Ctor(id)) => {
                let decl = *signature.ctor(id)?;
                let store = self.ctx.cx().store();
                let indices: Vec<_> = store.terms(decl.own_result_indices).to_vec();
                let ((fields, results), mut named) = self.shapes(|export| {
                    let fields = export.telescope(decl.own_fields).ok()?;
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
                let whole = self.ctx;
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
        // The names of the parameters are no part of it: a reader that goes
        // by one reads where it stands ([`Answers::param`]), and a call that
        // gives its arguments by place or leaves them to the checker reads
        // none.
        let store = self.ctx.cx().store();
        let found = self.shapes(|export| {
            let at = export.term(ty).ok()?;
            let Some(lus_term::term::Term::Pi(telescope, result, class)) = store.term(ty) else {
                return export.hash_of(at);
            };
            let mut hasher = Hasher::new("luminus cache 1 type by its parameters");
            hasher.text(&format!("{class:?}"));
            let binders = store.telescope(telescope)?.to_vec();
            hasher.u64(binders.len() as u64);
            for binder in &binders {
                let ty = export.term(binder.ty).ok()?;
                hasher.hash(&export.hash_of(ty)?).text(&format!(
                    "{:?} {} {:?} {}",
                    binder.written,
                    binder.is_implicit(),
                    binder.role,
                    binder.key
                ));
                match binder.default {
                    lus_term::term::Default::Given(default) => {
                        let default = export.term(default).ok()?;
                        hasher.u8(1).hash(&export.hash_of(default)?);
                    }
                    lus_term::term::Default::Found => {
                        hasher.u8(2);
                    }
                    lus_term::term::Default::None => {
                        hasher.u8(0);
                    }
                }
            }
            let result = export.term(result).ok()?;
            hasher.hash(&export.hash_of(result)?);
            Some(hasher.finish_hash())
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

/// The names the binders of the body of the global `id` have, found in one
/// walk of the body. Kept while the run lasts once the statement that made
/// the global ended, as a body is set once.
pub(crate) fn body_names(ctx: &Ctx<'_, '_>, id: GlobalId) -> Rc<BTreeSet<String>> {
    let kept = ctx
        .cache()
        .is_some_and(|state| state.final_entity(Entity::Global(id)));
    if kept
        && let Some(found) = ctx
            .cache()
            .and_then(|state| state.body_names.borrow().get(&id).cloned())
    {
        return found;
    }
    let was = read_set::pause();
    let mut names = BTreeSet::new();
    if let Some(body) = ctx
        .cx()
        .signature()
        .global(id)
        .and_then(|decl| decl.body_unnoted())
    {
        let text = |_: Name| String::new();
        let known = |id| identified(ctx, id);
        let mut export = Export::new(ctx.cx().store(), &text, &known).without_hashes();
        if export.term(body).is_ok() {
            for outside in export.outside_list() {
                if let Outside::Name(name) = outside {
                    names.insert(name_text(ctx, *name));
                }
            }
        }
    }
    read_set::resume(was);
    let found = Rc::new(names);
    if kept && let Some(state) = ctx.cache() {
        state.body_names.borrow_mut().insert(id, found.clone());
    }
    found
}

/// The names of the parameters of the type of the global `id`: those of the
/// `Pi` at its head, in order.
pub(crate) fn parameter_names(ctx: &Ctx<'_, '_>, id: GlobalId) -> Rc<[String]> {
    let kept = ctx
        .cache()
        .is_some_and(|state| state.final_entity(Entity::Global(id)));
    if kept
        && let Some(found) = ctx
            .cache()
            .and_then(|state| state.param_names.borrow().get(&id).cloned())
    {
        return found;
    }
    let was = read_set::pause();
    let store = ctx.cx().store();
    let names: Vec<String> = ctx
        .cx()
        .signature()
        .global(id)
        .and_then(|decl| match store.term(decl.ty) {
            Some(lus_term::term::Term::Pi(telescope, _, _)) => store.telescope(telescope),
            _ => None,
        })
        .map(|binders| {
            binders
                .iter()
                .map(|binder| name_text(ctx, binder.name))
                .collect()
        })
        .unwrap_or_default();
    read_set::resume(was);
    let names: Rc<[String]> = Rc::from(names);
    if kept && let Some(state) = ctx.cache() {
        state.param_names.borrow_mut().insert(id, names.clone());
    }
    names
}

impl Run<'_, '_, '_> {
    /// Where the parameters of the type of `id`, or the binders of its
    /// body when `body`, have the name `text`, as a hash, found now.
    fn param_now(&mut self, id: GlobalId, text: &str, body: bool) -> Option<Hash> {
        if body {
            // The body with that name alone kept: where it stands in it,
            // whatever the sharing of its nodes.
            let found = self.ctx.cx().signature().global(id)?.body_unnoted();
            let ctx = self.ctx;
            let only = |name: Name| {
                let found = name_text(ctx, name);
                if found == text { found } else { String::new() }
            };
            let mut hasher = Hasher::new("luminus cache 1 name in a body");
            if let Some(found) = found {
                let (shape, _) = self.shapes_named(&only, |export| {
                    let at = export.term(found).ok()?;
                    export.hash_of(at)
                })?;
                hasher.hash(&shape);
            }
            return Some(hasher.finish_hash());
        }
        let mut hasher = Hasher::new("luminus cache 1 parameter by name");
        for (at, name) in parameter_names(self.ctx, id).iter().enumerate() {
            if name == text {
                hasher.u64(at as u64);
            }
        }
        Some(hasher.finish_hash())
    }
}

impl Answers for Run<'_, '_, '_> {
    fn param(&mut self, entity: Entity, text: &str, body: bool) -> Option<Hash> {
        let Entity::Global(id) = entity else {
            return None;
        };
        let kept = self.state.final_entity(entity);
        if kept
            && let Some(found) = self
                .state
                .names_found
                .borrow()
                .get(&(id, body))
                .and_then(|found| found.get(text))
        {
            return Some(*found);
        }
        let found = self.param_now(id, text, body)?;
        if kept {
            self.state
                .names_found
                .borrow_mut()
                .entry((id, body))
                .or_default()
                .insert(text.to_string(), found);
        }
        Some(found)
    }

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
        let ctx = self.ctx;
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
            Kind::Level => self.ctx.levels().level_count(),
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
        builtins: &lus_term::signature::Builtins,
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

#[cfg(test)]
mod tests {
    use super::*;
    use lus_term::level::{LevelContext, Variance};

    /// The hash of `scheme` and the entities it names.
    fn hashed(scheme: &LevelContext) -> (Hash, Vec<Entity>) {
        let mut hasher = Hasher::new("test scheme");
        let mut named = Vec::new();
        hash_scheme(&mut hasher, &mut named, Some(scheme));
        (hasher.finish_hash(), named)
    }

    #[test]
    fn two_schemes_that_differ_in_an_inner_edge_hash_apart() {
        // Own levels 1 and 2 with the mark 2, inner levels 3 and 4, and a
        // level 9 outside the scheme. The two differ in which inner level
        // is above the own one, so the same counts.
        let (own, mark, inner) = (
            LevelId::new(1),
            LevelId::new(2),
            (LevelId::new(3), LevelId::new(4)),
        );
        let outside = LevelId::new(9);
        let scheme = |above: LevelId| LevelContext {
            levels: vec![own, mark],
            edges: vec![(outside, own, 0)],
            variance: vec![Variance::Invariant, Variance::Irrelevant],
            inner: vec![inner.0, inner.1],
            mark: Some(mark),
            within: vec![(own, above, 1)],
            aliases: Vec::new(),
            block: None,
            held: Vec::new(),
        };
        let (one, named) = hashed(&scheme(inner.0));
        let (other, _) = hashed(&scheme(inner.1));
        assert_ne!(one, other);
        // Only the level outside the scheme is named.
        assert_eq!(named, vec![Entity::Level(outside)]);
    }
}
