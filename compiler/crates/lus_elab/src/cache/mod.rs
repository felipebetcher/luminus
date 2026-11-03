//! Entries of the bodies of top-level definitions, kept for a later run that
//! takes them in place of elaborating a body again.
//!
//! An entry is found by the key of its statement: its tokens, without
//! layout and without its own name (`key`). It holds the body's terms as a
//! piece of the store (`lus_core::store::portable`), the universe levels it
//! made with their constraints, what the passes found of it, and every read
//! its elaboration made of what earlier statements made, in slots
//! (`slots`): a later run takes the entry when every read reads the same
//! now under one binding of the slots to its own things. Then the run goes on
//! as if the body had been elaborated.
//!
//! A term an entry keeps names a thing outside the statement by a slot of
//! its reads, a thing the statement made by its place among what the
//! statement made, and a name by its text. A place of a term is a span of
//! tokens of the statement.

mod key;
mod slots;
mod values;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use std::sync::OnceLock;

use lus_core::check::closed::Table;
use lus_core::ids::{CtorId, GlobalId, LevelId, Origin, TermId, TypeConId};
use lus_core::library::Known;
use lus_core::read_set::{self, Read};
use lus_core::store::portable::{Export, Outside, Piece};
use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};
use lus_syntax::ast::StmtId;

use self::key::Tokens;
use self::slots::{Entity, Of, Parts, Reads, Recorder};
use self::values::Run;
use crate::ctx::{Ctx, SourceExpr};
use crate::items::ItemRef;
use crate::session::ModuleId;
use crate::top::Elaboration;

/// The version of the bytes of an entry.
const VERSION: u32 = 2;

/// The identity of this compiler: a hash of the sources that build it, so
/// two builds of the same sources share what they keep.
pub fn identity() -> Hash {
    let hex = env!("LUS_COMPILER_IDENTITY");
    let mut bytes = [0u8; 32];
    for (at, byte) in bytes.iter_mut().enumerate() {
        *byte = hex
            .get(2 * at..2 * at + 2)
            .and_then(|digits| u8::from_str_radix(digits, 16).ok())
            .unwrap_or(0);
    }
    let mut hasher = Hasher::new("luminus cache 1 compiler");
    hasher.hash(&Hash(bytes)).u32(VERSION);
    hasher.finish_hash()
}

/// Whether the cache checks what it keeps instead of taking it.
pub fn verifies() -> bool {
    config().is_some_and(|config| config.store.mode == lus_cache::Mode::Verify)
}

/// What the environment asks of the cache, read once. The cache is on when
/// `LUS_CACHE` says `on` or `verify`, or `LUS_CACHE_DIR` names a directory.
struct Config {
    store: lus_cache::Config,
    debug: bool,
}

fn config() -> Option<&'static Config> {
    static CONFIG: OnceLock<Option<Config>> = OnceLock::new();
    CONFIG
        .get_or_init(|| {
            let named = std::env::var_os("LUS_CACHE_DIR").is_some_and(|dir| !dir.is_empty());
            let default = if named {
                lus_cache::Mode::On
            } else {
                lus_cache::Mode::Off
            };
            let store = lus_cache::Config::from_env(identity(), default);
            if store.mode == lus_cache::Mode::Off {
                return None;
            }
            Some(Config {
                store,
                debug: std::env::var_os("LUS_CACHE_DEBUG").is_some(),
            })
        })
        .as_ref()
}

fn debug() -> bool {
    config().is_some_and(|config| config.debug)
}

fn say() -> bool {
    config().is_some_and(|config| config.store.say)
}

thread_local! {
    /// The store of this thread, opened the first time it is asked.
    static STORE: RefCell<Option<Option<lus_cache::Store>>> = const { RefCell::new(None) };
}

/// Runs `work` on the store of this thread, when there is one.
pub fn with_store<T>(work: impl FnOnce(&lus_cache::Store) -> T) -> Option<T> {
    let config = config()?;
    STORE.with(|store| {
        let mut store = store.borrow_mut();
        let opened = store.get_or_insert_with(|| lus_cache::Store::open(&config.store));
        opened.as_ref().map(work)
    })
}

// ---- the store -------------------------------------------------------------

/// The rows kept under a key, oldest first, each with its id to mark used.
fn rows(table: lus_cache::Table, key: &Hash) -> Vec<lus_cache::Row> {
    with_store(|store| store.rows(table, key)).unwrap_or_default()
}

// ---- what an entry holds ------------------------------------------------------

/// How a kept term names a thing outside itself.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Ref {
    /// A thing of the run, by its slot in the entry's reads.
    Slot(u32),
    /// A thing the statement made: its kind and its place among the things
    /// of its kind the statement made.
    Own(u8, u32),
    /// A name, by its text.
    Name(String),
}

lus_image::image_enum!(Ref { 0 = Slot(a0), 1 = Own(a0, a1), 2 = Name(a0) });

/// The body of one definition, as a later run takes it.
#[derive(Clone, Debug)]
pub(crate) struct Entry {
    reads: Reads,
    /// The shape of the type the body was checked against, and the slots of
    /// what it names, when its global was declared before the body.
    expected: Option<(Hash, Vec<u32>)>,
    piece: Piece,
    outside: Vec<Ref>,
    body: u32,
    ty: Option<u32>,
    levels: u32,
    edges: Vec<(Ref, Ref, bool)>,
    fuels: Vec<i64>,
    passes: Option<Passes>,
    types: Vec<TypeOut>,
    ctors: Vec<CtorOut>,
}

lus_image::image_struct!(Entry {
    reads,
    expected,
    piece,
    outside,
    body,
    ty,
    levels,
    edges,
    fuels,
    passes,
    types,
    ctors
});

/// A type former a statement made, with the places in the piece of its
/// telescopes.
#[derive(Clone, Debug)]
pub(crate) struct TypeOut {
    name: String,
    params: u32,
    indices: u32,
    level: Ref,
    class: Option<lus_core::ids::Class>,
    tagged: Option<u32>,
    of_item: bool,
    is_pub: bool,
}

lus_image::image_struct!(TypeOut {
    name,
    params,
    indices,
    level,
    class,
    tagged,
    of_item,
    is_pub
});

/// A constructor a statement made: its type by its place among the types
/// the statement made, and the places in the piece of its fields and of the
/// indices of its result.
#[derive(Clone, Debug)]
pub(crate) struct CtorOut {
    name: String,
    sym: String,
    type_con: u32,
    fields: u32,
    result: u32,
    result_len: u32,
    everywhere: bool,
    is_pub: bool,
}

lus_image::image_struct!(CtorOut {
    name,
    sym,
    type_con,
    fields,
    result,
    result_len,
    everywhere,
    is_pub
});

/// What the passes found of a body: the kind of its global, whether it may
/// not end, whether it is an action, and the marks of its bindings and
/// loops, by the place of their ops in the piece.
#[derive(Clone, Debug)]
pub(crate) struct Passes {
    /// Whether the passes ran over each part as the elaborator left it, or
    /// over the run once it ended: the two may read a definition apart,
    /// so what one found is taken only by the same.
    per_part: bool,
    reads: Reads,
    erased: lus_core::check::Kind,
    may_not_end: bool,
    action: bool,
    lets: Vec<(u32, lus_core::ids::Mark)>,
    loops: Vec<(u32, Vec<lus_core::ids::Mark>)>,
}

lus_image::image_struct!(Passes {
    per_part,
    reads,
    erased,
    may_not_end,
    action,
    lets,
    loops
});

/// What the passes found of a body taken from an entry, by the ids it has in
/// this run.
pub(crate) struct Taken {
    per_part: bool,
    reads: Reads,
    erased: lus_core::check::Kind,
    may_not_end: bool,
    action: bool,
    lets: Vec<(lus_core::ids::LetId, lus_core::ids::Mark)>,
    loops: Vec<(lus_core::ids::FixId, Vec<lus_core::ids::Mark>)>,
}

// ---- what the run knows of its statements ----------------------------------

/// The kinds of things a statement makes, in the order of [`Stmt::starts`].
#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Global = 0,
    TypeCon = 1,
    Ctor = 2,
    Level = 3,
}

/// One statement the run went through, with the ids of what it made.
struct Stmt {
    starts: [u32; 4],
    ends: [u32; 4],
}

/// The statement being elaborated.
struct Current {
    /// The module, the name of the item and the part of it the statement
    /// is: how an anchor finds what it made.
    name: String,
    hash: Hash,
    item: ItemRef,
    starts: [u32; 4],
    /// The file and the bytes of the statement.
    file: lus_diag::span::FileId,
    span: (u32, u32),
    tokens: Tokens,
    /// The tree of the statement and the place of its value in it, which
    /// the fuels of an entry are counted from.
    base: Option<(u32, u32)>,
}

/// A body being elaborated, with what the run held when it began.
struct Recording {
    levels: u32,
    edges: u32,
    globals: u32,
    type_cons: u32,
    ctors: u32,
    expected: Option<(Hash, Vec<Entity>)>,
}

/// What a body read and made, kept until its statement ends: the terms are
/// read off the global then, as the statement left them.
struct Pending {
    item: ItemRef,
    starts: [u32; 4],
    type_cons: (u32, u32),
    ctors: (u32, u32),
    fuels: Vec<i64>,
    file: lus_diag::span::FileId,
    span: (u32, u32),
    tokens: Tokens,
    parts: Parts,
    expected: Option<(Hash, Vec<u32>)>,
    global: GlobalId,
    own_made: bool,
    levels: (u32, u32),
    edges: Vec<(LevelId, LevelId, bool)>,
}

/// What the run knows of the statements it went through, for the entries.
#[derive(Default)]
pub(crate) struct State {
    stmts: Vec<Stmt>,
    by_key: BTreeMap<String, usize>,
    owners: [Vec<(u32, u32)>; 4],
    keys: Vec<String>,
    current: Option<Current>,
    recording: Option<Recording>,
    pending: Option<Pending>,
    /// The bodies of statements that ended clean, by the key of their
    /// statement, written when the run ends: what the passes give a body
    /// after its statement, such as the evidence of a hole they decide, is
    /// in the entry then.
    finished: Vec<(Hash, Pending)>,
    taken: u32,
    elaborated: u32,
    written: u32,
    /// Time spent reading entries, checking their reads, and reading them
    /// back, for `LUS_CACHE_SAY`.
    timing: [std::time::Duration; 6],
    /// When the statement being elaborated began, and whether its body
    /// was taken.
    clock: Option<(std::time::Instant, bool)>,
    /// What a read finds of a thing a statement that ended made, once
    /// asked: that stays as it is, but for the global of an item whose
    /// definition comes later, forgotten when the definition ends, and the
    /// declarations, forgotten when the passes mark actions.
    pub(crate) values: RefCell<BTreeMap<(Of, Entity), Option<(Hash, Vec<Entity>)>>>,
    /// The shape of the type of each global a statement that ended made.
    pub(crate) type_shapes: RefCell<BTreeMap<GlobalId, Option<(Hash, Vec<Entity>)>>>,
    /// What a part of the table of builtins holds, by the version of the
    /// table and the module asking.
    pub(crate) tables: RefCell<BTreeMap<(String, u32, ModuleId), Option<(Hash, Vec<Entity>)>>>,
    /// Whether the attempts of the statement started from the fuels of an
    /// entry, and whether those fuels turned out not to hold.
    preset: bool,
    wrong: bool,
    /// The entries of the statement being elaborated, once read.
    entries: Option<Rc<Vec<Entry>>>,
    /// The reads of the passes over each global whose statement wrote an
    /// entry, when they found nothing wrong.
    passed: BTreeMap<GlobalId, Reads>,
    /// What the passes found of each body taken from an entry, to write in
    /// place of passing it; and that of the statement being elaborated.
    taken_passes: BTreeMap<GlobalId, Taken>,
    loaded_passes: Option<Taken>,
    passes_skipped: u32,
    /// The decisions of holes made in this run, to write with the entries.
    decisions: Vec<(Hash, Vec<u8>)>,
    /// Whether the store held entries when the run began: a run that checks
    /// again, where a statement elaborated again is likely to be elaborated
    /// once more, so its decisions are worth what keeping them costs.
    pub(crate) again: bool,
    /// Whether the passes running now run over a part as the elaborator
    /// left it.
    per_part: bool,
    /// The same, for the passes that noted their reads for each global.
    passed_per_part: BTreeMap<GlobalId, bool>,
    /// The modules each module reaches, once asked.
    pub(crate) reaches: RefCell<BTreeMap<ModuleId, Rc<BTreeSet<ModuleId>>>>,
    refused: BTreeMap<&'static str, u32>,
}

impl State {
    /// A state when `LUS_CACHE_DIR` names a directory, and `LUS_READS`
    /// does not ask for the reads of every statement, which share the same
    /// notes.
    pub(crate) fn from_env() -> Option<Box<State>> {
        let again = with_store(|store| store.has_rows(lus_cache::Table::Statement))?;
        if std::env::var_os("LUS_READS").is_some() {
            return None;
        }
        Some(Box::new(State {
            again,
            ..State::default()
        }))
    }

    fn refuse(&mut self, why: &'static str) {
        *self.refused.entry(why).or_insert(0) += 1;
    }

    /// The key of the thing of `kind` at `index` in this run: the module,
    /// name and part of the statement that made it, and its place among
    /// those of its kind it made.
    fn key_of(&self, kind: Kind, index: u32) -> (String, u32) {
        if let Some(current) = &self.current
            && index >= current.starts[kind as usize]
        {
            return (current.name.clone(), index - current.starts[kind as usize]);
        }
        match self.owners[kind as usize].get(index as usize) {
            Some(&(stmt, local)) if stmt != u32::MAX => (
                self.keys.get(stmt as usize).cloned().unwrap_or_default(),
                local,
            ),
            _ => (String::new(), index),
        }
    }

    /// How an anchor finds a thing a statement made.
    pub(crate) fn anchor_key(&self, entity: Entity) -> Option<(String, u32)> {
        let (kind, index) = match entity {
            Entity::Global(id) => (Kind::Global, id.index()),
            Entity::TypeCon(id) => (Kind::TypeCon, id.index()),
            Entity::Ctor(id) => (Kind::Ctor, id.index()),
            Entity::Level(id) => (Kind::Level, id.index()),
            Entity::Module(_) | Entity::Item(_) | Entity::Decided(_) => return None,
        };
        Some(self.key_of(kind, index))
    }

    /// The index in this run of the thing of `kind` with the key, when the
    /// run has it.
    pub(crate) fn resolve(&self, kind: Kind, stmt: &str, local: u32, count: u32) -> Option<u32> {
        let at = kind as usize;
        let (start, end) = if let Some(current) = self.current.as_ref().filter(|c| c.name == stmt) {
            (current.starts[at], count)
        } else if stmt.is_empty() {
            (
                0,
                self.stmts.first().map_or(count, |first| first.starts[at]),
            )
        } else {
            let found = self.stmts.get(*self.by_key.get(stmt)?)?;
            (found.starts[at], found.ends[at])
        };
        let index = start.checked_add(local)?;
        (index < end).then_some(index)
    }

    /// Whether what a read finds of a thing stays as it is: the thing was
    /// made by a statement that ended.
    pub(crate) fn final_entity(&self, entity: Entity) -> bool {
        let Some(current) = &self.current else {
            return true;
        };
        let (kind, index) = match entity {
            Entity::Global(id) => (Kind::Global, id.index()),
            Entity::TypeCon(id) => (Kind::TypeCon, id.index()),
            Entity::Ctor(id) => (Kind::Ctor, id.index()),
            Entity::Level(id) => (Kind::Level, id.index()),
            Entity::Module(_) | Entity::Item(_) | Entity::Decided(_) => return true,
        };
        index < current.starts[kind as usize]
    }
}

/// A length as an id count. A run never makes `u32::MAX` of anything, so
/// the saturation is never reached; it only keeps this total.
fn count_of(len: usize) -> u32 {
    u32::try_from(len).unwrap_or(u32::MAX)
}

fn counts(ctx: &Ctx<'_, '_>) -> [u32; 4] {
    let signature = ctx.cx().signature();
    [
        signature.global_count(),
        signature.type_con_count(),
        signature.ctor_count(),
        ctx.levels().level_count(),
    ]
}

/// The module, the name of the item and whether the statement is the
/// item's forward declaration.
fn statement_name(ctx: &Ctx<'_, '_>, item: ItemRef, stmt: StmtId) -> (String, &'static str) {
    let session = ctx.session();
    let module = session.name_of(item.module);
    let found = session.items(item.module).get(item.index as usize);
    let name = found.map_or("", |found| session.interner.get(found.name.sym));
    let part = match found {
        Some(found) if found.declaration == Some(stmt) => "decl",
        _ => "def",
    };
    (format!("{module}.{name}/{part}"), part)
}

/// The decided holes the table of the library holds by their ids, each by
/// a name of its place in the table.
pub(crate) fn equations(ctx: &Ctx<'_, '_>) -> Vec<(String, Option<lus_core::ids::DecidedId>)> {
    let equations = &ctx.cx().signature().builtins().equations();
    let mut found = vec![
        ("lt_yes".to_string(), equations.lt_yes),
        ("lt_no".to_string(), equations.lt_no),
        ("eq_no".to_string(), equations.eq_no),
    ];
    for (at, miss) in equations.misses.iter().enumerate() {
        found.push((format!("miss {at}"), *miss));
    }
    found
}

/// The shape of a term and the things it names.
fn shape_of(ctx: &Ctx<'_, '_>, term: TermId) -> Option<(Hash, Vec<Entity>)> {
    let text = |name| values::name_text(ctx, name);
    let known = |id| values::identified(ctx, id);
    let mut export = Export::new(ctx.cx().store(), &text, &known);
    let at = export.term(term).ok()?;
    let named = export
        .outside_list()
        .iter()
        .filter_map(|outside| values::entity_of(*outside))
        .collect();
    Some((export.hash_of(at), named))
}

// ---- statements --------------------------------------------------------------

/// Starts the statement `stmt` of `item`.
pub(crate) fn begin_statement(ctx: &mut Ctx<'_, '_>, item: ItemRef, stmt: StmtId) {
    if ctx.cache().is_none() {
        return;
    }
    let (name, part) = statement_name(ctx, item, stmt);
    let own = own_name_span(ctx, stmt);
    let (text, file, span) = ctx
        .session()
        .module(item.module)
        .zip(ctx.ast())
        .map(|(module, ast)| {
            let span = ast.stmt_span(stmt);
            let source = ctx.session().sources.text(module.file);
            let text = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("")
                .to_string();
            (text, module.file, (span.start, span.end))
        })
        .unwrap_or_else(|| (String::new(), lus_diag::span::FileId::new(0), (0, 0)));
    let own =
        own.and_then(|(start, end)| Some((start.checked_sub(span.0)?, end.checked_sub(span.0)?)));
    let (hash, tokens) = key::statement_key(&text, own, part);
    let starts = counts(ctx);
    let base = match ctx.stmt(stmt) {
        lus_syntax::ast::Stmt::Def {
            value: Some(value), ..
        } => Some(ctx.written(value).parts()),
        _ => None,
    };
    if let Some(state) = ctx.cache_mut() {
        state.current = Some(Current {
            name,
            hash,
            item,
            starts,
            file,
            span,
            tokens,
            base,
        });
        state.pending = None;
        state.recording = None;
        state.preset = false;
        state.wrong = false;
        state.entries = None;
        state.clock = Some((std::time::Instant::now(), false));
    }
}

/// The bytes of the name a statement gives its item, in its file.
fn own_name_span(ctx: &Ctx<'_, '_>, stmt: StmtId) -> Option<(u32, u32)> {
    match ctx.stmt(stmt) {
        lus_syntax::ast::Stmt::Extern { name, .. } | lus_syntax::ast::Stmt::Def { name, .. } => {
            Some((name.span.start, name.span.end))
        }
        _ => None,
    }
}

/// Ends the statement begun, and keeps its entry when it holds one and the
/// statement left nothing an entry cannot hold.
pub(crate) fn end_statement(ctx: &mut Ctx<'_, '_>, clean: bool, fuels: &[SourceExpr]) {
    let ends = counts(ctx);
    let relative = ctx.cache().and_then(|state| relative_fuels(state, fuels));
    let item_global = ctx
        .cache()
        .and_then(|state| state.current.as_ref())
        .and_then(|current| ctx.global_of_item(current.item));
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    if state.recording.take().is_some() {
        read_set::finish();
    }
    if let Some((began, taken)) = state.clock.take() {
        state.timing[if taken { 4 } else { 5 }] += began.elapsed();
    }
    let pending = state.pending.take();
    let loaded_passes = state.loaded_passes.take();
    let Some(current) = state.current.take() else {
        return;
    };
    if let Some(taken) = loaded_passes
        && let Some(global) = item_global
    {
        state.taken_passes.insert(global, taken);
    }
    // The global of an item declared before its definition gets its body
    // here: what was kept of it is read again.
    if let Some(global) = item_global {
        state
            .values
            .borrow_mut()
            .retain(|(_, entity), _| *entity != Entity::Global(global));
        state.type_shapes.borrow_mut().remove(&global);
    }
    match (pending, relative) {
        (Some(mut pending), Some(fuels)) if clean => {
            pending.fuels = fuels;
            state.finished.push((current.hash, pending));
        }
        (Some(_), None) => state.refuse("fuels of another tree"),
        (Some(_), _) => state.refuse("not clean"),
        (None, _) => {}
    }
    let stmt = count_of(state.keys.len());
    for kind in [Kind::Global, Kind::TypeCon, Kind::Ctor, Kind::Level] {
        let at = kind as usize;
        let owners = &mut state.owners[at];
        // What the run made outside every statement is known by its place.
        while count_of(owners.len()) < current.starts[at] {
            owners.push((u32::MAX, 0));
        }
        for index in current.starts[at].max(count_of(owners.len()))..ends[at] {
            owners.push((stmt, index - current.starts[at]));
        }
    }
    state.by_key.insert(current.name.clone(), state.stmts.len());
    state.keys.push(current.name);
    state.stmts.push(Stmt {
        starts: current.starts,
        ends,
    });
}

/// The entries kept under the key of the statement being elaborated, read
/// once.
fn entries_of(ctx: &mut Ctx<'_, '_>) -> Option<Rc<Vec<Entry>>> {
    let state = ctx.cache_mut()?;
    if let Some(found) = &state.entries {
        return Some(found.clone());
    }
    let hash = state.current.as_ref()?.hash;
    let found: Vec<Entry> = rows(lus_cache::Table::Statement, &hash)
        .iter()
        .filter_map(|row| {
            let mut reader = Reader::new(&row.bytes);
            let version = u32::get(&mut reader).ok()?;
            if version != VERSION {
                return None;
            }
            let entry = Entry::get(&mut reader).ok()?;
            (reader.left() == 0).then_some(entry)
        })
        .collect();
    let found = Rc::new(found);
    state.entries = Some(found.clone());
    Some(found)
}

/// The fuels of a statement counted from the place of its value, or `None`
/// for one of another tree.
fn relative_fuels(state: &State, fuels: &[SourceExpr]) -> Option<Vec<i64>> {
    let (tree, base) = state.current.as_ref()?.base?;
    let mut found = Vec::with_capacity(fuels.len());
    for fuel in fuels {
        let (module, expr) = fuel.parts();
        if module != tree {
            return None;
        }
        found.push(i64::from(expr) - i64::from(base));
    }
    found.sort_unstable();
    Some(found)
}

/// The binding under which an entry holds now: its reads, then the type its
/// body was checked against, then every slot its terms name.
fn holds(
    ctx: &Ctx<'_, '_>,
    closed: &mut Table,
    entry: &Entry,
    expected: Option<&(Hash, Vec<Entity>)>,
) -> Result<slots::Binding, String> {
    let state = ctx.cache().ok_or_else(String::new)?;
    let here = Entity::Module(ctx.module());
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
    };
    let Some(mut binding) = slots::check(&entry.reads, &[here], &mut run) else {
        let why = slots::first_broken(&entry.reads, &[here], &mut run);
        return Err(why.unwrap_or_default());
    };
    match (&entry.expected, expected) {
        (None, None) => {}
        (Some((hash, outs)), Some((now, named)))
            if hash == now
                && outs.len() == named.len()
                && outs
                    .iter()
                    .zip(named)
                    .all(|(slot, entity)| binding.bind(*slot, *entity)) => {}
        _ => return Err("checked against another type".to_string()),
    }
    for reference in &entry.outside {
        if let Ref::Slot(slot) = reference
            && binding.get(*slot).is_none()
        {
            return Err("a term names a slot no read binds".to_string());
        }
    }
    Ok(binding)
}

/// The fuels an entry of the statement being elaborated ended with, when
/// it has fuels and all its reads hold: the attempts start from them.
pub(crate) fn fuels_to_try(ctx: &mut Ctx<'_, '_>, closed: &mut Table) -> Option<Vec<SourceExpr>> {
    let state = ctx.cache()?;
    let current = state.current.as_ref()?;
    let (tree, base) = current.base?;
    let entries = entries_of(ctx)?;
    let here = Entity::Module(ctx.module());
    let state = ctx.cache()?;
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
    };
    let found = entries.iter().find(|entry| {
        !entry.fuels.is_empty() && slots::check(&entry.reads, &[here], &mut run).is_some()
    })?;
    let mut fuels = Vec::with_capacity(found.fuels.len());
    for at in &found.fuels {
        let expr = u32::try_from(i64::from(base) + at).ok()?;
        fuels.push(SourceExpr::from_parts(tree, expr));
    }
    if let Some(state) = ctx.cache_mut() {
        state.preset = true;
    }
    Some(fuels)
}

/// Whether the fuels an entry gave the attempts did not lead to a body,
/// once: the attempts then start again as with no entry.
pub(crate) fn fuels_were_wrong(ctx: &mut Ctx<'_, '_>) -> bool {
    let Some(state) = ctx.cache_mut() else {
        return false;
    };
    let wrong = state.wrong;
    state.wrong = false;
    if wrong {
        state.preset = false;
    }
    wrong
}

/// What an entry gave a definition: its body and, when no type was written,
/// its type.
pub(crate) struct Loaded {
    pub(crate) body: TermId,
    pub(crate) ty: Option<TermId>,
}

/// Before the body of the definition of `item` is elaborated, with the
/// global its declaration made when there is one: the body of a valid
/// entry, read into the run, or `None`, and then the reads of the body are
/// noted from here on.
pub(crate) fn before_body(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    item: ItemRef,
    expected: Option<GlobalId>,
) -> Option<Loaded> {
    let state = ctx.cache()?;
    let current = state.current.as_ref()?;
    if current.item != item || ctx.lowered().is_some() {
        return None;
    }
    let expected_shape = match expected {
        Some(global) => {
            let ty = ctx.cx().signature().global(global)?.ty;
            Some(shape_of(ctx, ty)?)
        }
        None => None,
    };
    let clock = std::time::Instant::now();
    let entries = entries_of(ctx)?;
    let read_time = clock.elapsed();
    if debug() && entries.is_empty() {
        eprintln!("cache: {}: no entry", current_name(ctx));
    }
    let mut chosen = None;
    let fuels_now = relative_fuels(ctx.cache()?, &ctx.fuelled_sites());
    for entry in entries.iter() {
        if Some(&entry.fuels) != fuels_now.as_ref() {
            continue;
        }
        match holds(ctx, closed, entry, expected_shape.as_ref()) {
            Ok(binding) => {
                chosen = Some((entry.clone(), binding));
                break;
            }
            Err(why) => {
                if debug() {
                    eprintln!("cache: {}: {why}", current_name(ctx));
                }
            }
        }
    }
    let checked_time = clock.elapsed() - read_time;
    if let Some(state) = ctx.cache_mut() {
        state.timing[0] += read_time;
        state.timing[1] += checked_time;
    }
    if let Some((entry, binding)) = chosen {
        let clock = std::time::Instant::now();
        let loaded = load(ctx, &entry, &binding);
        if let Some(state) = ctx.cache_mut() {
            state.timing[2] += clock.elapsed();
        }
        match loaded {
            Some(loaded) => {
                if let Some(state) = ctx.cache_mut() {
                    state.taken += 1;
                    if let Some((_, taken)) = &mut state.clock {
                        *taken = true;
                    }
                }
                return Some(loaded);
            }
            None if debug() => eprintln!("cache: {}: not read back", current_name(ctx)),
            None => {}
        }
    }
    let [globals, type_cons, ctors, levels] = counts(ctx);
    let edges = ctx.levels().edge_count();
    let state = ctx.cache_mut()?;
    if state.preset {
        // The fuels came from an entry that is not taken.
        state.wrong = true;
        return None;
    }
    state.recording = Some(Recording {
        levels,
        edges,
        globals,
        type_cons,
        ctors,
        expected: expected_shape,
    });
    read_set::start();
    None
}

fn current_name(ctx: &Ctx<'_, '_>) -> String {
    ctx.cache()
        .and_then(|state| state.current.as_ref())
        .map_or_else(String::new, |current| current.name.clone())
}

/// The id in this run of a thing an entry names, under its binding.
fn resolved(
    binding: &slots::Binding,
    starts: [u32; 4],
    limits: [u32; 4],
    reference: &Ref,
) -> Option<u32> {
    match reference {
        Ref::Slot(slot) => match binding.get(*slot)? {
            Entity::Global(id) => Some(id.index()),
            Entity::TypeCon(id) => Some(id.index()),
            Entity::Ctor(id) => Some(id.index()),
            Entity::Level(id) => Some(id.index()),
            Entity::Decided(id) => Some(id.index()),
            Entity::Module(_) | Entity::Item(_) => None,
        },
        Ref::Own(kind, local) => {
            let at = *kind as usize;
            let index = starts.get(at)?.checked_add(*local)?;
            (index < *limits.get(at)?).then_some(index)
        }
        Ref::Name(_) => Some(0),
    }
}

/// Reads an entry into the run: its terms, its levels and their
/// constraints.
fn load(ctx: &mut Ctx<'_, '_>, entry: &Entry, binding: &slots::Binding) -> Option<Loaded> {
    let state = ctx.cache()?;
    let current = state.current.as_ref()?;
    let starts = current.starts;
    let [globals, type_cons, ctors, levels] = counts(ctx);
    // A function that declares its global as its signature is read gets
    // it right after the piece is read back, at the next id: the body and
    // the type may name it. The levels the body made come after those the
    // run has now.
    let limits = [
        globals + u32::from(entry.ty.is_some()),
        type_cons + count_of(entry.types.len()),
        ctors + count_of(entry.ctors.len()),
        levels + entry.levels,
    ];
    let mut outside = Vec::with_capacity(entry.outside.len());
    let mut names = Vec::new();
    for reference in &entry.outside {
        if let Ref::Name(text) = reference {
            names.push((outside.len(), text.clone()));
        }
        outside.push(resolved(binding, starts, limits, reference)?);
    }
    let mut edges = Vec::with_capacity(entry.edges.len());
    for (from, to, strict) in &entry.edges {
        edges.push((
            resolved(binding, starts, limits, from)?,
            resolved(binding, starts, limits, to)?,
            *strict,
        ));
    }
    let mut type_levels = Vec::with_capacity(entry.types.len());
    for made in &entry.types {
        type_levels.push(resolved(binding, starts, limits, &made.level)?);
    }
    // Each place of the statement gets one origin, where the statement
    // stands now.
    let (start, tokens) = (current.span.0, current.tokens.clone());
    for (at, text) in names {
        outside[at] = ctx.made_name(&text).0;
    }
    for _ in 0..entry.levels {
        ctx.fresh_level();
    }
    for (from, to, strict) in edges {
        let (from, to) = (LevelId::new(from), LevelId::new(to));
        let added = if strict {
            ctx.levels_mut().add_lt(from, to, Origin::CHECKER)
        } else {
            ctx.levels_mut().add_le(from, to, Origin::CHECKER)
        };
        added.ok()?;
    }
    let mut origins: BTreeMap<(u32, u32), Origin> = BTreeMap::new();
    for (_, place) in &entry.piece.places {
        if !origins.contains_key(place) {
            let (from, to) = tokens.span(*place)?;
            let span = lus_diag::span::Span {
                start: start.checked_add(from)?,
                end: start.checked_add(to)?,
            };
            origins.insert(*place, ctx.origin_of_span(span));
        }
    }
    let imported = ctx
        .cx_mut()
        .store_mut()
        .import_placed(&entry.piece, &outside, &mut |place| {
            origins.get(&place).copied().unwrap_or(Origin::CHECKER)
        })
        .ok()?;
    if !entry.types.is_empty()
        && make_types(ctx, entry, &imported, (type_cons, ctors), &type_levels).is_none()
    {
        return None;
    }
    if let Some(passes) = &entry.passes {
        let made = |op: u32| imported.made.get(op as usize).copied();
        let taken = Taken {
            per_part: passes.per_part,
            reads: passes.reads.clone(),
            erased: passes.erased,
            may_not_end: passes.may_not_end,
            action: passes.action,
            lets: passes
                .lets
                .iter()
                .filter_map(|(op, mark)| Some((lus_core::ids::LetId::new(made(*op)?), *mark)))
                .collect(),
            loops: passes
                .loops
                .iter()
                .filter_map(|(op, marks)| {
                    Some((lus_core::ids::FixId::new(made(*op)?), marks.clone()))
                })
                .collect(),
        };
        if let Some(state) = ctx.cache_mut() {
            state.loaded_passes = Some(taken);
        }
    }
    Some(Loaded {
        body: imported.term(entry.body),
        ty: entry.ty.map(|ty| imported.term(ty)),
    })
}

/// Makes again the type formers and constructors of an entry, at the ids
/// its piece named them by, and says what the elaborator knows of them, as
/// a `type` does.
fn make_types(
    ctx: &mut Ctx<'_, '_>,
    entry: &Entry,
    imported: &lus_core::store::portable::Imported,
    (first_type, first_ctor): (u32, u32),
    levels: &[u32],
) -> Option<()> {
    let state = ctx.cache()?;
    let mut syms = Vec::with_capacity(entry.ctors.len());
    for made in &entry.ctors {
        syms.push(ctx.session().interner.find(&made.sym)?);
    }
    let module = ctx.module();
    let item = state.current.as_ref()?.item;
    for (at, (made, level)) in entry.types.iter().zip(levels).enumerate() {
        let name = ctx.made_name(&made.name);
        let id = ctx
            .cx_mut()
            .signature_mut()
            .add_type_con(lus_core::signature::TypeConDecl {
                name,
                params: imported.telescope(made.params),
                indices: imported.telescope(made.indices),
                level: LevelId::new(*level),
                class: made.class,
                ctors: Vec::new(),
                tagged: None,
            });
        if id.index() != first_type + count_of(at) {
            return None;
        }
        if let Some(width) = made.tagged {
            ctx.cx_mut()
                .signature_mut()
                .set_type_con_tagged(id, width)
                .ok()?;
        }
    }
    for (at, made) in entry.ctors.iter().enumerate() {
        let name = ctx.made_name(&made.name);
        let visible = if made.everywhere {
            lus_core::signature::Visible::Everywhere
        } else {
            lus_core::signature::Visible::Module(module.index())
        };
        let id = ctx
            .cx_mut()
            .signature_mut()
            .add_ctor(lus_core::signature::CtorDecl {
                name,
                type_con: TypeConId::new(first_type + made.type_con),
                fields: imported.telescope(made.fields),
                result_indices: imported.list(made.result, made.result_len),
                number: 0,
                visible,
            })
            .ok()?;
        if id.index() != first_ctor + count_of(at) {
            return None;
        }
    }
    for (at, made) in entry.types.iter().enumerate() {
        let type_con = TypeConId::new(first_type + count_of(at));
        let infos: Vec<crate::ctx::CtorInfo> = entry
            .ctors
            .iter()
            .zip(&syms)
            .enumerate()
            .filter(|(_, (ctor, _))| ctor.type_con == count_of(at))
            .map(|(number, (ctor, sym))| crate::ctx::CtorInfo {
                sym: *sym,
                ctor: CtorId::new(first_ctor + count_of(number)),
                is_pub: ctor.is_pub,
            })
            .collect();
        crate::inductive::builtins(ctx, type_con, &infos).ok()?;
        ctx.declare_type(
            type_con,
            made.of_item.then_some(item),
            crate::ctx::TypeInfo {
                module,
                is_pub: made.is_pub,
                ctors: infos,
            },
        );
    }
    Some(())
}

/// Whether a thing of the run was made by the statement that began with
/// the counts `starts`.
fn made_since(starts: [u32; 4], entity: Entity) -> bool {
    match entity {
        Entity::Global(id) => id.index() >= starts[Kind::Global as usize],
        Entity::TypeCon(id) => id.index() >= starts[Kind::TypeCon as usize],
        Entity::Ctor(id) => id.index() >= starts[Kind::Ctor as usize],
        Entity::Level(id) => id.index() >= starts[Kind::Level as usize],
        Entity::Module(_) | Entity::Item(_) | Entity::Decided(_) => false,
    }
}

/// Writes the reads noted into a record: the names first, so that the
/// things they reach have slots, then the values, each once its thing has a
/// slot when it can.
fn record_reads(recorder: &mut Recorder<'_>, reads: Vec<Read>, own: Option<GlobalId>) {
    let mut values = Vec::new();
    let mut tables = Vec::new();
    for read in reads {
        match read {
            Read::Name {
                member,
                module,
                name,
                answer,
            } => {
                let answer = answer.map(|(module, place)| {
                    if place == u32::MAX {
                        Entity::Module(ModuleId::new(module))
                    } else {
                        Entity::Item(ItemRef {
                            module: ModuleId::new(module),
                            index: place,
                        })
                    }
                });
                recorder.name(member, ModuleId::new(module), &name, answer);
            }
            Read::Decl(id) => values.push((Of::Decl, Entity::Global(id))),
            Read::Body(id) if Some(id) != own => values.push((Of::Body, Entity::Global(id))),
            Read::HasBody(id) if Some(id) != own => values.push((Of::Has, Entity::Global(id))),
            Read::TypeCon(id) => values.push((Of::TypeCon, Entity::TypeCon(id))),
            Read::Ctor(id) => values.push((Of::Ctor, Entity::Ctor(id))),
            Read::Derived("closed", id) if Some(id) != own => {
                values.push((Of::Closed, Entity::Global(id)));
            }
            Read::Derived("info", id) if Some(id) != own => {
                values.push((Of::Info, Entity::Global(id)));
            }
            Read::Table(name) => tables.push(name.to_string()),
            Read::Builtin(at) => {
                if let Some(known) = Known::ALL.get(at as usize) {
                    tables.push(format!("builtin {}", known.name()));
                }
            }
            Read::Body(_) | Read::HasBody(_) => {}
            Read::Derived(table, id) => {
                // A table this record cannot check, or a read of the
                // reader's own global, which is what it keeps.
                if table != "closed" && table != "info" || Some(id) != own {
                    recorder.lose();
                }
            }
        }
    }
    for name in tables {
        recorder.table(&name);
    }
    // A value whose thing a read before it names goes first, so that fewer
    // things are found by anchors.
    let mut left = values;
    while !left.is_empty() {
        let before = left.len();
        let mut later = Vec::new();
        for (of, entity) in left {
            if recorder.bound(entity).is_some() {
                recorder.value(of, entity);
            } else {
                later.push((of, entity));
            }
        }
        if later.len() == before {
            let (of, entity) = later.remove(0);
            recorder.value(of, entity);
        }
        left = later;
    }
}

/// After the body of the definition of `item` is elaborated into `body`
/// for `global`, with its type when none was written: the entry the
/// statement will write if it ends with nothing an entry cannot hold.
pub(crate) fn after_body(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    global: GlobalId,
    _body: TermId,
    _ty: Option<TermId>,
) {
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let Some(recording) = state.recording.take() else {
        return;
    };
    let reads = read_set::finish();
    let [globals, type_cons, ctors, levels] = counts(ctx);
    let made_globals = globals - recording.globals;
    // A function written with its signature declares its global as the
    // signature is read, before its body: an entry then holds its type.
    let own_made = global.index() >= recording.globals;
    if made_globals != u32::from(own_made) {
        if let Some(state) = ctx.cache_mut() {
            state.refuse("makes globals");
        }
        return;
    }
    let Some(state) = ctx.cache() else {
        return;
    };
    let Some(current) = state.current.as_ref() else {
        return;
    };
    let starts = current.starts;
    let (item, file, span, tokens) = (
        current.item,
        current.file,
        current.span,
        current.tokens.clone(),
    );
    // A name of the table the statement gave itself is read of what it
    // made: no earlier statement answers for it.
    let own_builtin = |read: &Read| match read {
        Read::Builtin(at) => Known::ALL.get(*at as usize).is_some_and(|known| {
            ctx.cx()
                .signature()
                .builtins()
                .found(*known)
                .is_some_and(|found| {
                    let entity = match found {
                        lus_core::library::Found::Global(id) => Entity::Global(id),
                        lus_core::library::Found::Type(id) => Entity::TypeCon(id),
                        lus_core::library::Found::Ctor(id) => Entity::Ctor(id),
                    };
                    made_since(starts, entity)
                })
        }),
        _ => false,
    };
    let reads: Vec<Read> = reads
        .into_iter()
        .filter(|read| !own_builtin(read))
        .collect();
    let own = move |entity: Entity| made_since(starts, entity);
    let here = Entity::Module(ctx.module());
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
    };
    let mut recorder = Recorder::new(&mut run, &[here], &own);
    record_reads(&mut recorder, reads, Some(global));
    let expected = recording
        .expected
        .as_ref()
        .map(|(hash, named)| (*hash, recorder.outs(named)));
    let parts = recorder.into_parts();
    let edges: Vec<(LevelId, LevelId, bool)> = ctx
        .levels()
        .edges()
        .get(recording.edges as usize..)
        .unwrap_or(&[])
        .iter()
        .map(|edge| (edge.from, edge.to, edge.strict))
        .collect();
    let pending = Pending {
        item,
        starts,
        type_cons: (recording.type_cons, type_cons),
        ctors: (recording.ctors, ctors),
        fuels: Vec::new(),
        file,
        span,
        tokens,
        parts,
        expected,
        global,
        own_made,
        levels: (recording.levels, levels),
        edges,
    };
    if let Some(state) = ctx.cache_mut() {
        state.elaborated += 1;
        state.pending = Some(pending);
    }
}

/// Writes the entries of the bodies the run elaborated, as the run leaves
/// them.
pub(crate) fn finish_run(ctx: &mut Ctx<'_, '_>, info: &lus_core::check::CheckInfo) {
    let clock = std::time::Instant::now();
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let finished = std::mem::take(&mut state.finished);
    let decisions = std::mem::take(&mut state.decisions);
    let mut rows = Vec::new();
    for (hash, pending) in finished {
        let Some(entry) = entry_of(ctx, info, pending) else {
            continue;
        };
        let mut writer = Writer::new();
        VERSION.put(&mut writer);
        entry.put(&mut writer);
        match writer.finish() {
            Ok(bytes) => rows.push((hash, bytes)),
            Err(_) => {
                if let Some(state) = ctx.cache_mut() {
                    state.refuse("unwritable");
                }
            }
        }
    }
    let written = with_store(|store| {
        let mut write = store.write();
        for (hash, bytes) in &rows {
            write.row(lus_cache::Table::Statement, hash, bytes, &[]);
        }
        for (hash, bytes) in &decisions {
            write.row(lus_cache::Table::Hole, hash, bytes, &[]);
        }
        if write.commit() { rows.len() } else { 0 }
    })
    .unwrap_or(0);
    if let Some(state) = ctx.cache_mut() {
        state.written += count_of(written);
        state.timing[3] += clock.elapsed();
    }
}

/// How a term kept by the statement that began with `starts` and ended with
/// `ends` names a thing outside itself.
fn reference(
    recorder: &mut Recorder<'_>,
    ctx: &Ctx<'_, '_>,
    starts: [u32; 4],
    ends: [u32; 4],
    outside: Outside,
) -> Option<Ref> {
    let (kind, index) = match outside {
        Outside::Name(name) => return Some(Ref::Name(ctx.text_of(name))),
        Outside::Global(id) => (Kind::Global, id.index()),
        Outside::TypeCon(id) => (Kind::TypeCon, id.index()),
        Outside::Ctor(id) => (Kind::Ctor, id.index()),
        Outside::Level(id) => (Kind::Level, id.index()),
        Outside::Decided(id) => return recorder.refer(Entity::Decided(id)).map(Ref::Slot),
    };
    let at = kind as usize;
    if index >= starts[at] && index < ends[at] {
        return Some(Ref::Own(u8::try_from(at).ok()?, index - starts[at]));
    }
    recorder.refer(values::entity_of(outside)?).map(Ref::Slot)
}

/// The entry of a body whose statement ended clean: its terms read off its
/// global as the statement left them.
fn entry_of(
    ctx: &mut Ctx<'_, '_>,
    info: &lus_core::check::CheckInfo,
    pending: Pending,
) -> Option<Entry> {
    let decl = *ctx.cx().signature().global(pending.global)?;
    let body = decl.body_unnoted()?;
    let state = ctx.cache()?;
    let ends = state
        .owners
        .get(Kind::Global as usize)
        .and_then(|owners| owners.get(pending.global.index() as usize))
        .and_then(|&(stmt, _)| state.stmts.get(stmt as usize))
        .map_or_else(|| counts(ctx), |stmt| stmt.ends);
    let text = |name| values::name_text(ctx, name);
    let known = |id| values::identified(ctx, id);
    // A node keeps where it came from by the tokens of its statement it
    // stands for, so a statement moved in its file, or laid out anew, still
    // points right.
    let (file, (start, end)) = (pending.file, pending.span);
    let tokens = &pending.tokens;
    let place = |origin: Origin| {
        if origin.is_checker() {
            return None;
        }
        let loc = ctx.loc(origin);
        if loc.file != file || loc.span.start < start || loc.span.end > end {
            return None;
        }
        tokens.place(loc.span.start - start, loc.span.end - start)
    };
    let mut export = Export::new(ctx.cx().store(), &text, &known).with_places(&place);
    let made = export.term(body).and_then(|body| {
        let ty = if pending.own_made {
            Some(export.term(decl.ty)?)
        } else {
            None
        };
        Ok((body, ty))
    });
    let Ok((body_at, ty_at)) = made else {
        if let Some(state) = ctx.cache_mut() {
            state.refuse("an unknown in the body");
        }
        return None;
    };
    // The type formers and constructors the statement made, with their
    // telescopes in the piece.
    let mut types = Vec::new();
    let mut type_levels = Vec::new();
    for at in pending.type_cons.0..pending.type_cons.1 {
        let id = TypeConId::new(at);
        let decl = ctx.cx().signature().type_con(id)?.clone();
        let Some(info) = ctx.type_info(id) else {
            if debug() {
                eprintln!("cache: a type with no info");
            }
            return None;
        };
        type_levels.push(decl.level);
        types.push(TypeOut {
            name: ctx.text_of(decl.name),
            params: export.telescope(decl.params).ok()?,
            indices: export.telescope(decl.indices).ok()?,
            level: Ref::Name(String::new()),
            class: decl.class,
            tagged: decl.tagged,
            of_item: ctx.type_of_item(pending.item) == Some(id),
            is_pub: info.is_pub,
        });
    }
    let mut ctors = Vec::new();
    for at in pending.ctors.0..pending.ctors.1 {
        let id = CtorId::new(at);
        let decl = *ctx.cx().signature().ctor(id)?;
        let type_con = decl.type_con.index().checked_sub(pending.type_cons.0);
        let Some(type_con) = type_con.filter(|_| decl.type_con.index() < pending.type_cons.1)
        else {
            if debug() {
                eprintln!("cache: a constructor of a type made elsewhere");
            }
            return None;
        };
        let info = ctx.type_info(decl.type_con)?;
        let found = info.ctors.iter().find(|found| found.ctor == id)?;
        ctors.push(CtorOut {
            name: ctx.text_of(decl.name),
            sym: ctx.session().interner.get(found.sym).to_string(),
            type_con,
            fields: export.telescope(decl.fields).ok()?,
            result: export.list(decl.result_indices).ok()?,
            result_len: decl.result_indices.len,
            everywhere: decl.visible == lus_core::signature::Visible::Everywhere,
            is_pub: found.is_pub,
        });
    }
    // What the passes found of the body, when they found nothing wrong.
    let global = pending.global;
    let passes_reads = state.passed.get(&global).cloned();
    let per_part = state.passed_per_part.get(&global).copied().unwrap_or(false);
    let passes = passes_reads.map(|reads| Passes {
        per_part,
        reads,
        erased: info
            .erased
            .get(global.index() as usize)
            .copied()
            .unwrap_or_default(),
        may_not_end: info
            .may_not_end
            .get(global.index() as usize)
            .copied()
            .unwrap_or(false),
        action: ctx.cx().signature().is_action(global),
        lets: export
            .let_places()
            .into_iter()
            .filter_map(|(id, op)| {
                info.let_marks
                    .get(id.index() as usize)
                    .map(|mark| (op, *mark))
            })
            .collect(),
        loops: export
            .fix_places()
            .into_iter()
            .filter_map(|(id, op)| {
                info.loop_marks
                    .get(id.index() as usize)
                    .map(|marks| (op, marks.clone()))
            })
            .collect(),
    });
    let piece = export.finish();
    let starts = pending.starts;
    let own = move |entity: Entity| made_since(starts, entity);
    let mut run = Run {
        ctx,
        closed: None,
        state,
        info: None,
    };
    let mut recorder = Recorder::resume(&mut run, pending.parts, &own);
    let mut outside = Vec::with_capacity(piece.outside.len());
    for found in &piece.outside {
        outside.push(reference(&mut recorder, ctx, starts, ends, *found)?);
    }
    let mut edges = Vec::with_capacity(pending.edges.len());
    for (from, to, strict) in &pending.edges {
        edges.push((
            reference(&mut recorder, ctx, starts, ends, Outside::Level(*from))?,
            reference(&mut recorder, ctx, starts, ends, Outside::Level(*to))?,
            *strict,
        ));
    }
    for (made, level) in types.iter_mut().zip(type_levels) {
        made.level = reference(&mut recorder, ctx, starts, ends, Outside::Level(level))?;
    }
    let reads = recorder.finish();
    let Some(reads) = reads else {
        if let Some(state) = ctx.cache_mut() {
            state.refuse("a thing it read cannot be found again");
        }
        return None;
    };
    Some(Entry {
        reads,
        expected: pending.expected,
        piece,
        outside,
        body: body_at,
        ty: ty_at,
        levels: pending.levels.1 - pending.levels.0,
        edges,
        fuels: pending.fuels,
        passes,
        types,
        ctors,
    })
}

// ---- the passes ------------------------------------------------------------------

/// Whether the reads of the passes over `global` are to be noted: its
/// statement keeps an entry.
pub(crate) fn passes_begin(ctx: &Ctx<'_, '_>, global: GlobalId) -> bool {
    let Some(state) = ctx.cache() else {
        return false;
    };
    let kept = state
        .finished
        .iter()
        .any(|(_, pending)| pending.global == global);
    if kept {
        read_set::start();
    }
    kept
}

/// Ends the passes over `global`, begun with its reads noted: what they read
/// is kept for its entry when they found nothing wrong.
pub(crate) fn passes_end(ctx: &mut Ctx<'_, '_>, closed: &mut Table, global: GlobalId, clean: bool) {
    let reads = read_set::finish();
    if !clean {
        return;
    }
    let Some(state) = ctx.cache() else {
        return;
    };
    let Some(stmt) = state.owners[Kind::Global as usize]
        .get(global.index() as usize)
        .and_then(|&(stmt, _)| state.stmts.get(stmt as usize))
    else {
        return;
    };
    let starts = stmt.starts;
    let own = move |entity: Entity| made_since(starts, entity);
    let here = Entity::Module(ctx.module());
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
    };
    let mut recorder = Recorder::new(&mut run, &[here], &own);
    record_reads(&mut recorder, reads, Some(global));
    let Some(reads) = recorder.finish() else {
        return;
    };
    if let Some(state) = ctx.cache_mut() {
        state.passed.insert(global, reads);
        let per_part = state.per_part;
        state.passed_per_part.insert(global, per_part);
    }
}

/// Says whether the passes about to run, and running until the next call,
/// run over a part as the elaborator left it. The passes may mark actions,
/// so what was kept of declarations is read again.
pub(crate) fn passes_per_part(ctx: &mut Ctx<'_, '_>, per_part: bool) {
    if let Some(state) = ctx.cache_mut() {
        state.per_part = per_part;
    }
}

/// What the passes found of `global`, when its body was taken from an entry
/// that holds it.
pub(crate) fn passes_taken(ctx: &mut Ctx<'_, '_>, global: GlobalId) -> Option<Taken> {
    let state = ctx.cache_mut()?;
    let taken = state.taken_passes.remove(&global);
    if taken.is_some() {
        state.passes_skipped += 1;
    }
    taken
}

/// Whether what the passes over a body taken from an entry read holds now,
/// when they would run.
pub(crate) fn passes_hold(ctx: &Ctx<'_, '_>, closed: &mut Table, taken: &Taken) -> bool {
    let Some(state) = ctx.cache() else {
        return false;
    };
    if taken.per_part != state.per_part {
        return false;
    }
    let here = Entity::Module(ctx.module());
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
    };
    slots::check(&taken.reads, &[here], &mut run).is_some()
}

/// Writes what the passes found of a body taken from an entry, as the passes
/// would.
pub(crate) fn apply_passes(
    ctx: &mut Ctx<'_, '_>,
    info: &mut lus_core::check::CheckInfo,
    global: GlobalId,
    taken: &Taken,
) {
    fn put<T: Clone>(list: &mut Vec<T>, at: u32, value: T, empty: T) {
        let at = at as usize;
        if list.len() <= at {
            list.resize(at + 1, empty);
        }
        if let Some(slot) = list.get_mut(at) {
            *slot = value;
        }
    }
    put(
        &mut info.erased,
        global.index(),
        taken.erased,
        lus_core::check::Kind::Runs,
    );
    put(
        &mut info.may_not_end,
        global.index(),
        taken.may_not_end,
        false,
    );
    for (id, mark) in &taken.lets {
        put(
            &mut info.let_marks,
            id.index(),
            *mark,
            lus_core::ids::Mark::Erased,
        );
    }
    for (id, marks) in &taken.loops {
        put(&mut info.loop_marks, id.index(), marks.clone(), Vec::new());
    }
    if taken.action {
        let _ = ctx.cx_mut().signature_mut().set_action(global);
    }
}

/// Says what the run took and wrote, when `LUS_CACHE_SAY` asks.
pub(crate) fn report(run: &Elaboration<'_, '_>) {
    let Some(state) = run.ctx().cache() else {
        return;
    };
    if !say() {
        return;
    }
    eprintln!(
        "lus: cache: {} bodies taken ({} with their passes), {} elaborated, {} written, refused {:?}; read {:?}, checked {:?}, taken in {:?}, written in {:?}; statements taken {:?}, others {:?}",
        state.taken,
        state.passes_skipped,
        state.elaborated,
        state.written,
        state.refused,
        state.timing[0],
        state.timing[1],
        state.timing[2],
        state.timing[3],
        state.timing[4],
        state.timing[5]
    );
}

// ---- verdicts of the kernel and decided holes -------------------------------------

/// A verdict of the kernel as the store keeps it, under the key of each of
/// its globals: the keys of all of them in order, what their check read in
/// slots, the first slots being the globals, and the kernel's own bytes,
/// with ids numbered by those slots.
#[derive(Clone, Debug)]
struct KeptVerdict {
    members: Vec<Hash>,
    reads: Reads,
    payload: Vec<u8>,
}

lus_image::image_struct!(KeptVerdict {
    members,
    reads,
    payload
});

/// The key of a global for a verdict: the shapes of its type and of its
/// body, and what the tables of the passes say of it. Its own reads are
/// what the verdict's record holds.
fn verdict_key(
    ctx: &Ctx<'_, '_>,
    info: &lus_core::check::CheckInfo,
    global: GlobalId,
) -> Option<Hash> {
    let state = ctx.cache()?;
    let mut answers = Run {
        ctx,
        closed: None,
        state,
        info: None,
    };
    let entity = Entity::Global(global);
    let (decl, decl_named) = slots::Answers::value(&mut answers, Of::Decl, entity)?;
    let (body, body_named) = slots::Answers::value(&mut answers, Of::Body, entity)?;
    let mut hasher = Hasher::new("luminus cache 1 verdict");
    hasher
        .hash(&decl)
        .u64(decl_named.len() as u64)
        .hash(&body)
        .u64(body_named.len() as u64)
        .hash(&info.global_hash(global));
    Some(hasher.finish_hash())
}

/// Moves the ids of a kept verdict into this run, by the binding of its
/// slots.
struct IntoRun(Vec<Option<Entity>>);

impl lus_core::ids::Relocate for IntoRun {
    fn global(&mut self, id: GlobalId) -> Option<GlobalId> {
        match self.0.get(id.index() as usize).copied().flatten()? {
            Entity::Global(found) => Some(found),
            _ => None,
        }
    }
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
        match self.0.get(id.index() as usize).copied().flatten()? {
            Entity::TypeCon(found) => Some(found),
            _ => None,
        }
    }
    fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
        match self.0.get(id.index() as usize).copied().flatten()? {
            Entity::Ctor(found) => Some(found),
            _ => None,
        }
    }
    fn level(&mut self, id: LevelId) -> Option<LevelId> {
        match self.0.get(id.index() as usize).copied().flatten()? {
            Entity::Level(found) => Some(found),
            _ => None,
        }
    }
    fn term(&mut self, _: TermId) -> Option<TermId> {
        None
    }
    fn telescope(&mut self, _: lus_core::ids::TelescopeId) -> Option<lus_core::ids::TelescopeId> {
        None
    }
    fn let_id(&mut self, _: lus_core::ids::LetId) -> Option<lus_core::ids::LetId> {
        None
    }
    fn match_id(&mut self, _: lus_core::ids::MatchId) -> Option<lus_core::ids::MatchId> {
        None
    }
    fn fix(&mut self, _: lus_core::ids::FixId) -> Option<lus_core::ids::FixId> {
        None
    }
    fn decided(&mut self, _: lus_core::ids::DecidedId) -> Option<lus_core::ids::DecidedId> {
        None
    }
}

/// Moves the ids of this run into the slots of a record being written.
struct IntoSlots<'r, 'a>(&'r mut Recorder<'a>);

impl IntoSlots<'_, '_> {
    fn slot(&mut self, entity: Entity) -> Option<u32> {
        self.0.refer(entity)
    }
}

impl lus_core::ids::Relocate for IntoSlots<'_, '_> {
    fn global(&mut self, id: GlobalId) -> Option<GlobalId> {
        self.slot(Entity::Global(id)).map(GlobalId::new)
    }
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
        self.slot(Entity::TypeCon(id)).map(TypeConId::new)
    }
    fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
        self.slot(Entity::Ctor(id)).map(CtorId::new)
    }
    fn level(&mut self, id: LevelId) -> Option<LevelId> {
        self.slot(Entity::Level(id)).map(LevelId::new)
    }
    fn term(&mut self, _: TermId) -> Option<TermId> {
        None
    }
    fn telescope(&mut self, _: lus_core::ids::TelescopeId) -> Option<lus_core::ids::TelescopeId> {
        None
    }
    fn let_id(&mut self, _: lus_core::ids::LetId) -> Option<lus_core::ids::LetId> {
        None
    }
    fn match_id(&mut self, _: lus_core::ids::MatchId) -> Option<lus_core::ids::MatchId> {
        None
    }
    fn fix(&mut self, _: lus_core::ids::FixId) -> Option<lus_core::ids::FixId> {
        None
    }
    fn decided(&mut self, _: lus_core::ids::DecidedId) -> Option<lus_core::ids::DecidedId> {
        None
    }
}

/// The verdicts kept for `globals`, among those of this run, whose reads
/// read the same now, each once.
pub(crate) fn verdict_offers(
    run: &mut Elaboration<'_, '_>,
    globals: &[GlobalId],
) -> Vec<crate::verdicts::Offer> {
    let info = run.check_info().clone();
    let ctx = run.ctx();
    let Some(state) = ctx.cache() else {
        return Vec::new();
    };
    let keys: Vec<(GlobalId, Hash)> = globals
        .iter()
        .filter_map(|global| Some((*global, verdict_key(ctx, &info, *global)?)))
        .collect();
    let mut by_key: BTreeMap<Hash, Vec<GlobalId>> = BTreeMap::new();
    for (global, key) in &keys {
        by_key.entry(*key).or_default().push(*global);
    }
    let mut offered: BTreeSet<GlobalId> = BTreeSet::new();
    let mut offers = Vec::new();
    for (global, key) in &keys {
        if offered.contains(global) {
            continue;
        }
        for row in rows(lus_cache::Table::Verdict, key) {
            let mut reader = Reader::new(&row.bytes);
            if u32::get(&mut reader).ok() != Some(VERSION) {
                continue;
            }
            let Ok(kept) = KeptVerdict::get(&mut reader) else {
                continue;
            };
            // Each member is the one global of this run with its key; the
            // global asked for is the member whose key it has.
            let members: Option<Vec<GlobalId>> = kept
                .members
                .iter()
                .map(|member| match by_key.get(member).map(Vec::as_slice) {
                    Some([one]) => Some(*one),
                    Some(many) if member == key && many.contains(global) => Some(*global),
                    _ => None,
                })
                .collect();
            let Some(members) = members.filter(|members| members.contains(global)) else {
                continue;
            };
            if members.iter().any(|member| offered.contains(member)) {
                continue;
            }
            let seeds: Vec<Entity> = members
                .iter()
                .map(|member| Entity::Global(*member))
                .collect();
            let mut answers = Run {
                ctx,
                closed: None,
                state,
                info: Some(&info),
            };
            let Some(binding) = slots::check(&kept.reads, &seeds, &mut answers) else {
                if debug() {
                    let why = slots::first_broken(&kept.reads, &seeds, &mut answers);
                    eprintln!("cache: verdict of {global:?}: {}", why.unwrap_or_default());
                }
                continue;
            };
            let bound: Vec<Option<Entity>> = (0..kept.reads.slots)
                .map(|slot| binding.get(slot))
                .collect();
            with_store(|store| store.used(&[row.id]));
            offered.extend(members.iter().copied());
            offers.push(crate::verdicts::Offer {
                globals: members,
                payload: kept.payload,
                relocate: Box::new(IntoRun(bound)),
            });
            break;
        }
    }
    offers
}

/// Keeps what the kernel found, for a later run.
pub(crate) fn keep_verdicts(run: &mut Elaboration<'_, '_>, found: Vec<crate::verdicts::Found>) {
    let info = run.check_info().clone();
    let ctx = run.ctx();
    let Some(state) = ctx.cache() else {
        return;
    };
    let mut rows = Vec::new();
    for verdict in found {
        let keys: Option<Vec<Hash>> = verdict
            .globals
            .iter()
            .map(|global| verdict_key(ctx, &info, *global))
            .collect();
        let Some(keys) = keys else {
            continue;
        };
        let members: BTreeSet<GlobalId> = verdict.globals.iter().copied().collect();
        let own = |entity: Entity| matches!(entity, Entity::Global(id) if members.contains(&id));
        let seeds: Vec<Entity> = verdict
            .globals
            .iter()
            .map(|global| Entity::Global(*global))
            .collect();
        let mut answers = Run {
            ctx,
            closed: None,
            state,
            info: Some(&info),
        };
        let mut recorder = Recorder::new(&mut answers, &seeds, &own);
        // The kernel's reads of the members are what the key holds.
        let reads: Vec<Read> = verdict
            .reads
            .into_iter()
            .filter(|read| match read {
                Read::Decl(id) | Read::Body(id) | Read::HasBody(id) | Read::Derived(_, id) => {
                    !members.contains(id)
                }
                _ => true,
            })
            .collect();
        record_reads(&mut recorder, reads, None);
        let payload = (verdict.payload)(&mut IntoSlots(&mut recorder));
        let (Some(payload), Some(reads)) = (payload, recorder.finish()) else {
            continue;
        };
        let kept = KeptVerdict {
            members: keys.clone(),
            reads,
            payload,
        };
        let mut writer = Writer::new();
        VERSION.put(&mut writer);
        kept.put(&mut writer);
        if let Ok(bytes) = writer.finish() {
            for key in keys {
                rows.push((key, bytes.clone()));
            }
        }
    }
    with_store(|store| {
        let mut write = store.write();
        for (key, bytes) in &rows {
            write.row(lus_cache::Table::Verdict, key, bytes, &[]);
        }
        write.commit();
    });
}

/// A decision of a hole an earlier run kept for a problem of the same
/// shape, whose reads hold now, moved into this run.
pub(crate) struct TakenDecision {
    /// What the decision made: the piece the decider gave to keep.
    pub(crate) piece: Piece,
    /// The id in this run of each thing `piece` names outside, in the order
    /// of `piece.outside`, as `TermStore::import` takes them.
    pub(crate) outside: Vec<u32>,
    /// What the decision read, in the ids of this run, for the statement
    /// to note as its own reads.
    pub(crate) reads: Vec<Read>,
}

/// A decision as the store keeps it: its reads in slots, the first slots
/// being what its problem names outside, and its piece, naming outside
/// things by slot and names by their text.
#[derive(Clone, Debug)]
struct KeptDecision {
    reads: Reads,
    piece: Piece,
    outside: Vec<Ref>,
}

lus_image::image_struct!(KeptDecision {
    reads,
    piece,
    outside
});

/// What a problem names outside itself, as the first slots of a decision.
fn problem_seeds(outside: &[Outside]) -> Vec<Entity> {
    outside
        .iter()
        .filter_map(|found| values::entity_of(*found))
        .collect()
}

/// The reads of a record as the reads of this run, under its binding, for
/// a reader that takes what the record kept in place of reading it.
fn reads_of(reads: &Reads, binding: &slots::Binding) -> Vec<Read> {
    let mut found = Vec::new();
    for rec in &reads.recs {
        match rec {
            slots::Rec::Value { of, at, .. } => {
                let read = match (of, binding.get(*at)) {
                    (Of::Decl, Some(Entity::Global(id))) => Read::Decl(id),
                    (Of::Body, Some(Entity::Global(id))) => Read::Body(id),
                    (Of::Has, Some(Entity::Global(id))) => Read::HasBody(id),
                    (Of::TypeCon, Some(Entity::TypeCon(id))) => Read::TypeCon(id),
                    (Of::Ctor, Some(Entity::Ctor(id))) => Read::Ctor(id),
                    (Of::Closed, Some(Entity::Global(id))) => Read::Derived("closed", id),
                    (Of::Info, Some(Entity::Global(id))) => Read::Derived("info", id),
                    _ => continue,
                };
                found.push(read);
            }
            slots::Rec::Table { name, .. } => {
                if let Some(known) = name.strip_prefix("builtin ") {
                    if let Some(known) = values::known_by_name(known) {
                        found.push(Read::Builtin(*known as u32));
                    }
                } else if let Some(table) = [
                    "builtins",
                    "statics",
                    "devices",
                    "actions",
                    "equations",
                    "roots",
                    "some value",
                ]
                .into_iter()
                .find(|table| table == name)
                {
                    found.push(Read::Table(table));
                }
            }
            slots::Rec::Name {
                member,
                scope,
                text,
                answer,
            } => {
                let Some(Entity::Module(module)) = binding.get(*scope) else {
                    continue;
                };
                let answer = match answer.and_then(|slot| binding.get(slot)) {
                    Some(Entity::Item(item)) => Some((item.module.index(), item.index)),
                    Some(Entity::Module(target)) => Some((target.index(), u32::MAX)),
                    _ => None,
                };
                found.push(Read::Name {
                    member: *member,
                    module: module.index(),
                    name: text.clone(),
                    answer,
                });
            }
            slots::Rec::Made { .. } | slots::Rec::Anchor { .. } => {}
        }
    }
    found
}

/// The decisions kept for a problem whose shape hashes to `key`, which
/// names `outside` outside itself in this run, whose reads hold.
pub(crate) fn decision_candidates(
    ctx: &Ctx<'_, '_>,
    key: &Hash,
    outside: &[Outside],
) -> Vec<TakenDecision> {
    let Some(state) = ctx.cache() else {
        return Vec::new();
    };
    let seeds = problem_seeds(outside);
    let mut found = Vec::new();
    for row in rows(lus_cache::Table::Hole, key) {
        let mut reader = Reader::new(&row.bytes);
        if u32::get(&mut reader).ok() != Some(VERSION) {
            continue;
        }
        let Ok(kept) = KeptDecision::get(&mut reader) else {
            continue;
        };
        let mut run = Run {
            ctx,
            closed: None,
            state,
            info: None,
        };
        let Some(binding) = slots::check(&kept.reads, &seeds, &mut run) else {
            continue;
        };
        let ids: Option<Vec<u32>> = kept
            .outside
            .iter()
            .map(|reference| match reference {
                Ref::Name(text) => ctx.find_name(text).map(|name| name.0),
                Ref::Own(..) => None,
                Ref::Slot(_) => resolved(&binding, [0; 4], [0; 4], reference),
            })
            .collect();
        let Some(ids) = ids else {
            continue;
        };
        with_store(|store| store.used(&[row.id]));
        found.push(TakenDecision {
            reads: reads_of(&kept.reads, &binding),
            piece: kept.piece,
            outside: ids,
        });
    }
    found
}

/// Keeps a decision: the problem's key and what it names outside in this
/// run, what the decision made, and what it read. It is written with the
/// entries when the run ends.
pub(crate) fn keep_decision(
    ctx: &mut Ctx<'_, '_>,
    key: Hash,
    outside: Vec<Outside>,
    piece: Piece,
    reads: Vec<Read>,
) {
    let Some(state) = ctx.cache() else {
        return;
    };
    let seeds = problem_seeds(&outside);
    let own = |_: Entity| false;
    let mut run = Run {
        ctx,
        closed: None,
        state,
        info: None,
    };
    let mut recorder = Recorder::new(&mut run, &seeds, &own);
    record_reads(&mut recorder, reads, None);
    let mut references = Vec::with_capacity(piece.outside.len());
    for found in &piece.outside {
        let reference = match found {
            Outside::Name(name) => Some(Ref::Name(ctx.text_of(*name))),
            other => values::entity_of(*other)
                .and_then(|entity| recorder.refer(entity))
                .map(Ref::Slot),
        };
        let Some(reference) = reference else {
            return;
        };
        references.push(reference);
    }
    let Some(reads) = recorder.finish() else {
        return;
    };
    let kept = KeptDecision {
        reads,
        piece,
        outside: references,
    };
    let mut writer = Writer::new();
    VERSION.put(&mut writer);
    kept.put(&mut writer);
    if let Ok(bytes) = writer.finish()
        && let Some(state) = ctx.cache_mut()
    {
        state.decisions.push((key, bytes));
    }
}
