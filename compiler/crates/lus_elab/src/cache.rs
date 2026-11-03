//! Entries of the bodies of top-level definitions, kept in a directory, that
//! a later run takes in place of elaborating a body again.
//!
//! The declaration of a definition is elaborated in every run: it makes the
//! global, and its type is what the body is checked against. The body is
//! what costs, and an entry holds it: its terms as a piece of the store
//! (`lus_core::store::portable`), the universe levels it made with their
//! constraints, and everything its elaboration read of what earlier
//! statements made, each with a hash of what it read. A later run takes the
//! entry when the statement's text is the same, the type it is checked
//! against has the same hash, and every read still reads the same. Then the
//! run goes on as if the body had been elaborated: the steps after the body,
//! the passes and the kernel run as they do on any body, so nothing an entry
//! holds is trusted.
//!
//! What a statement makes is known by the statement and its place among
//! what that statement made, never by an id handed out in order, so an
//! entry stays valid when a statement before it changes.

use std::collections::BTreeMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::path::PathBuf;
use std::sync::OnceLock;

use lus_core::check::closed::Table;
use lus_core::ids::{CtorId, GlobalId, LevelId, Origin, TermId, TypeConId};
use lus_core::library::{Found, Known};
use lus_core::read_set::{self, Read};
use lus_core::store::portable::{Export, Outside, Piece};
use lus_image::{Image, Reader, Writer};
use lus_syntax::ast::StmtId;

use crate::ctx::{Ctx, SourceExpr};
use crate::items::ItemRef;
use crate::lookup::Head;
use crate::session::ModuleId;
use crate::top::Elaboration;

/// The version of the bytes of an entry.
const VERSION: u32 = 1;

/// Where entries are kept, and what tells this compiler apart.
struct Config {
    dir: PathBuf,
    compiler: u64,
    say: bool,
}

fn config() -> Option<&'static Config> {
    static CONFIG: OnceLock<Option<Config>> = OnceLock::new();
    CONFIG
        .get_or_init(|| {
            let dir = std::env::var_os("LUS_CACHE_DIR").filter(|dir| !dir.is_empty())?;
            // An entry is of the compiler that wrote it: another build of the
            // compiler may elaborate the same text otherwise.
            let exe = std::env::current_exe().ok()?;
            let meta = std::fs::metadata(&exe).ok()?;
            let mut hasher = DefaultHasher::new();
            VERSION.hash(&mut hasher);
            env!("CARGO_PKG_VERSION").hash(&mut hasher);
            meta.len().hash(&mut hasher);
            meta.modified().ok().hash(&mut hasher);
            Some(Config {
                dir: PathBuf::from(dir),
                compiler: hasher.finish(),
                say: std::env::var_os("LUS_CACHE_SAY").is_some(),
            })
        })
        .as_ref()
}

/// A thing a statement made: the key of the statement and the place of the
/// thing among the things of its kind the statement made. A key with no
/// statement is of a thing the run made before its first statement, at its
/// place in the run.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Key {
    Global(String, u32),
    TypeCon(String, u32),
    Ctor(String, u32),
    Level(String, u32),
    Name(String),
    Equation(String),
}

lus_image::image_enum!(Key { 0 = Global(a0, a1), 1 = TypeCon(a0, a1), 2 = Ctor(a0, a1), 3 = Level(a0, a1), 4 = Name(a0), 5 = Equation(a0) });

/// What an elaboration read of what earlier statements made.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum Target {
    TypeOf(Key),
    BodyOf(Key),
    Has(Key),
    TypeCon(Key),
    Ctor(Key),
    Table(String),
    Derived(String, Key),
    Name(bool, String, String),
    Builtin(String),
}

lus_image::image_enum!(Target { 0 = TypeOf(a0), 1 = BodyOf(a0), 2 = Has(a0), 3 = TypeCon(a0), 4 = Ctor(a0), 5 = Table(a0), 6 = Derived(a0, a1), 7 = Name(a0, a1, a2), 8 = Builtin(a0) });

/// The body of one definition, as a later run takes it.
#[derive(Clone, Debug)]
pub(crate) struct Entry {
    reads: Vec<(Target, u64)>,
    expected: Option<u64>,
    piece: Piece,
    outside: Vec<Key>,
    body: u32,
    ty: Option<u32>,
    levels: u32,
    edges: Vec<(Key, Key, bool)>,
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
    level: Key,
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
    reads: Vec<(Target, u64)>,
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
    reads: Vec<(Target, u64)>,
    erased: lus_core::check::Kind,
    may_not_end: bool,
    action: bool,
    lets: Vec<(lus_core::ids::LetId, lus_core::ids::Mark)>,
    loops: Vec<(lus_core::ids::FixId, Vec<lus_core::ids::Mark>)>,
}

/// The kinds of things a statement makes, in the order of [`Stmt::starts`].
#[derive(Clone, Copy)]
enum Kind {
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
    key: String,
    hash: u64,
    item: ItemRef,
    starts: [u32; 4],
    /// The file and the bytes of the statement.
    file: lus_diag::span::FileId,
    span: (u32, u32),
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
    expected: Option<u64>,
}

/// What a body read and made, kept until its statement ends: the terms are
/// read off the global then, as the statement left them.
struct Pending {
    item: ItemRef,
    type_cons: (u32, u32),
    ctors: (u32, u32),
    fuels: Vec<i64>,
    file: lus_diag::span::FileId,
    span: (u32, u32),
    reads: Vec<(Target, u64)>,
    expected: Option<u64>,
    global: GlobalId,
    own_made: bool,
    levels: u32,
    edges: Vec<(Key, Key, bool)>,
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
    /// The bodies of statements that ended clean, by the hash of their
    /// statement, written when the run ends: what the passes give a body
    /// after its statement, such as the evidence of a hole they decide, is
    /// in the entry then.
    finished: Vec<(u64, Pending)>,
    taken: u32,
    elaborated: u32,
    written: u32,
    /// Time spent reading entries, checking their reads, and reading them
    /// back, for `LUS_CACHE_SAY`.
    timing: [std::time::Duration; 6],
    /// When the statement being elaborated began, and whether its body
    /// was taken.
    clock: Option<(std::time::Instant, bool)>,
    /// What a target reads, kept once a statement has asked: what an ended
    /// statement made stays as it is, but for the global of an item whose
    /// definition comes later, which is forgotten when the definition ends.
    values: std::cell::RefCell<BTreeMap<Target, Option<u64>>>,
    /// Whether the attempts of the statement started from the fuels of an
    /// entry, and whether those fuels turned out not to hold.
    preset: bool,
    wrong: bool,
    /// The entries of the statement being elaborated, once read.
    entries: Option<std::rc::Rc<Vec<Entry>>>,
    /// The reads of the passes over each global whose statement wrote an
    /// entry, when they found nothing wrong.
    passed: BTreeMap<GlobalId, Vec<(Target, u64)>>,
    /// What the passes found of each body taken from an entry, to write in
    /// place of passing it; and that of the statement being elaborated.
    taken_passes: BTreeMap<GlobalId, Taken>,
    loaded_passes: Option<Taken>,
    passes_skipped: u32,
    /// Whether the passes running now run over a part as the elaborator
    /// left it.
    per_part: bool,
    /// The same, for the passes that noted their reads for each global.
    passed_per_part: BTreeMap<GlobalId, bool>,
    /// The modules each module reaches, once asked.
    reaches:
        std::cell::RefCell<BTreeMap<ModuleId, std::rc::Rc<std::collections::BTreeSet<ModuleId>>>>,
    /// What a name of the table of builtins reads from a module, by the
    /// version of the table it was read at.
    builtins: std::cell::RefCell<BTreeMap<(String, ModuleId, u32), Option<u64>>>,
    refused: BTreeMap<&'static str, u32>,
}

impl State {
    /// A state when `LUS_CACHE_DIR` names a directory, and `LUS_READS`
    /// does not ask for the reads of every statement, which share the same
    /// notes.
    pub(crate) fn from_env() -> Option<Box<State>> {
        config()?;
        if std::env::var_os("LUS_READS").is_some() {
            return None;
        }
        Some(Box::default())
    }

    fn refuse(&mut self, why: &'static str) {
        *self.refused.entry(why).or_insert(0) += 1;
    }

    /// The key of the thing of `kind` at `index` in this run.
    fn key_of(&self, kind: Kind, index: u32) -> (String, u32) {
        if let Some(current) = &self.current
            && index >= current.starts[kind as usize]
        {
            return (current.key.clone(), index - current.starts[kind as usize]);
        }
        match self.owners[kind as usize].get(index as usize) {
            Some(&(stmt, local)) if stmt != u32::MAX => (
                self.keys.get(stmt as usize).cloned().unwrap_or_default(),
                local,
            ),
            _ => (String::new(), index),
        }
    }

    /// The index in this run of the thing of `kind` with the key, when the
    /// run has it.
    fn resolve(&self, kind: Kind, stmt: &str, local: u32, count: u32) -> Option<u32> {
        let at = kind as usize;
        let (start, end) = if let Some(current) = self.current.as_ref().filter(|c| c.key == stmt) {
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
}

/// A length as an id count. A run never makes `u32::MAX` of anything, so
/// the saturation is never reached; it only keeps this total.
fn count_of(len: usize) -> u32 {
    u32::try_from(len).unwrap_or(u32::MAX)
}

fn hash_of(value: &impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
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

/// The key of a statement: its module, the name of its item, and whether
/// it is the item's forward declaration.
fn statement_key(ctx: &Ctx<'_, '_>, item: ItemRef, stmt: StmtId) -> String {
    let session = ctx.session();
    let module = session.name_of(item.module);
    let found = session.items(item.module).get(item.index as usize);
    let name = found.map_or("", |found| session.interner.get(found.name.sym));
    let part = match found {
        Some(found) if found.declaration == Some(stmt) => "decl",
        _ => "def",
    };
    format!("{module}.{name}/{part}")
}

/// Starts the statement `stmt` of `item`.
pub(crate) fn begin_statement(ctx: &mut Ctx<'_, '_>, item: ItemRef, stmt: StmtId) {
    if ctx.cache().is_none() {
        return;
    }
    let key = statement_key(ctx, item, stmt);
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
    let starts = counts(ctx);
    let base = match ctx.stmt(stmt) {
        lus_syntax::ast::Stmt::Def {
            value: Some(value), ..
        } => Some(ctx.written(value).parts()),
        _ => None,
    };
    let compiler = config().map_or(0, |config| config.compiler);
    let hash = hash_of(&(compiler, &key, &text));
    if let Some(state) = ctx.cache_mut() {
        state.current = Some(Current {
            key,
            hash,
            item,
            starts,
            file,
            span,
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

/// Ends the statement begun, and writes its entry when it holds one and the
/// statement left nothing an entry cannot hold.
pub(crate) fn end_statement(ctx: &mut Ctx<'_, '_>, clean: bool, fuels: &[SourceExpr]) {
    let ends = counts(ctx);
    let relative = ctx.cache().and_then(|state| relative_fuels(state, fuels));
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    if state.recording.take().is_some() {
        read_set::finish();
    }
    if let Some((began, taken)) = state.clock.take() {
        state.timing[if taken { 4 } else { 5 }] += began.elapsed();
        if !taken && std::env::var_os("LUS_CACHE_DEBUG").is_some() {
            let key = state
                .current
                .as_ref()
                .map_or("", |current| current.key.as_str());
            eprintln!("cache time: {} {key}", began.elapsed().as_micros());
        }
    }
    let pending = state.pending.take();
    let loaded_passes = state.loaded_passes.take();
    let Some(current) = state.current.take() else {
        return;
    };
    if let Some(taken) = loaded_passes
        && let Some(global) = ctx.global_of_item(current.item)
        && let Some(state) = ctx.cache_mut()
    {
        state.taken_passes.insert(global, taken);
    }
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    // The global of an item declared before its definition gets its body
    // here: what was kept of it is read again.
    let item_prefix = current
        .key
        .rsplit_once('/')
        .map(|(head, _)| format!("{head}/"));
    if let Some(prefix) = item_prefix {
        state.values.borrow_mut().retain(|target, _| match target {
            Target::TypeOf(key)
            | Target::BodyOf(key)
            | Target::Has(key)
            | Target::TypeCon(key)
            | Target::Ctor(key)
            | Target::Derived(_, key) => match key {
                Key::Global(stmt, _)
                | Key::TypeCon(stmt, _)
                | Key::Ctor(stmt, _)
                | Key::Level(stmt, _) => !stmt.starts_with(&prefix),
                Key::Name(_) | Key::Equation(_) => true,
            },
            _ => true,
        });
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
    let stmt = u32::try_from(state.keys.len()).unwrap_or(u32::MAX);
    for kind in [Kind::Global, Kind::TypeCon, Kind::Ctor, Kind::Level] {
        let at = kind as usize;
        let owners = &mut state.owners[at];
        let before = owners.len() as u32;
        // What the run made outside every statement is known by its place.
        for index in before..current.starts[at] {
            let _ = index;
            owners.push((u32::MAX, 0));
        }
        for index in current.starts[at].max(owners.len() as u32)..ends[at] {
            owners.push((stmt, index - current.starts[at]));
        }
    }
    state.by_key.insert(current.key.clone(), state.stmts.len());
    state.keys.push(current.key);
    state.stmts.push(Stmt {
        starts: current.starts,
        ends,
    });
}

/// The hash of what stands outside a piece, by its key.
fn outside_hash(ctx: &Ctx<'_, '_>, state: &State, outside: Outside) -> u64 {
    hash_of(&outside_key(ctx, state, outside))
}

fn outside_key(ctx: &Ctx<'_, '_>, state: &State, outside: Outside) -> Key {
    match outside {
        Outside::Global(id) => {
            let (stmt, local) = state.key_of(Kind::Global, id.index());
            Key::Global(stmt, local)
        }
        Outside::TypeCon(id) => {
            let (stmt, local) = state.key_of(Kind::TypeCon, id.index());
            Key::TypeCon(stmt, local)
        }
        Outside::Ctor(id) => {
            let (stmt, local) = state.key_of(Kind::Ctor, id.index());
            Key::Ctor(stmt, local)
        }
        Outside::Level(id) => {
            let (stmt, local) = state.key_of(Kind::Level, id.index());
            Key::Level(stmt, local)
        }
        Outside::Name(name) => Key::Name(ctx.text_of(name)),
        Outside::Decided(id) => Key::Equation(
            equations(ctx)
                .into_iter()
                .find(|(_, found)| *found == Some(id))
                .map_or_else(String::new, |(name, _)| name),
        ),
    }
}

/// The decided holes the table of the library holds by their ids, each by
/// a name of its place in the table.
fn equations(ctx: &Ctx<'_, '_>) -> Vec<(String, Option<lus_core::ids::DecidedId>)> {
    let equations = &ctx.cx().signature().builtins().equations;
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

/// Whether a table of the run holds the decided hole by its id.
fn identified(ctx: &Ctx<'_, '_>, id: lus_core::ids::DecidedId) -> bool {
    equations(ctx).iter().any(|(_, found)| *found == Some(id))
}

/// The hash of a term, by what it is and not by the ids it holds.
fn term_hash(ctx: &Ctx<'_, '_>, state: &State, term: TermId) -> Option<u64> {
    let hash = |outside: Outside| outside_hash(ctx, state, outside);
    let known = |id| identified(ctx, id);
    let mut export = Export::new(ctx.cx().store(), &hash, &known);
    let at = export.term(term).ok()?;
    Some(export.hash_of(at))
}

fn telescope_hash(
    ctx: &Ctx<'_, '_>,
    state: &State,
    telescope: lus_core::ids::TelescopeId,
) -> Option<u64> {
    let hash = |outside: Outside| outside_hash(ctx, state, outside);
    let known = |id| identified(ctx, id);
    let mut export = Export::new(ctx.cx().store(), &hash, &known);
    let at = export.telescope(telescope).ok()?;
    Some(export.hash_of(at))
}

fn global_of(state: &State, key: &Key, count: u32) -> Option<GlobalId> {
    match key {
        Key::Global(stmt, local) => state
            .resolve(Kind::Global, stmt, *local, count)
            .map(GlobalId::new),
        _ => None,
    }
}

/// What a target reads in this run, as a hash, or `None` when the run has
/// nothing for it. What a statement that ended made is kept.
fn value_of(ctx: &Ctx<'_, '_>, closed: &mut Table, state: &State, target: &Target) -> Option<u64> {
    let kept = match target {
        Target::TypeOf(key)
        | Target::BodyOf(key)
        | Target::Has(key)
        | Target::TypeCon(key)
        | Target::Ctor(key)
        | Target::Derived(_, key) => !made_here(state, key),
        Target::Name(member, ..) => *member,
        Target::Table(_) | Target::Builtin(_) => false,
    };
    if kept && let Some(found) = state.values.borrow().get(target) {
        return *found;
    }
    let found = computed_value_of(ctx, closed, state, target);
    if kept {
        state.values.borrow_mut().insert(target.clone(), found);
    }
    found
}

/// Whether `key` names a thing of the statement being elaborated.
fn made_here(state: &State, key: &Key) -> bool {
    let stmt = match key {
        Key::Global(stmt, _) | Key::TypeCon(stmt, _) | Key::Ctor(stmt, _) | Key::Level(stmt, _) => {
            stmt
        }
        Key::Name(_) | Key::Equation(_) => return false,
    };
    state
        .current
        .as_ref()
        .is_some_and(|current| &current.key == stmt)
}

fn computed_value_of(
    ctx: &Ctx<'_, '_>,
    closed: &mut Table,
    state: &State,
    target: &Target,
) -> Option<u64> {
    let signature = ctx.cx().signature();
    let globals = signature.global_count();
    match target {
        Target::TypeOf(key) => {
            let id = global_of(state, key, globals)?;
            let decl = *signature.global(id)?;
            let flags = (
                format!("{:?} {:?}", decl.kind, decl.unfold),
                signature.is_action(id),
                signature.is_ghost(id),
                signature.runs_in_checker(id),
                signature.variadic(id),
                format!("{:?}", signature.compile(id)),
            );
            Some(hash_of(&(term_hash(ctx, state, decl.ty)?, flags)))
        }
        Target::BodyOf(key) => {
            let id = global_of(state, key, globals)?;
            let decl = *signature.global(id)?;
            match decl.body() {
                Some(body) => term_hash(ctx, state, body),
                None => Some(0),
            }
        }
        Target::Has(key) => {
            let id = global_of(state, key, globals)?;
            Some(u64::from(signature.global(id)?.has_body()))
        }
        Target::TypeCon(Key::TypeCon(stmt, local)) => {
            let id = TypeConId::new(state.resolve(
                Kind::TypeCon,
                stmt,
                *local,
                signature.type_con_count(),
            )?);
            let decl = signature.type_con(id)?.clone();
            let ctors: Vec<Key> = decl
                .ctors
                .iter()
                .map(|ctor| outside_key(ctx, state, Outside::Ctor(*ctor)))
                .collect();
            Some(hash_of(&(
                telescope_hash(ctx, state, decl.params)?,
                telescope_hash(ctx, state, decl.indices)?,
                format!("{:?} {:?}", decl.class, decl.tagged),
                ctors,
                outside_key(ctx, state, Outside::Level(decl.level)),
            )))
        }
        Target::Ctor(Key::Ctor(stmt, local)) => {
            let id =
                CtorId::new(state.resolve(Kind::Ctor, stmt, *local, signature.ctor_count())?);
            let decl = *signature.ctor(id)?;
            let indices: Vec<u64> = ctx
                .cx()
                .store()
                .terms(decl.result_indices)
                .iter()
                .map(|term| term_hash(ctx, state, *term))
                .collect::<Option<_>>()?;
            Some(hash_of(&(
                telescope_hash(ctx, state, decl.fields)?,
                indices,
                match decl.visible {
                    lus_core::signature::Visible::Everywhere => {
                        format!("everywhere {}", decl.number)
                    }
                    lus_core::signature::Visible::Module(module) => {
                        format!(
                            "{} {}",
                            ctx.session().name_of(ModuleId::new(module)),
                            decl.number
                        )
                    }
                },
                outside_key(ctx, state, Outside::TypeCon(decl.type_con)),
                ctx.text_of(decl.name),
            )))
        }
        Target::TypeCon(_) | Target::Ctor(_) => None,
        Target::Table(name) => Some(table_hash(ctx, state, name)),
        Target::Builtin(name) => {
            let at = (name.clone(), ctx.module(), signature.builtins().version());
            if let Some(found) = state.builtins.borrow().get(&at) {
                return *found;
            }
            let key = builtin_key(ctx, state, name)?;
            let found = Some(hash_of(&key));
            state.builtins.borrow_mut().insert(at, found);
            found
        }
        Target::Derived(_, key) => {
            let id = global_of(state, key, globals)?;
            let was = read_set::pause();
            let facts = (
                closed.may_not_end(ctx.cx(), id).ok(),
                closed.blocked(ctx.cx(), id).ok(),
            );
            read_set::resume(was);
            Some(hash_of(&facts))
        }
        Target::Name(member, module, name) => {
            let session = ctx.session();
            let module = session.module_by_name(module)?;
            let answer = session.interner.find(name).and_then(|sym| {
                let was = read_set::pause();
                let found = if *member {
                    session.member(module, sym).ok()
                } else {
                    session.lookup(module, ctx.statement(), sym)
                };
                read_set::resume(was);
                found
            });
            Some(hash_of(&answer_text(ctx, answer)))
        }
    }
}

/// Whether the statement being elaborated reaches the module of what `key`
/// names: its own module, the silent ones, and what they import, all the
/// way down.
fn reached(ctx: &Ctx<'_, '_>, state: &State, key: &Key) -> bool {
    let stmt = match key {
        Key::Global(stmt, _) | Key::TypeCon(stmt, _) | Key::Ctor(stmt, _) | Key::Level(stmt, _) => {
            stmt
        }
        Key::Name(_) | Key::Equation(_) => return true,
    };
    // A thing the run made before its first statement is in every run.
    let Some(head) = stmt.split('/').next() else {
        return true;
    };
    let Some(module) = head.rfind('.').map(|at| &head[..at]) else {
        return true;
    };
    let session = ctx.session();
    let Some(target) = session.module_by_name(module) else {
        return false;
    };
    let here = ctx.module();
    let found = state.reaches.borrow().get(&here).cloned();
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
        state.reaches.borrow_mut().insert(here, made.clone());
        made
    });
    reaches.contains(&target)
}

/// What a name of the table of builtins stands for from the statement
/// being elaborated: `Some(None)` when the library declared nothing for it,
/// or nothing the statement reaches.
fn builtin_key(ctx: &Ctx<'_, '_>, state: &State, name: &str) -> Option<Option<Key>> {
    let known = Known::ALL.iter().find(|known| known.name() == name)?;
    let was = read_set::pause();
    let found = ctx.cx().signature().builtins().found(*known);
    read_set::resume(was);
    let key = found.map(|found| match found {
        Found::Global(id) => outside_key(ctx, state, Outside::Global(id)),
        Found::Type(id) => outside_key(ctx, state, Outside::TypeCon(id)),
        Found::Ctor(id) => outside_key(ctx, state, Outside::Ctor(id)),
    });
    // A name of a module the statement does not reach is one it cannot
    // meet: the run that has it and the run that has not read the same for
    // the statement.
    Some(key.filter(|key| reached(ctx, state, key)))
}

fn answer_text(ctx: &Ctx<'_, '_>, answer: Option<Head>) -> String {
    let session = ctx.session();
    match answer {
        None => String::new(),
        Some(Head::Module(module)) => format!("module {}", session.name_of(module)),
        Some(Head::Item(item)) => {
            let name = session
                .items(item.module)
                .get(item.index as usize)
                .map_or("", |found| session.interner.get(found.name.sym));
            format!("{}.{name}", session.name_of(item.module))
        }
    }
}

fn table_hash(ctx: &Ctx<'_, '_>, state: &State, name: &str) -> u64 {
    let signature = ctx.cx().signature();
    let global = |id: GlobalId| outside_key(ctx, state, Outside::Global(id));
    match name {
        // What the table holds past its names, each of which is a read of
        // its own.
        "builtins" => {
            let builtins = signature.builtins();
            let equations: Vec<(String, bool)> = equations(ctx)
                .into_iter()
                .map(|(name, found)| (name, found.is_some()))
                .collect();
            hash_of(&(
                signature.some_value().map(|name| ctx.text_of(name)),
                equations,
                format!(
                    "{:?} {:?}",
                    builtins.first_root.map(global),
                    builtins.first_blocking.map(global)
                ),
            ))
        }
        "statics" => hash_of(
            &signature
                .statics()
                .map(|(id, _)| global(id))
                .collect::<Vec<_>>(),
        ),
        "devices" => hash_of(
            &signature
                .devices()
                .map(|(value, device)| (global(value), global(device)))
                .collect::<Vec<_>>(),
        ),
        // What a reader of the table asks is whether there is an action.
        "actions" => {
            let was = read_set::pause();
            let any = signature.has_actions();
            read_set::resume(was);
            hash_of(&any)
        }
        _ => 0,
    }
}

/// The reads noted while a body was elaborated, as targets, leaving out
/// what the statement made itself and the body of its own global.
fn targets(
    ctx: &Ctx<'_, '_>,
    state: &State,
    reads: Vec<Read>,
    own: Option<GlobalId>,
) -> Option<Vec<Target>> {
    let current = state.current.as_ref()?;
    targets_from(ctx, state, reads, own, current.starts)
}

/// The same, for a statement that made what is past `starts`.
fn targets_from(
    ctx: &Ctx<'_, '_>,
    state: &State,
    reads: Vec<Read>,
    own: Option<GlobalId>,
    starts: [u32; 4],
) -> Option<Vec<Target>> {
    let made = |kind: Kind, index: u32| index >= starts[kind as usize];
    let key = |kind: Kind, index: u32| state.key_of(kind, index);
    let session = ctx.session();
    let mut found = Vec::new();
    for read in reads {
        let target = match read {
            Read::Decl(id) if !made(Kind::Global, id.index()) => {
                let (stmt, local) = key(Kind::Global, id.index());
                Target::TypeOf(Key::Global(stmt, local))
            }
            Read::Body(id) if !made(Kind::Global, id.index()) && Some(id) != own => {
                let (stmt, local) = key(Kind::Global, id.index());
                Target::BodyOf(Key::Global(stmt, local))
            }
            Read::HasBody(id) if !made(Kind::Global, id.index()) && Some(id) != own => {
                let (stmt, local) = key(Kind::Global, id.index());
                Target::Has(Key::Global(stmt, local))
            }
            Read::TypeCon(id) if !made(Kind::TypeCon, id.index()) => {
                let (stmt, local) = key(Kind::TypeCon, id.index());
                Target::TypeCon(Key::TypeCon(stmt, local))
            }
            Read::Ctor(id) if !made(Kind::Ctor, id.index()) => {
                let (stmt, local) = key(Kind::Ctor, id.index());
                Target::Ctor(Key::Ctor(stmt, local))
            }
            Read::Table(name) => Target::Table(name.to_string()),
            Read::Builtin(at) => match Known::ALL.get(at as usize) {
                Some(known) => Target::Builtin(known.name().to_string()),
                None => continue,
            },
            Read::Derived(table, id) if !made(Kind::Global, id.index()) && Some(id) != own => {
                let (stmt, local) = key(Kind::Global, id.index());
                Target::Derived(table.to_string(), Key::Global(stmt, local))
            }
            Read::Name {
                member,
                module,
                name,
                ..
            } => Target::Name(
                member,
                session.name_of(ModuleId::new(module)).to_string(),
                name,
            ),
            _ => continue,
        };
        found.push(target);
    }
    found.sort();
    found.dedup();
    Some(found)
}

fn entry_dir(hash: u64) -> Option<PathBuf> {
    Some(config()?.dir.join(format!("{hash:016x}")))
}

fn write_entry(state: &mut State, hash: u64, entry: &Entry) {
    let Some(dir) = entry_dir(hash) else {
        return;
    };
    let mut writer = Writer::new();
    entry.put(&mut writer);
    let Ok(bytes) = writer.finish() else {
        state.refuse("unwritable");
        return;
    };
    let name = format!("{:016x}", lus_image::checksum(&bytes));
    let file = dir.join(&name);
    if file.exists() {
        return;
    }
    let partial = dir.join(format!("{name}.{}", std::process::id()));
    let written = std::fs::create_dir_all(&dir)
        .and_then(|()| std::fs::write(&partial, &bytes))
        .and_then(|()| std::fs::rename(&partial, &file));
    match written {
        Ok(()) => state.written += 1,
        Err(_) => {
            let _ = std::fs::remove_file(&partial);
            state.refuse("io");
        }
    }
}

fn read_entries(hash: u64) -> Vec<Entry> {
    let Some(dir) = entry_dir(hash) else {
        return Vec::new();
    };
    let Ok(listed) = std::fs::read_dir(&dir) else {
        return Vec::new();
    };
    let mut names: Vec<PathBuf> = listed
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_none())
        .collect();
    names.sort();
    names
        .iter()
        .filter_map(|path| {
            let bytes = std::fs::read(path).ok()?;
            let mut reader = Reader::new(&bytes);
            let entry = Entry::get(&mut reader).ok()?;
            (reader.left() == 0).then_some(entry)
        })
        .collect()
}

/// The entries of the statement being elaborated, read once.
fn entries_of(ctx: &mut Ctx<'_, '_>) -> Option<std::rc::Rc<Vec<Entry>>> {
    let state = ctx.cache_mut()?;
    if let Some(found) = &state.entries {
        return Some(found.clone());
    }
    let hash = state.current.as_ref()?.hash;
    let found = std::rc::Rc::new(read_entries(hash));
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

/// The fuels an entry of the statement being elaborated ended with, when
/// it has fuels and all its reads hold: the attempts start from them.
pub(crate) fn fuels_to_try(ctx: &mut Ctx<'_, '_>, closed: &mut Table) -> Option<Vec<SourceExpr>> {
    let state = ctx.cache()?;
    let current = state.current.as_ref()?;
    let (tree, base) = current.base?;
    let entries = entries_of(ctx)?;
    let state = ctx.cache()?;
    let found = entries.iter().find(|entry| {
        !entry.fuels.is_empty()
            && entry
                .reads
                .iter()
                .all(|(target, value)| value_of(ctx, closed, state, target) == Some(*value))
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
    let hash = current.hash;
    let expected_hash = match expected {
        Some(global) => {
            let ty = ctx.cx().signature().global(global)?.ty;
            Some(term_hash(ctx, state, ty)?)
        }
        None => None,
    };
    let clock = std::time::Instant::now();
    let _ = hash;
    let entries = entries_of(ctx)?;
    let entries: Vec<Entry> = entries.iter().cloned().collect();
    let read_time = clock.elapsed();
    let debug = std::env::var_os("LUS_CACHE_DEBUG").is_some();
    if debug && entries.is_empty() {
        let key = ctx
            .cache()
            .and_then(|state| state.current.as_ref())
            .map_or("", |c| c.key.as_str());
        eprintln!("cache: {key}: no entry");
    }
    let mut chosen = None;
    let fuels_now = relative_fuels(ctx.cache()?, &ctx.fuelled_sites());
    for entry in entries {
        if Some(&entry.fuels) != fuels_now.as_ref() {
            continue;
        }
        if entry.expected != expected_hash {
            if debug {
                let key = ctx
                    .cache()
                    .and_then(|state| state.current.as_ref())
                    .map_or("", |c| c.key.as_str());
                eprintln!("cache: {key}: checked against another type");
            }
            continue;
        }
        let state = ctx.cache()?;
        let broken = entry
            .reads
            .iter()
            .find(|(target, value)| value_of(ctx, closed, state, target) != Some(*value));
        if let Some((target, _)) = broken {
            if std::env::var_os("LUS_CACHE_DEBUG").is_some() {
                let key = state
                    .current
                    .as_ref()
                    .map_or("", |current| current.key.as_str());
                eprintln!("cache: {key}: {target:?} reads otherwise");
            }
        } else {
            chosen = Some(entry);
            break;
        }
    }
    let checked_time = clock.elapsed() - read_time;
    if let Some(state) = ctx.cache_mut() {
        state.timing[0] += read_time;
        state.timing[1] += checked_time;
    }
    if let Some(entry) = chosen {
        let clock = std::time::Instant::now();
        let loaded = load(ctx, &entry);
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
            None if debug => {
                let key = ctx
                    .cache()
                    .and_then(|state| state.current.as_ref())
                    .map_or("", |c| c.key.as_str());
                eprintln!("cache: {key}: not read back");
            }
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
        expected: expected_hash,
    });
    read_set::start();
    None
}

/// Reads an entry into the run: its terms, its levels and their
/// constraints.
fn load(ctx: &mut Ctx<'_, '_>, entry: &Entry) -> Option<Loaded> {
    let state = ctx.cache()?;
    let signature = ctx.cx().signature();
    let [globals, type_cons, ctors, levels] = counts(ctx);
    let _ = signature;
    // The levels the body made come after those the run has now.
    let first_level = levels;
    let mut outside = Vec::with_capacity(entry.outside.len());
    let mut names = Vec::new();
    // A function that declares its global as its signature is read gets
    // it right after the piece is read back, at the next id: the body and
    // the type may name it.
    let global_limit = globals + u32::from(entry.ty.is_some());
    let type_limit = type_cons + count_of(entry.types.len());
    let ctor_limit = ctors + count_of(entry.ctors.len());
    for key in &entry.outside {
        let index = match key {
            Key::Global(stmt, local) => state.resolve(Kind::Global, stmt, *local, global_limit)?,
            Key::TypeCon(stmt, local) => state.resolve(Kind::TypeCon, stmt, *local, type_limit)?,
            Key::Ctor(stmt, local) => state.resolve(Kind::Ctor, stmt, *local, ctor_limit)?,
            Key::Level(stmt, local) => level_index(state, stmt, *local, first_level, entry.levels)?,
            Key::Name(text) => {
                names.push((outside.len(), text.clone()));
                0
            }
            Key::Equation(name) => equations(ctx)
                .into_iter()
                .find(|(found, _)| found == name)
                .and_then(|(_, id)| id)?
                .index(),
        };
        outside.push(index);
    }
    let mut edges = Vec::with_capacity(entry.edges.len());
    for (from, to, strict) in &entry.edges {
        let (Key::Level(a, i), Key::Level(b, j)) = (from, to) else {
            return None;
        };
        edges.push((
            level_index(state, a, *i, first_level, entry.levels)?,
            level_index(state, b, *j, first_level, entry.levels)?,
            *strict,
        ));
    }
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
    // Each place of the statement gets one origin, where the statement
    // stands now.
    let start = ctx.cache()?.current.as_ref()?.span.0;
    let mut origins: BTreeMap<(u32, u32), Origin> = BTreeMap::new();
    for (_, place) in &entry.piece.places {
        if !origins.contains_key(place) {
            let span = lus_diag::span::Span {
                start: start.checked_add(place.0)?,
                end: start.checked_add(place.1)?,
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
        && make_types(ctx, entry, &imported, (type_cons, ctors), first_level).is_none()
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
    first_level: u32,
) -> Option<()> {
    let state = ctx.cache()?;
    let mut levels = Vec::with_capacity(entry.types.len());
    for made in &entry.types {
        let Key::Level(stmt, local) = &made.level else {
            return None;
        };
        levels.push(level_index(state, stmt, *local, first_level, entry.levels)?);
    }
    let mut syms = Vec::with_capacity(entry.ctors.len());
    for made in &entry.ctors {
        syms.push(ctx.session().interner.find(&made.sym)?);
    }
    let module = ctx.module();
    let item = state.current.as_ref()?.item;
    for (at, (made, level)) in entry.types.iter().zip(&levels).enumerate() {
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

/// The index of a level of an entry: one of the statement being elaborated
/// past those it had made, the body's own, or one of another statement.
fn level_index(state: &State, stmt: &str, local: u32, first: u32, made: u32) -> Option<u32> {
    if let Some(current) = state.current.as_ref().filter(|current| current.key == stmt) {
        let index = current.starts[Kind::Level as usize].checked_add(local)?;
        return (index < first.checked_add(made)?).then_some(index);
    }
    state.resolve(Kind::Level, stmt, local, first)
}

/// After the body of the definition of `item` is elaborated into `body`
/// for `global`, with its type when none was written: the entry the
/// statement will write if it ends with nothing an entry cannot hold.
pub(crate) fn after_body(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    global: GlobalId,
    body: TermId,
    ty: Option<TermId>,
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
    let state = match ctx.cache_mut() {
        Some(state) => state,
        None => return,
    };
    if made_globals != u32::from(own_made) {
        state.refuse("makes globals");
        return;
    }
    let Some(state) = ctx.cache() else {
        return;
    };
    let own = Some(global);
    let Some(targets) = targets(ctx, state, reads, own) else {
        return;
    };
    let mut values = Vec::with_capacity(targets.len());
    for target in targets {
        // A name of the table the statement gave itself is read of what it
        // made: no earlier statement answers for it.
        if let Target::Builtin(name) = &target
            && let Some(Some(key)) = builtin_key(ctx, state, name)
            && made_here(state, &key)
        {
            continue;
        }
        match value_of(ctx, closed, state, &target) {
            Some(value) => values.push((target, value)),
            None => {
                if let Some(state) = ctx.cache_mut() {
                    state.refuse("a read with no value");
                }
                return;
            }
        }
    }
    let level_key = |id: LevelId| match outside_key(ctx, state, Outside::Level(id)) {
        key @ Key::Level(..) => key,
        _ => Key::Name(String::new()),
    };
    let edges: Vec<(Key, Key, bool)> = ctx
        .levels()
        .edges()
        .get(recording.edges as usize..)
        .unwrap_or(&[])
        .iter()
        .map(|edge| (level_key(edge.from), level_key(edge.to), edge.strict))
        .collect();
    let _ = (body, ty);
    let (file, span) = state
        .current
        .as_ref()
        .map_or((lus_diag::span::FileId::new(0), (0, 0)), |current| {
            (current.file, current.span)
        });
    let item = match state.current.as_ref() {
        Some(current) => current.item,
        None => return,
    };
    let pending = Pending {
        item,
        type_cons: (recording.type_cons, type_cons),
        ctors: (recording.ctors, ctors),
        fuels: Vec::new(),
        file,
        span,
        reads: values,
        expected: recording.expected,
        global,
        own_made,
        levels: levels - recording.levels,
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
    finish_entries(ctx, info);
    if let Some(state) = ctx.cache_mut() {
        state.timing[3] += clock.elapsed();
    }
}

fn finish_entries(ctx: &mut Ctx<'_, '_>, info: &lus_core::check::CheckInfo) {
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let finished = std::mem::take(&mut state.finished);
    for (hash, pending) in finished {
        if let Some(entry) = entry_of(ctx, info, pending)
            && let Some(state) = ctx.cache_mut()
        {
            write_entry(state, hash, &entry);
        }
    }
}

/// The entry of a body whose statement ended clean: its terms read off its
/// global as the statement left them.
fn entry_of(
    ctx: &mut Ctx<'_, '_>,
    info: &lus_core::check::CheckInfo,
    pending: Pending,
) -> Option<Entry> {
    let decl = *ctx.cx().signature().global(pending.global)?;
    let body = decl.body()?;
    let state = ctx.cache()?;
    let hash = |outside: Outside| outside_hash(ctx, state, outside);
    let known = |id| identified(ctx, id);
    // A node keeps where it came from by the bytes of its statement it
    // stands for, so a statement moved in its file still points right.
    let (file, (start, end)) = (pending.file, pending.span);
    let place = |origin: Origin| {
        if origin.is_checker() {
            return None;
        }
        let loc = ctx.loc(origin);
        (loc.file == file && loc.span.start >= start && loc.span.end <= end)
            .then(|| (loc.span.start - start, loc.span.end - start))
    };
    let mut export = Export::new(ctx.cx().store(), &hash, &known).with_places(&place);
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
    let debug = std::env::var_os("LUS_CACHE_DEBUG").is_some();
    for at in pending.type_cons.0..pending.type_cons.1 {
        let id = TypeConId::new(at);
        let decl = ctx.cx().signature().type_con(id)?.clone();
        let Some(info) = ctx.type_info(id) else {
            if debug {
                eprintln!("cache: a type with no info");
            }
            return None;
        };
        types.push(TypeOut {
            name: ctx.text_of(decl.name),
            params: export.telescope(decl.params).ok()?,
            indices: export.telescope(decl.indices).ok()?,
            level: outside_key(ctx, state, Outside::Level(decl.level)),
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
            if debug {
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
    if std::env::var_os("LUS_CACHE_DEBUG").is_some() {
        let key = state.owners[Kind::Global as usize]
            .get(global.index() as usize)
            .and_then(|&(stmt, _)| state.keys.get(stmt as usize))
            .cloned()
            .unwrap_or_default();
        eprintln!(
            "cache: {key}: lets {:?} marks {:?}; let_marks has {}, erased {:?}",
            export.let_places(),
            passes.as_ref().map(|passes| passes.lets.clone()),
            info.let_marks.len(),
            info.erased.get(global.index() as usize)
        );
    }
    let piece = export.finish();
    let reads = pending.reads;
    if std::env::var_os("LUS_CACHE_DEBUG").is_some() {
        let bare = piece
            .ops
            .iter()
            .filter(|op| matches!(op, lus_core::store::portable::Op::Decided(data) if data.certificate.is_none()))
            .count();
        if bare > 0 {
            let key = state
                .current
                .as_ref()
                .map_or("", |current| current.key.as_str());
            eprintln!("cache: {key}: {bare} decided holes with no evidence written");
        }
    }
    let outside: Vec<Key> = piece
        .outside
        .iter()
        .map(|outside| outside_key(ctx, state, *outside))
        .collect();
    Some(Entry {
        reads,
        expected: pending.expected,
        piece,
        outside,
        body: body_at,
        ty: ty_at,
        levels: pending.levels,
        edges: pending.edges,
        fuels: pending.fuels,
        passes,
        types,
        ctors,
    })
}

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
    let Some(targets) = targets_from(ctx, state, reads, Some(global), stmt.starts) else {
        return;
    };
    let mut values = Vec::with_capacity(targets.len());
    for target in targets {
        let Some(value) = value_of(ctx, closed, state, &target) else {
            return;
        };
        values.push((target, value));
    }
    if let Some(state) = ctx.cache_mut() {
        state.passed.insert(global, values);
        let per_part = state.per_part;
        state.passed_per_part.insert(global, per_part);
    }
}

/// Says whether the passes about to run, and running until the next call,
/// run over a part as the elaborator left it.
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
    taken
        .reads
        .iter()
        .all(|(target, value)| value_of(ctx, closed, state, target) == Some(*value))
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
    if !config().is_some_and(|config| config.say) {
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

/// The hash of what stands outside a piece, by its id in this run. It is
/// only for a test that reads a piece back into the run that wrote it.
fn same_run_hash(outside: Outside) -> u64 {
    hash_of(&outside)
}

/// Whether `LUS_CACHE_SELFTEST` asks each statement to be written as a piece
/// and read back.
pub(crate) fn self_test_on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LUS_CACHE_SELFTEST").is_some())
}

/// Writes the type and the body of each global from `first` on as a piece,
/// reads the piece back into the store, and says on standard error where
/// what was read back differs from what was written.
pub(crate) fn self_test(run: &mut Elaboration<'_, '_>, first: u32, own: Option<GlobalId>) {
    let count = run.ctx().cx().signature().global_count();
    let mut globals: Vec<GlobalId> = (first..count).map(GlobalId::new).collect();
    if let Some(own) = own
        && own.index() < first
    {
        globals.push(own);
    }
    for global in globals {
        let Some(decl) = run.ctx().cx().signature().global(global).copied() else {
            continue;
        };
        let roots: Vec<_> = std::iter::once(decl.ty).chain(decl.body()).collect();
        let (piece, places, hashes) = {
            let store = run.ctx().cx().store();
            let mut export = Export::new(store, &same_run_hash, &|_| false);
            let mut places = Vec::new();
            for root in &roots {
                match export.term(*root) {
                    Ok(at) => places.push(at),
                    Err(error) => {
                        eprintln!(
                            "self test: global {} not written: {error:?}",
                            global.index()
                        );
                        return;
                    }
                }
            }
            let hashes: Vec<u64> = places.iter().map(|at| export.hash_of(*at)).collect();
            (export.finish(), places, hashes)
        };
        let outside: Vec<u32> = piece
            .outside
            .iter()
            .map(|outside| match outside {
                Outside::Global(id) => id.index(),
                Outside::TypeCon(id) => id.index(),
                Outside::Ctor(id) => id.index(),
                Outside::Level(id) => id.index(),
                Outside::Name(name) => name.0,
                Outside::Decided(id) => id.index(),
            })
            .collect();
        let imported = match run.ctx_mut().cx_mut().store_mut().import(&piece, &outside) {
            Ok(imported) => imported,
            Err(error) => {
                eprintln!(
                    "self test: global {} not read back: {error:?}",
                    global.index()
                );
                continue;
            }
        };
        let store = run.ctx().cx().store();
        let mut again = Export::new(store, &same_run_hash, &|_| false);
        for (place, hash) in places.iter().zip(&hashes) {
            let back = imported.term(*place);
            match again.term(back) {
                Ok(at) if again.hash_of(at) == *hash => {}
                Ok(_) => eprintln!("self test: global {} read back differs", global.index()),
                Err(error) => {
                    eprintln!(
                        "self test: global {} read back unreadable: {error:?}",
                        global.index()
                    );
                }
            }
        }
    }
}

/// The verdicts kept for globals of this run whose reads hold. None yet:
/// the store of verdicts comes with the store of entries.
pub(crate) fn verdict_offers(
    _run: &mut Elaboration<'_, '_>,
    _globals: &[GlobalId],
) -> Vec<crate::verdicts::Offer> {
    Vec::new()
}

/// Keeps what the kernel found. Nothing yet: see [`verdict_offers`].
pub(crate) fn keep_verdicts(_run: &mut Elaboration<'_, '_>, _found: Vec<crate::verdicts::Found>) {}

/// A decision of a hole an earlier run kept for a problem of the same
/// shape, whose reads hold now, moved into this run.
#[allow(dead_code)]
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

/// The decisions kept for a problem whose shape hashes to `key`, which
/// names `outside` outside itself in this run, whose reads hold. None yet:
/// the store of decisions comes with the store of entries.
#[allow(dead_code)]
pub(crate) fn decision_candidates(
    _ctx: &Ctx<'_, '_>,
    _key: &lus_image::hash::Hash,
    _outside: &[Outside],
) -> Vec<TakenDecision> {
    Vec::new()
}

/// Keeps a decision: the problem's key and what it names outside in this
/// run, what the decision made, and what it read. Nothing yet: see
/// [`decision_candidates`].
#[allow(dead_code)]
pub(crate) fn keep_decision(
    _ctx: &mut Ctx<'_, '_>,
    _key: lus_image::hash::Hash,
    _outside: Vec<Outside>,
    _piece: Piece,
    _reads: Vec<Read>,
) {
}
