//! Entries of the bodies of top-level definitions, kept for a later run that
//! takes them in place of elaborating a body again.
//!
//! An entry is found by the key of its statement: its tokens without
//! layout, the name of its item and the name of its module (`key`). It
//! holds the body's terms as a piece of the store
//! (`lus_term::store::portable`), the universe levels it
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
pub(crate) mod values;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::check::closed::Table;
use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};
use lus_syntax::ast::StmtId;
use lus_term::ids::{CtorId, GlobalId, LevelId, Name, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::read_set::{self, Derived, Read};
use lus_term::store::portable::{Export, Outside, PieceImage};

use self::key::Tokens;
use self::slots::{Entity, Of, Parts, Reads, Recorder};
use self::values::Run;
use crate::ctx::{Ctx, SourceExpr};
use crate::items::ItemRef;
use crate::session::ModuleId;
use crate::top::Elaboration;

/// The version of the bytes of what the cache keeps. It is part of the
/// identity of the compiler, which names the store, so no row repeats it.
const VERSION: u32 = 26;

/// Whether two verdicts of the kernel, each in its bytes with the map that
/// moves its ids into one run, say the same of that run.
pub type SameVerdicts =
    fn(&[u8], &mut dyn lus_term::ids::Relocate, &[u8], &mut dyn lus_term::ids::Relocate) -> bool;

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

/// The cache a run takes from and keeps into: the store, opened once for a
/// command, and how the run uses it. The driver makes one and hands it to
/// the elaborator; a run given none takes and keeps nothing.
pub struct Cache {
    store: lus_cache::Store,
    verify: bool,
    say: bool,
    debug: bool,
    /// How `verify` tells whether two verdicts of the kernel say the same,
    /// each with the map that moves its ids into this run: the bytes are the
    /// kernel's, and a run that numbers what a verdict names otherwise
    /// writes other bytes for the same verdict.
    same_verdicts: std::cell::Cell<Option<SameVerdicts>>,
    /// What a run under `verify` made that differs from what it would have
    /// taken, one line each.
    differences: RefCell<Vec<String>>,
}

impl Cache {
    /// The cache of `lus check`: on unless `LUS_CACHE` says `off`, in the
    /// directory `LUS_CACHE_DIR` names or the user's cache directory, and
    /// comparing in place of taking when `LUS_CACHE` says `verify`. `None`
    /// when it is off or the store cannot be opened.
    ///
    /// # Cost
    ///
    /// A few reads of the environment and one opening of the store.
    pub fn for_check() -> Option<Rc<Cache>> {
        Cache::open(&lus_cache::Config::from_env(
            identity(),
            lus_cache::Mode::On,
        ))
    }

    /// The cache `config` describes; `None` when it is off or its store
    /// cannot be opened.
    ///
    /// # Cost
    ///
    /// One opening of the store, and one look at whether it holds entries.
    pub fn open(config: &lus_cache::Config) -> Option<Rc<Cache>> {
        if config.mode == lus_cache::Mode::Off {
            return None;
        }
        let store = lus_cache::Store::open(config)?;
        Some(Rc::new(Cache {
            store,
            verify: config.mode == lus_cache::Mode::Verify,
            say: config.say,
            debug: std::env::var_os("LUS_CACHE_DEBUG").is_some(),
            same_verdicts: std::cell::Cell::new(None),
            differences: RefCell::new(Vec::new()),
        }))
    }

    /// Gives `verify` the kernel's comparison of two verdicts.
    pub fn compare_verdicts_by(&self, same: SameVerdicts) {
        self.same_verdicts.set(Some(same));
    }

    /// The store.
    pub fn store(&self) -> &lus_cache::Store {
        &self.store
    }

    /// Whether the cache checks what it keeps instead of taking it.
    pub fn verifies(&self) -> bool {
        self.verify
    }

    /// What the runs under `verify` made that differs from what they would
    /// have taken, one line each, since the last call.
    pub fn take_differences(&self) -> Vec<String> {
        std::mem::take(&mut *self.differences.borrow_mut())
    }

    /// Notes that what a run made differs from what it would have taken.
    fn differ(&self, what: String) {
        self.differences.borrow_mut().push(what);
    }
}

/// What a run under `verify` would have taken for a statement in place of
/// elaborating it, to compare with what it made.
struct Would {
    /// The name of the statement, to say.
    name: String,
    /// Whether it is an entry of the statement whole.
    whole: bool,
    entry: Entry,
    binding: slots::Binding,
    fuels: Vec<i64>,
}

/// Every reference an entry holds, to change.
fn entry_refs(entry: &mut Entry) -> Vec<&mut Ref> {
    let mut refs: Vec<&mut Ref> = entry.outside.iter_mut().collect();
    for (from, to, _, _) in &mut entry.edges {
        refs.push(from);
        refs.push(to);
    }
    entry.notes.refs(&mut refs);
    for made in &mut entry.types {
        refs.push(&mut made.level);
        if let Some((global, former)) = &mut made.former {
            refs.push(global);
            former.refs(&mut refs);
        }
    }
    if let Some(whole) = &mut entry.whole {
        for global in &mut whole.globals {
            refs.extend(global.cell.as_mut().map(|(_, _, access)| access));
            refs.extend(global.device.as_mut());
            if let Some(scheme) = &mut global.marks.scheme {
                scheme.refs(&mut refs);
            }
            if let Some(((_, ty), (_, body))) = &mut global.shapes {
                refs.extend(ty.iter_mut());
                refs.extend(body.iter_mut());
            }
        }
        refs.extend(whole.knowns.iter_mut().map(|(_, reference)| reference));
    }
    refs
}

/// The entry with each slot it names replaced by what the slot stands for
/// under `binding`: two entries whose reads number their slots apart then
/// compare alike when they name the same things.
fn bound_entry(entry: &Entry, binding: &slots::Binding) -> Entry {
    let mut entry = entry.clone();
    for reference in entry_refs(&mut entry) {
        if let Ref::Slot(slot) = reference {
            *reference = Ref::Name(format!("{:?}", binding.get(*slot)));
        }
    }
    entry
}

/// How what a statement made differs from what a run would have taken for
/// it, when it does: the entry the statement made is `kept`, whose bytes
/// are `held` and whose slots stand for `bound`.
fn difference(would: &Would, kept: &Kept, held: &[u8], bound: &[Entity]) -> Option<String> {
    if would.whole != kept.whole {
        return Some("is taken whole and made as a body, or the other way".to_string());
    }
    if would.fuels != kept.fuels {
        return Some("is made with other fuels".to_string());
    }
    let Some(made) = open_entry(held) else {
        return Some("keeps an entry that cannot be read".to_string());
    };
    fn same<T: Image>(one: &T, other: &T) -> bool {
        row_bytes(one) == row_bytes(other)
    }
    let was = bound_entry(&would.entry, &would.binding);
    let made = bound_entry(
        &made,
        &slots::Binding::known(bound.iter().copied().map(Some).collect()),
    );
    // The piece lists what its terms name by the ids of the run that wrote
    // it, which another run gives otherwise; what each stands for is the
    // entry's references, compared below. So the terms are the ops and
    // their places.
    let terms = match (
        read_row::<lus_term::store::portable::Piece>(&was.piece.0),
        read_row::<lus_term::store::portable::Piece>(&made.piece.0),
    ) {
        (Some(one), Some(other)) => {
            one.ops == other.ops && one.places == other.places && one.placed == other.placed
        }
        _ => same(&was.piece, &made.piece),
    };
    let fields = [
        ("terms", terms),
        ("things its terms name", same(&was.outside, &made.outside)),
        ("body", was.body == made.body && was.ty == made.ty),
        (
            "levels",
            was.levels == made.levels
                && same(&was.edges, &made.edges)
                && same(&was.notes, &made.notes),
        ),
        // What the passes found, and not what they read: the reads are
        // what a later run checks, and two runs may note them otherwise.
        (
            "passes",
            match (&was.passes, &made.passes) {
                (Some(one), Some(other)) => {
                    one.per_part == other.per_part
                        && one.erased == other.erased
                        && one.may_not_end == other.may_not_end
                        && one.holds_endless == other.holds_endless
                        && one.held == other.held
                        && one.action == other.action
                        && one.certificates == other.certificates
                        && one.lets == other.lets
                        && one.loops == other.loops
                        && one.fixes == other.fixes
                }
                (one, other) => one.is_none() && other.is_none(),
            },
        ),
        // What the passes found of each type former, and not what they read.
        (
            "passes of types",
            was.type_passes.len() == made.type_passes.len()
                && was
                    .type_passes
                    .iter()
                    .zip(&made.type_passes)
                    .all(|(one, other)| {
                        one.per_part == other.per_part
                            && one.positive == other.positive
                            && one.code_only == other.code_only
                    }),
        ),
        (
            "types",
            same(&was.types, &made.types) && same(&was.ctors, &made.ctors),
        ),
        ("globals", same(&was.whole, &made.whole)),
    ];
    let differ: Vec<&str> = fields
        .iter()
        .filter(|(_, same)| !same)
        .map(|(name, _)| *name)
        .collect();
    (!differ.is_empty()).then(|| format!("makes other {}", differ.join(", ")))
}

// ---- the store -------------------------------------------------------------

/// What the bytes of a row hold, when they hold one whole and nothing after.
fn read_row<T: Image>(bytes: &[u8]) -> Option<T> {
    let mut reader = Reader::new(bytes);
    let value = T::get(&mut reader).ok()?;
    (reader.left() == 0).then_some(value)
}

/// The bytes of a row that holds `value`.
fn row_bytes<T: Image>(value: &T) -> Option<Vec<u8>> {
    let mut writer = Writer::new();
    value.put(&mut writer);
    writer.finish().ok()
}

/// Whether the cache says on standard error why it takes or refuses
/// each thing, as `LUS_CACHE_DEBUG` asks.
fn debugs(ctx: &Ctx<'_, '_>) -> bool {
    ctx.cache().is_some_and(|state| state.cache.debug)
}

/// The rows kept under a key, oldest first, each with its id to mark used.
fn rows(cache: &Cache, table: lus_cache::Table, key: &Hash) -> Vec<lus_cache::Row> {
    cache.store.rows(table, key)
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

/// An entry of a statement as the store keeps it: what a check of it
/// reads, and the sum that names what it holds, which only the entry taken
/// reads.
#[derive(Clone, Debug)]
pub(crate) struct Kept {
    reads: Reads,
    /// The shape of the type the body was checked against, and the slots of
    /// what it names, when its global was declared before the body.
    expected: Option<(Hash, Vec<u32>)>,
    fuels: Vec<i64>,
    /// Whether it is of the statement whole.
    whole: bool,
    /// The sum of the row of its [`Entry`] in [`lus_cache::Table::Entry`],
    /// under the same key.
    entry: [u8; 16],
}

lus_image::image_struct!(Kept {
    reads,
    expected,
    fuels,
    whole,
    entry
});

/// The entry of the statement of `key` its row names by `sum`, read once
/// the reads of the row hold; its row is marked used.
fn entry_named(cache: &Cache, key: &Hash, sum: &[u8; 16]) -> Option<Entry> {
    let row = cache
        .store
        .rows_named(lus_cache::Table::Entry, &[(*key, *sum)])
        .pop()
        .flatten()?;
    cache.store.used(&[row.id]);
    open_entry(&row.bytes)
}

/// The entry `bytes` hold.
fn open_entry(bytes: &[u8]) -> Option<Entry> {
    read_row(bytes)
}

/// A constraint between two levels as an entry keeps it: the lower level,
/// the higher, how many steps the higher is above, and the place of the
/// statement it came from, if any.
type KeptEdge = (Ref, Ref, u32, Option<(u32, u32)>);

/// What an entry holds: the terms of a body or of a statement, in slots,
/// and what the statement made.
#[derive(Clone, Debug)]
pub(crate) struct Entry {
    /// The image of the piece of its terms, whose ops are read as they are
    /// added to the store.
    piece: lus_image::Bytes,
    outside: Vec<Ref>,
    body: u32,
    ty: Option<u32>,
    levels: u32,
    edges: Vec<KeptEdge>,
    /// The marks, inner levels and links the statement noted.
    notes: NotesOut,
    passes: Option<Passes>,
    types: Vec<TypeOut>,
    ctors: Vec<CtorOut>,
    /// What the statement left besides, when it is taken whole.
    whole: Option<Whole>,
    /// What the passes over the type formers found of each it made, in
    /// order, when they found it of each one alone; else empty.
    type_passes: Vec<TypePasses>,
}

lus_image::image_struct!(Entry {
    piece,
    outside,
    body,
    ty,
    levels,
    edges,
    notes,
    passes,
    types,
    ctors,
    whole,
    type_passes
});

/// What the passes over a type former found of it, and what they read to
/// find it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TypePasses {
    /// As [`Passes::per_part`].
    per_part: bool,
    /// The image of what they read, with the type former's module and the
    /// type former itself as the first two slots.
    reads: lus_image::Bytes,
    /// What the tables of the passes said, as they read them, of each type
    /// former and constructor they read that is not this one: its positive
    /// parameters, or the fields of it only code that runs calls. By slot.
    formers: Vec<(u32, Vec<bool>)>,
    ctors: Vec<(u32, Vec<bool>)>,
    /// Which of its parameters it uses only positively.
    positive: Vec<bool>,
    /// For each of its constructors, in order, the fields only code that
    /// runs calls.
    code_only: Vec<Vec<bool>>,
}

lus_image::image_struct!(TypePasses {
    per_part,
    reads,
    formers,
    ctors,
    positive,
    code_only
});

/// What the passes over a type former read, while its statement waits to
/// keep its entry.
struct TypePassed {
    per_part: bool,
    reads: Reads,
    formers: Vec<(u32, Vec<bool>)>,
    ctors: Vec<(u32, Vec<bool>)>,
}

/// The origin of each place of a piece, where the statement that starts
/// at `start` stands now, made in the order the piece names the places.
///
/// # Cost
///
/// One origin for each place.
fn place_origins(
    ctx: &mut Ctx<'_, '_>,
    places: &[(u32, u32)],
    tokens: &Tokens,
    start: u32,
) -> Option<Vec<Origin>> {
    places
        .iter()
        .map(|place| place_origin(ctx, *place, tokens, start))
        .collect()
}

/// The origin of one place of a statement, as [`place_origins`] gives it.
fn place_origin(
    ctx: &mut Ctx<'_, '_>,
    place: (u32, u32),
    tokens: &Tokens,
    start: u32,
) -> Option<Origin> {
    let (from, to) = tokens.span(place)?;
    let span = lus_diag::span::Span {
        start: start.checked_add(from)?,
        end: start.checked_add(to)?,
    };
    Some(ctx.origin_of_span(span))
}

/// What the record of a piece keeps of one verdict: the globals it is of,
/// the key and the sum of the row of the kernel's bytes, and what each slot
/// of its reads stood for.
#[derive(Clone, Debug)]
struct VerdictKept {
    members: Vec<u32>,
    key: Hash,
    sum: [u8; 16],
    binding: lus_image::Words,
}

lus_image::image_struct!(VerdictKept {
    members,
    key,
    sum,
    binding
});

/// The record of the verdicts of a module, under its prefix: each verdict
/// offered or accepted for one of its globals. Where the run cuts the module
/// into the pieces it sends the kernel's thread follows how much the store
/// grew, which taking a statement and elaborating it make differ, so the
/// record is of the whole module, and each piece is offered the verdicts
/// that fall in it.
#[derive(Clone, Debug, Default)]
struct PieceRecord {
    verdicts: Vec<VerdictKept>,
}

lus_image::image_struct!(PieceRecord { verdicts });

/// A piece sent this run, and what its record keeps.
struct PieceMade {
    key: Hash,
    globals: (u32, u32),
    verdicts: Vec<VerdictKept>,
    /// Whether it was offered from a record, and has nothing new since.
    as_recorded: bool,
}

/// The record of the passes over a piece, under the prefix of its module
/// and the ranges of the piece: its groups of globals, in the order the
/// passes went over them. The same prefix makes the same bodies, so the
/// groups are those an earlier run found, with no edge read again.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct PassesRecord {
    groups: Vec<PassesGroup>,
}

lus_image::image_struct!(PassesRecord { groups });

/// A group of the passes over a piece.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct PassesGroup {
    members: Vec<u32>,
    /// When the passes of the group were taken from the entries of its
    /// members, the sum of each entry; else empty. The same prefix and the
    /// same entries make the same reads, so what held then holds now.
    taken: Vec<[u8; 16]>,
}

lus_image::image_struct!(PassesGroup { members, taken });

/// The sum of the bytes of a record of a module, which names it among the
/// records of other runs.
fn record_sum(bytes: &[u8]) -> Hash {
    Hasher::new("luminus cache 1 module record")
        .sized(bytes)
        .finish_hash()
}

/// The key of the record of the groups of the passes over a whole module,
/// under the record of the module whose bytes sum to `record`: the same
/// record makes the same statements of the same entries under the same
/// anchors, so the same bodies and the same groups, wherever the run puts
/// the module. A group never spans two pieces, since a cycle goes through a
/// forward declaration and a piece waits for its definition, so a piece
/// takes the groups that fall in it, in the order the module has them.
fn passes_key_by_record(record: &Hash, per_part: bool) -> Hash {
    let mut hasher = Hasher::new("luminus cache 1 passes by record");
    hasher.hash(record).u8(u8::from(per_part));
    hasher.finish_hash()
}

/// The piece the passes go over now: the key of its record, the record an
/// earlier run kept, and the groups gone over so far.
struct Passing {
    key: Hash,
    recorded: Option<PassesRecord>,
    made: PassesRecord,
    /// Whether the record was kept under the prefix of the module, under
    /// which it holds with no read checked, and whether one is kept under
    /// the record of the module.
    by_prefix: bool,
    kept_under_record: bool,
    /// The first global of the piece, which the members of a record count
    /// from, and the piece as the module it is of places it.
    start: u32,
    module: ModuleId,
    within: [u32; 4],
}

/// The key of the record of the passes over `piece`, when the run keeps
/// records.
fn passes_key(state: &State, piece: &crate::top::Declared) -> Option<Hash> {
    let prefix = state.chain.as_ref()?.get(piece.module.index() as usize)?;
    let mut hasher = Hasher::new("luminus cache 1 passes");
    hasher
        .hash(prefix)
        .u8(u8::from(state.per_part))
        .u32(piece.globals.0)
        .u32(piece.globals.1)
        .u32(piece.type_cons.0)
        .u32(piece.type_cons.1);
    Some(hasher.finish_hash())
}

/// The passes begin to go over the globals of `piece`: its groups, as the
/// record of an earlier run keeps them, when one does.
pub(crate) fn passes_groups(
    ctx: &mut Ctx<'_, '_>,
    piece: &crate::top::Declared,
) -> Option<Vec<Vec<GlobalId>>> {
    let state = ctx.cache_mut()?;
    state.passing = None;
    if state.ended {
        return None;
    }
    let key = passes_key(state, piece)?;
    let starts = *state.module_starts.get(&piece.module)?;
    let within = [
        piece.globals.0.checked_sub(starts[0])?,
        piece.globals.1.checked_sub(starts[0])?,
        piece.type_cons.0.checked_sub(starts[1])?,
        piece.type_cons.1.checked_sub(starts[1])?,
    ];
    // A module every statement of which so far was made from its record
    // has the bodies that record's run had.
    let by_record = state
        .taking
        .as_ref()
        .filter(|taking| taking.holds && state.at_module == Some(piece.module))
        .map(|taking| passes_key_by_record(&taking.id, state.per_part));
    let cache = state.cache.clone();
    let found = |key: &Hash| {
        rows(&cache, lus_cache::Table::Module, key)
            .into_iter()
            .find_map(|row| Some((read_row::<PassesRecord>(&row.bytes)?, row.id)))
            // The groups are the globals of the piece, each once, in order.
            .filter(|(record, _)| {
                let mut members: Vec<u32> = record
                    .groups
                    .iter()
                    .flat_map(|group| group.members.iter().copied())
                    .collect();
                members.sort_unstable();
                members
                    .iter()
                    .copied()
                    .eq(0..piece.globals.1.saturating_sub(piece.globals.0))
            })
    };
    // The groups of the module that fall in the piece, counted from it.
    let under_record = by_record.as_ref().and_then(|key| {
        let (record, id) = rows(&cache, lus_cache::Table::Module, key)
            .into_iter()
            .find_map(|row| Some((read_row::<PassesRecord>(&row.bytes)?, row.id)))?;
        let inside = |at: u32| at >= within[0] && at < within[1];
        let groups: Vec<PassesGroup> = record
            .groups
            .into_iter()
            .filter(|group| group.members.iter().any(|at| inside(*at)))
            .map(|group| {
                let members = group
                    .members
                    .iter()
                    .map(|at| inside(*at).then(|| at - within[0]))
                    .collect::<Option<Vec<u32>>>()?;
                Some(PassesGroup {
                    members,
                    taken: Vec::new(),
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let mut members: Vec<u32> = groups
            .iter()
            .flat_map(|group| group.members.iter().copied())
            .collect();
        members.sort_unstable();
        members
            .iter()
            .copied()
            .eq(0..within[1] - within[0])
            .then_some((PassesRecord { groups }, id))
    });
    let kept_under_record = under_record.is_some();
    let (recorded, by_prefix) = match found(&key) {
        Some(found) => (Some(found), true),
        None => (under_record, false),
    };
    if cache.debug {
        eprintln!(
            "cache: passes of {:?} {within:?}: {}",
            piece.module,
            match (&recorded, by_prefix, by_record.is_some()) {
                (Some(_), true, _) => "groups by prefix",
                (Some(_), false, _) => "groups by record",
                (None, _, true) => "no groups under the record",
                (None, _, false) => "no record of the module",
            }
        );
    }
    // Under `verify` the groups are found again, and compared with these
    // as the piece is done.
    let start = piece.globals.0;
    let groups = recorded
        .as_ref()
        .filter(|_| !cache.verify)
        .map(|(record, id)| {
            cache.store.used(&[*id]);
            record
                .groups
                .iter()
                .map(|group| {
                    group
                        .members
                        .iter()
                        .map(|at| GlobalId::new(start.saturating_add(*at)))
                        .collect()
                })
                .collect()
        });
    let state = ctx.cache_mut()?;
    state.passing = Some(Passing {
        key,
        recorded: recorded.map(|(record, _)| record),
        made: PassesRecord::default(),
        by_prefix,
        kept_under_record,
        start,
        module: piece.module,
        within,
    });
    groups
}

/// Whether the record of the piece says the passes of `group`, the next of
/// the piece, were taken from the entries `taken` are of: they hold then
/// with no read checked.
pub(crate) fn passes_recorded(ctx: &Ctx<'_, '_>, group: &[GlobalId], taken: &[Taken]) -> bool {
    let Some(passing) = ctx.cache().and_then(|state| state.passing.as_ref()) else {
        return false;
    };
    let Some(recorded) = passing
        .recorded
        .as_ref()
        .filter(|_| passing.by_prefix)
        .and_then(|record| record.groups.get(passing.made.groups.len()))
    else {
        return false;
    };
    !recorded.taken.is_empty()
        && recorded.members.iter().copied().eq(group
            .iter()
            .map(|global| global.index().wrapping_sub(passing.start)))
        && recorded
            .taken
            .iter()
            .map(Some)
            .eq(taken.iter().map(|taken| taken.sum.as_ref()))
}

/// The passes of `group` went over it: taken from the entries `taken` are
/// of, or run.
pub(crate) fn passes_group_done(
    ctx: &mut Ctx<'_, '_>,
    group: &[GlobalId],
    taken: Option<&[Taken]>,
) {
    let Some(passing) = ctx.cache_mut().and_then(|state| state.passing.as_mut()) else {
        return;
    };
    let taken = taken
        .and_then(|taken| {
            taken
                .iter()
                .map(|taken| taken.sum)
                .collect::<Option<Vec<_>>>()
        })
        .unwrap_or_default();
    let start = passing.start;
    passing.made.groups.push(PassesGroup {
        members: group
            .iter()
            .map(|global| global.index().wrapping_sub(start))
            .collect(),
        taken,
    });
}

/// The passes went over every global of the piece: its record goes to be
/// written, unless it is the one an earlier run kept.
pub(crate) fn passes_piece_done(ctx: &mut Ctx<'_, '_>) {
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let Some(passing) = state.passing.take() else {
        return;
    };
    if state.cache.verify
        && let Some(recorded) = &passing.recorded
        && !recorded
            .groups
            .iter()
            .map(|group| &group.members)
            .eq(passing.made.groups.iter().map(|group| &group.members))
    {
        state.cache.differ(
            "the groups of the passes over a piece would be taken, and the passes find others"
                .to_string(),
        );
    }
    if passing.made.groups.is_empty() {
        return;
    }
    // Each key that has no row of these groups gets one.
    let same = passing.recorded.as_ref() == Some(&passing.made);
    let under_prefix = !(same && passing.by_prefix);
    let under_record = !passing.kept_under_record;
    if under_prefix && let Some(bytes) = row_bytes(&passing.made) {
        state.passes_records.push((passing.key, bytes));
    }
    // The groups of the module go to be kept under its record once that
    // record is known, as the run ends, counted from the module.
    let groups = state
        .module_groups
        .entry(passing.module)
        .or_insert_with(|| (state.per_part, under_record, Vec::new()));
    groups.1 |= under_record;
    groups.2.extend(passing.made.groups.iter().map(|group| {
        PassesGroup {
            members: group
                .members
                .iter()
                .map(|at| at.saturating_add(passing.within[0]))
                .collect(),
            taken: Vec::new(),
        }
    }));
}

/// The key of the record of the verdicts of `module`, when the run keeps
/// records: the same prefix numbers the same globals the same way.
fn module_verdicts_key(state: &State, module: ModuleId) -> Option<Hash> {
    let prefix = state.chain.as_ref()?.get(module.index() as usize)?;
    let mut hasher = Hasher::new("luminus cache 1 verdicts of a module");
    hasher.hash(prefix);
    Some(hasher.finish_hash())
}

/// The key of the record of the verdicts offered to the kernel over the
/// `count` globals of a whole run: the prefix of its last module is that of
/// the run.
fn end_key(state: &State, count: usize) -> Option<Hash> {
    let prefix = state.chain.as_ref()?.last()?;
    let mut hasher = Hasher::new("luminus cache 1 verdicts at end");
    hasher.hash(prefix).u64(count as u64);
    Some(hasher.finish_hash())
}

/// The record of verdicts an earlier run kept under `key`, read once a run.
fn verdicts_record(state: &mut State, key: &Hash) -> Option<Rc<PieceRecord>> {
    if let Some(known) = state.verdict_records.get(key) {
        return known.clone();
    }
    let found = rows(&state.cache, lus_cache::Table::Module, key)
        .into_iter()
        .find_map(|row| Some((read_row::<PieceRecord>(&row.bytes)?, row.id)));
    let record = found.map(|(record, id)| {
        state.cache.store.used(&[id]);
        Rc::new(record)
    });
    state.verdict_records.insert(*key, record.clone());
    record
}

/// The verdicts of `record` whose globals all fall in `range`, as offers
/// with no read checked, and what the record keeps of each. A verdict whose
/// row of the kernel's bytes is gone is left to the kernel.
fn recorded_offers(
    cache: &Cache,
    record: &PieceRecord,
    range: (u32, u32),
) -> (Vec<crate::verdicts::Offer>, Vec<VerdictKept>) {
    let inside: Vec<&VerdictKept> = record
        .verdicts
        .iter()
        .filter(|verdict| {
            !verdict.members.is_empty()
                && verdict
                    .members
                    .iter()
                    .all(|at| (range.0..range.1).contains(at))
        })
        .collect();
    let mut used = Vec::new();
    let mut offers = Vec::with_capacity(inside.len());
    let mut kept = Vec::with_capacity(inside.len());
    for batch in inside.chunks(lus_cache::AT_ONCE) {
        let named: Vec<(Hash, [u8; 16])> = batch
            .iter()
            .map(|verdict| (verdict.key, verdict.sum))
            .collect();
        let found = cache.store.rows_named(lus_cache::Table::Entry, &named);
        for (verdict, row) in batch.iter().zip(found) {
            let (Some(row), Some(bound)) = (row, slots::Binding::of_words(&verdict.binding.0))
            else {
                continue;
            };
            used.push(row.id);
            offers.push(crate::verdicts::Offer {
                globals: verdict
                    .members
                    .iter()
                    .map(|at| GlobalId::new(*at))
                    .collect(),
                payload: row.bytes,
                relocate: Box::new(IntoRun(bound)),
            });
            kept.push((*verdict).clone());
        }
    }
    cache.store.used(&used);
    (offers, kept)
}

/// The entries kept under the key of a statement, each with the sum of its
/// row, which names it among them.
type Entries = Rc<Vec<(Kept, [u8; 16])>>;

/// What a record of a module keeps of one of its statements: its key, the
/// sum of the entry it was made from or kept as, and what each slot of
/// that entry stood for in the run.
#[derive(Clone, Debug)]
struct ModuleStmt {
    key: Hash,
    /// The sum of the row of its entry in [`lus_cache::Table::Entry`].
    sum: [u8; 16],
    fuels: Vec<i64>,
    /// What each slot of its entry stood for, by [`slots::Anchor`]: by the
    /// places of statements and the ids of modules while the run lasts, by
    /// the names of its record once written.
    binding: lus_image::Words,
    /// What each read of what `check::closed` derives of a global found, by
    /// the slot of the global. Such a value follows what the global
    /// mentions, through every statement that made it, and no sum of the
    /// statement that made the global pins it: a statement made from the
    /// record reads it again.
    closed: Vec<(u32, Hash)>,
    /// The bytes of the statement in its file and its tokens, which the
    /// same prefix lays out alike: no lexing makes them again.
    span: (u32, u32),
    tokens: lus_image::Words,
}

lus_image::image_struct!(ModuleStmt {
    key,
    sum,
    fuels,
    binding,
    closed,
    span,
    tokens
});

/// The reads of `reads` of what `check::closed` derives of a global, as
/// [`ModuleStmt::closed`] keeps them.
fn closed_reads(reads: &Reads) -> Vec<(u32, Hash)> {
    let mut found = Vec::new();
    reads.each(|rec| {
        if let slots::Rec::Value {
            of: Of::Closed,
            at,
            hash,
            ..
        } = rec
        {
            found.push((at, *hash));
        }
        true
    });
    found
}

/// The record of the module being elaborated, the place of the next of its
/// statements, and the bytes of the entry of each, read at once.
struct Taking {
    record: ModuleRecord,
    /// The sum of the bytes of the record.
    id: Hash,
    /// Each name of the record by its place in [`ModuleRecord::names`], and
    /// the place among the statements the run went through of the statement
    /// each name keys, once found: a record names the same statements again
    /// and again. The names are those of the source, so the table keeps the
    /// standard hasher, and it is never iterated.
    #[allow(clippy::disallowed_types)]
    name_at: std::collections::HashMap<String, u32>,
    stmt_of_name: Vec<Option<u32>>,
    at: usize,
    rows: Vec<Option<Vec<u8>>>,
    /// Whether every statement so far was made from the record, and how
    /// many were.
    holds: bool,
    took: usize,
}

/// The record of a module, under its own key: each of its statements, in
/// order, and what they read of the rest of the run. Where that reads as it
/// did, each statement is made again from its entry under the binding kept,
/// with no read checked but those [`ModuleStmt::closed`] keeps.
#[derive(Clone, Debug, Default)]
struct ModuleRecord {
    /// The keys of the statements, the names of the modules and the names
    /// of the equations the record holds things by ([`slots::Anchor`]).
    names: Vec<String>,
    /// The tables as the module began.
    tables: Hash,
    /// Each statement of another module the bindings of its statements name
    /// a thing of, by its key in `names`, with what it made then
    /// ([`State::made_sum`]).
    stmts_read: Vec<(u32, [u8; 16])>,
    /// Each module a name of its statements was looked up in, or whose items
    /// their bindings name, by its name in `names`, with its interface key
    /// then ([`interface_keys`]).
    modules_read: Vec<(u32, Hash)>,
    stmts: Vec<ModuleStmt>,
}

lus_image::image_struct!(ModuleRecord {
    names,
    tables,
    stmts_read,
    modules_read,
    stmts
});

/// A record of a module this run kept, to write as it ends: under its own
/// key, with the tables as it began. What its statements read is found as
/// it is written.
struct RecordMade {
    module: ModuleId,
    own: Hash,
    tables: Hash,
    making: Vec<Making>,
}

/// A statement of the module being elaborated, as its record keeps it.
#[derive(Clone, Debug)]
enum Making {
    /// Taken whole from an entry.
    Taken(ModuleStmt),
    /// Kept whole: its entry is written as the run ends, at this place
    /// among what the run finished.
    Kept {
        key: Hash,
        at: usize,
        span: (u32, u32),
        tokens: Vec<u32>,
    },
}

/// The prefix of each module of the session, by its id: a hash of the
/// names, sources and states of the modules up to it, in the order a run
/// elaborates them, and of the module each of their imports reaches, under
/// the way the run elaborates. Two files outside every root may share a
/// name, so the text of an import does not say which one it reaches.
fn prefixes(ctx: &Ctx<'_, '_>) -> Vec<Hash> {
    let session = ctx.session();
    let mut hasher = Hasher::new("luminus cache 1 run");
    hasher
        .u8(u8::from(ctx.compacts()))
        .u8(u8::from(ctx.reports_holes()));
    let mut at = hasher.finish_hash();
    session
        .modules()
        .iter()
        .map(|module| {
            let mut hasher = Hasher::new("luminus cache 1 prefix");
            hasher
                .hash(&at)
                .text(&module.name)
                .text(&format!("{:?}", module.state))
                .sized(session.sources.text(module.file).as_bytes())
                .u64(module.imports.len() as u64);
            for import in &module.imports {
                hasher.u32(import.target.map_or(u32::MAX, |target| target.index()));
            }
            at = hasher.finish_hash();
            at
        })
        .collect()
}

/// What a read finds of a thing a statement made: the declaration of a
/// global, a type former, a constructor.
fn of_entity(entity: Entity) -> Option<Of> {
    match entity {
        Entity::Global(_) => Some(Of::Decl),
        Entity::TypeCon(_) => Some(Of::TypeCon),
        Entity::Ctor(_) => Some(Of::Ctor),
        _ => None,
    }
}

/// The key of each module of the session by what it is alone, by its id:
/// its name, its state, its source and the names of the modules its imports
/// reach, under the way the run elaborates.
fn own_keys(ctx: &Ctx<'_, '_>) -> Vec<Hash> {
    let session = ctx.session();
    session
        .modules()
        .iter()
        .map(|module| {
            let mut hasher = Hasher::new("luminus cache 1 module alone");
            hasher
                .u8(u8::from(ctx.compacts()))
                .u8(u8::from(ctx.reports_holes()))
                .text(&module.name)
                .text(&format!("{:?}", module.state))
                .sized(session.sources.text(module.file).as_bytes())
                .u64(module.imports.len() as u64);
            for import in &module.imports {
                match import.target {
                    Some(target) => hasher.u8(1).text(session.name_of(target)),
                    None => hasher.u8(0),
                };
            }
            hasher.finish_hash()
        })
        .collect()
}

/// The key of each module of the session by what another module may read of
/// it, by its id: its name, its state, and its names in order, each item with
/// whether it is `pub` and its kind, each name it binds from a module with
/// whether it is `pub` and what it stands for. A name looked up in it, or an
/// item of it named by its place, finds the same where these are the same,
/// whatever its definitions hold (`lang.md` 2.9).
fn interface_keys(ctx: &Ctx<'_, '_>) -> Vec<Hash> {
    let session = ctx.session();
    let text = |sym| session.interner.get(sym);
    session
        .modules()
        .iter()
        .map(|module| {
            let mut hasher = Hasher::new("luminus cache 1 module interface");
            hasher
                .text(&module.name)
                .text(&format!("{:?}", module.state));
            let items = session.items(module.id);
            hasher.u64(items.len() as u64);
            for item in items {
                hasher
                    .text(text(item.name.sym))
                    .u8(u8::from(item.is_pub))
                    .text(&format!("{:?}", item.kind));
            }
            let bound = session.bound(module.id);
            hasher.u64(bound.len() as u64);
            for found in bound {
                hasher.text(text(found.name.sym)).u8(u8::from(found.is_pub));
                match found.target {
                    crate::lookup::Head::Module(target) => {
                        hasher.u8(0).text(session.name_of(target));
                    }
                    crate::lookup::Head::Item(item) => {
                        hasher
                            .u8(1)
                            .text(session.name_of(item.module))
                            .u32(item.index);
                    }
                }
            }
            hasher.finish_hash()
        })
        .collect()
}

/// What the tables of the run hold as a module begins, by what finds each
/// thing they name in any run: a module's statements read them, and the
/// modules before it, whichever they are, fill them.
fn start_tables(ctx: &Ctx<'_, '_>) -> Option<Hash> {
    let state = ctx.cache()?;
    let mut run = Run {
        ctx,
        closed: None,
        state,
        info: None,
        sent: None,
    };
    let equations = equations(ctx);
    let mut hasher = Hasher::new("luminus cache 1 tables at a module");
    for table in read_set::Table::ALL {
        let (hash, named) = slots::Answers::table(&mut run, table)?;
        hasher.hash(&hash).u64(named.len() as u64);
        for entity in named.iter() {
            match *entity {
                Entity::Decided(id) => {
                    let name = equations.iter().find(|(_, found)| *found == Some(id));
                    hasher.text(name.map_or("", |(name, _)| name.as_str()));
                }
                entity => match state.anchor_key(entity) {
                    Some((key, local)) => {
                        hasher.text(&key).u32(local);
                    }
                    None => {
                        hasher.text(&format!("{entity:?}"));
                    }
                },
            }
        }
    }
    Some(hasher.finish_hash())
}

/// Begins a run: a first attempt, with no fuels or actions given by an
/// earlier one, takes and keeps the records of modules.
pub(crate) fn begin_run(ctx: &mut Ctx<'_, '_>, first: bool) {
    if ctx.cache().is_none() {
        return;
    }
    let chain = first.then(|| prefixes(ctx));
    let own = first.then(|| own_keys(ctx));
    let interfaces = first.then(|| interface_keys(ctx));
    let module_ids = ctx
        .session()
        .modules()
        .iter()
        .enumerate()
        .map(|(at, module)| (module.name.clone(), ModuleId::new(count_of(at))))
        .collect();
    if let Some(state) = ctx.cache_mut() {
        state.chain = chain;
        state.own_keys = own;
        state.interface_keys = interfaces;
        state.module_ids = module_ids;
        // What an attempt before sent the kernel's thread holds for none of
        // this one.
        state.pieces.clear();
        state.module_groups.clear();
    }
}

/// The module of the statement begun moves on: the one before ends, and a
/// record an earlier run kept of this one under its own key is read, when
/// it holds ([`record_holds`]): the tables are as they were as the module
/// began, every statement it read made what it made, and every module it
/// looked a name up in has the names it had ([`interface_keys`]).
fn module_begins(ctx: &mut Ctx<'_, '_>, module: ModuleId) {
    module_ends(ctx);
    let tables = start_tables(ctx);
    let [globals, type_cons, _, _] = counts(ctx);
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    state.module_starts.insert(module, [globals, type_cons]);
    state.at_module = Some(module);
    state.taking = None;
    state.making = state.own_keys.as_ref().map(|_| Vec::new());
    state.module_tables = tables;
    state.module_first_stmt = count_of(state.keys.len());
    let own = state
        .own_keys
        .as_ref()
        .and_then(|keys| keys.get(module.index() as usize))
        .copied();
    let (Some(own), Some(tables)) = (own, tables) else {
        return;
    };
    let cache = state.cache.clone();
    let candidates = rows(&cache, lus_cache::Table::Module, &own);
    let record = candidates.into_iter().find_map(|row| {
        let record = read_row::<ModuleRecord>(&row.bytes)?;
        let sum = record_sum(&row.bytes);
        record_holds(ctx, &record, tables).then_some((record, row.id, sum))
    });
    let Some((record, id, sum)) = record else {
        return;
    };
    // The entries of every statement of the module, asked at once by the
    // keys and sums the record names. The rows a record takes are marked
    // used as those a check finds are, and the rows of the statements'
    // reads, which it does not read, with the record.
    let named: Vec<(Hash, [u8; 16])> = record
        .stmts
        .iter()
        .map(|stmt| (stmt.key, stmt.sum))
        .collect();
    let found = cache.store.rows_named(lus_cache::Table::Entry, &named);
    let keys: Vec<Hash> = named.iter().map(|(key, _)| *key).collect();
    cache
        .store
        .used_along(id, lus_cache::Table::Statement, &keys);
    let mut used = Vec::new();
    let rows = found
        .into_iter()
        .map(|row| {
            let row = row?;
            used.push(row.id);
            Some(row.bytes)
        })
        .collect();
    cache.store.used(&used);
    if let Some(state) = ctx.cache_mut() {
        let name_at = record
            .names
            .iter()
            .enumerate()
            .map(|(at, name)| (name.clone(), count_of(at)))
            .collect();
        let stmt_of_name = vec![None; record.names.len()];
        state.taking = Some(Taking {
            record,
            id: sum,
            name_at,
            stmt_of_name,
            at: 0,
            rows,
            holds: true,
            took: 0,
        });
    }
}

/// The key and the tokens of the statement at `span`, from the record of
/// its module when the record's next statement stands there.
fn recorded_key(state: &State, span: (u32, u32)) -> Option<(Hash, Tokens)> {
    let taking = state.taking.as_ref().filter(|taking| taking.holds)?;
    let stmt = taking.record.stmts.get(taking.at)?;
    (stmt.span == span).then_some(())?;
    Some((stmt.key, Tokens::of_words(&stmt.tokens.0)?))
}

/// Whether a record of a module holds now: the tables are as they were as
/// the module began, every statement it read makes what it made then, and
/// every module it looked names up in is as it was.
fn record_holds(ctx: &Ctx<'_, '_>, record: &ModuleRecord, tables: Hash) -> bool {
    let Some(state) = ctx.cache() else {
        return false;
    };
    let name = |at: u32| record.names.get(at as usize);
    let broken = if record.tables != tables {
        Some("the tables it starts with".to_string())
    } else if let Some((module, _)) = record.modules_read.iter().find(|(module, key)| {
        name(*module)
            .and_then(|module| state.module_ids.get(module))
            .and_then(|module| state.interface_keys.as_ref()?.get(module.index() as usize))
            != Some(key)
    }) {
        Some(format!("module {:?}", name(*module)))
    } else {
        record
            .stmts_read
            .iter()
            .find(|(stmt, sum)| {
                name(*stmt)
                    .and_then(|key| state.by_key.get(key))
                    .and_then(|at| state.made_sum(ctx, count_of(*at)))
                    != Some(*sum)
            })
            .map(|(stmt, _)| format!("statement {:?}", name(*stmt)))
    };
    if let Some(broken) = &broken
        && state.cache.debug
    {
        eprintln!("cache: record of {}: {broken}", current_name(ctx));
    }
    broken.is_none()
}

/// What the module being elaborated kept of each of its statements so far
/// goes to be written as its record, with what those statements read;
/// nothing more of the module is kept. A record that misses a statement
/// holds for none after it, so this is called where one does, and where
/// the module ends.
fn record_stops(ctx: &mut Ctx<'_, '_>) {
    let made = ctx.cache().and_then(|state| {
        let module = state.at_module?;
        let making = state.making.as_ref()?;
        // A record made again whole from the one an earlier run kept is
        // that one, and is not written again.
        let same = state.taking.as_ref().is_some_and(|taking| {
            taking.took == making.len() && taking.record.stmts.len() == making.len()
        });
        if making.is_empty() || same {
            return None;
        }
        let own = *state.own_keys.as_ref()?.get(module.index() as usize)?;
        let tables = state.module_tables?;
        Some((module, own, tables))
    });
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let Some(making) = state.making.take() else {
        return;
    };
    // A record made again whole is the one the run read, and its sum
    // stands.
    if let (Some(module), Some(taking)) = (state.at_module, &state.taking)
        && taking.took == making.len()
        && taking.record.stmts.len() == making.len()
        && !making.is_empty()
    {
        state.record_ids.insert(module, taking.id);
    }
    if let Some((module, own, tables)) = made {
        state.records.push(RecordMade {
            module,
            own,
            tables,
            making,
        });
    }
}

/// What the record of `module`, whose statements are `making`, reads: the
/// statements of other modules it reads, each with the sum of what it
/// made, and the modules, each with its interface key. Read once every entry of
/// the run is written, since a statement kept whole has its binding then.
#[allow(clippy::type_complexity)]
fn module_record_reads(
    ctx: &Ctx<'_, '_>,
    module: ModuleId,
    making: &[Making],
) -> Option<(Vec<(u32, [u8; 16])>, Vec<(ModuleId, Hash)>)> {
    let state = ctx.cache()?;
    let (stmts, modules) = what_records_read(ctx, state, module, making)?;
    let stmts_read = stmts
        .into_iter()
        .map(|stmt| Some((stmt, state.made_sum(ctx, stmt)?)))
        .collect::<Option<Vec<_>>>()?;
    let modules_read = modules
        .into_iter()
        .map(|dep| {
            Some((
                dep,
                *state.interface_keys.as_ref()?.get(dep.index() as usize)?,
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    Some((stmts_read, modules_read))
}

/// What the statements `making` keeps of `module` read: the statements of
/// other modules whose things their bindings name, by their places among
/// the statements the run went through, and the modules whose items their
/// bindings name, with the modules `module` imports and the prelude, in
/// whose names a name of its statements is looked up. `None` when one keeps
/// no binding.
fn what_records_read(
    ctx: &Ctx<'_, '_>,
    state: &State,
    module: ModuleId,
    making: &[Making],
) -> Option<(BTreeSet<u32>, BTreeSet<ModuleId>)> {
    let session = ctx.session();
    let mut stmts: BTreeSet<u32> = BTreeSet::new();
    let mut modules: BTreeSet<ModuleId> = BTreeSet::new();
    for made in making {
        let stmt = match made {
            Making::Taken(stmt) => stmt,
            Making::Kept { at, key, .. } => state
                .made
                .get(*at)?
                .as_ref()
                .filter(|stmt| stmt.key == *key)?,
        };
        let mut words = stmt.binding.0.clone();
        slots::Binding::map_anchors(&mut words, &mut |anchor| {
            match anchor {
                slots::Anchor::Made { stmt: Some(at), .. } => {
                    let of = state.stmts.get(at as usize).and_then(|stmt| stmt.module);
                    if of != Some(module) {
                        stmts.insert(at);
                    }
                }
                slots::Anchor::Module(at) | slots::Anchor::Item(at, _) => {
                    modules.insert(ModuleId::new(at));
                }
                slots::Anchor::Made { stmt: None, .. } | slots::Anchor::Decided(_) => {}
            }
            Some(anchor)
        })?;
    }
    let of = session.modules().get(module.index() as usize)?;
    modules.extend(of.imports.iter().filter_map(|import| import.target));
    modules.extend(state.module_ids.get("std.prelude"));
    modules.remove(&module);
    Some((stmts, modules))
}

/// The module begun last ends: what it kept goes to be written as its
/// record.
fn module_ends(ctx: &mut Ctx<'_, '_>) {
    record_stops(ctx);
}

/// The entry the record of the module keeps for the statement begun, and
/// the binding it was made under, when the record holds one for it.
#[allow(clippy::type_complexity)]
fn recorded(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
) -> Option<(Entry, slots::Binding, Vec<i64>, ModuleStmt)> {
    let counts = counts(ctx);
    let equations = equations(ctx);
    let state = ctx.cache_mut()?;
    let current = state.current()?;
    let (key, span, name) = (current.hash, current.span, current.name.clone());
    let taking = state.taking.as_mut().filter(|taking| taking.holds)?;
    let stmt = taking.record.stmts.get(taking.at).cloned();
    let bytes = taking.rows.get_mut(taking.at).and_then(Option::take);
    taking.at += 1;
    let names = std::mem::take(&mut taking.record.names);
    let mut stmt_of_name = std::mem::take(&mut taking.stmt_of_name);
    let current_at = taking.name_at.get(&name).copied();
    let state = ctx.cache()?;
    let found = stmt
        .filter(|stmt| stmt.key == key && stmt.span == span)
        .zip(bytes)
        .and_then(|(stmt, bytes)| {
            let entry = open_entry(&bytes).filter(|entry| entry.whole.is_some())?;
            let mut found = Naming {
                names: &names,
                stmts: &mut stmt_of_name,
                current: current_at,
            };
            let bound = slots::Binding::of_anchor_words(&stmt.binding.0, &mut |anchor| {
                state.find_anchor(anchor, &mut found, counts, &equations)
            })?;
            let mut run = Run {
                ctx,
                closed: Some(&mut *closed),
                state,
                info: None,
                sent: None,
            };
            let changed = stmt.closed.iter().find(|(slot, hash)| {
                bound
                    .get(*slot as usize)
                    .copied()
                    .flatten()
                    .and_then(|entity| slots::Answers::value(&mut run, Of::Closed, entity))
                    .is_none_or(|(now, _)| now != *hash)
            });
            if let Some((slot, _)) = changed {
                if state.cache.debug {
                    eprintln!(
                        "cache: record of {}: what slot {slot} never reduces through",
                        current_name(ctx)
                    );
                }
                return None;
            }
            // The record this run writes names things by this run's places.
            let here = slots::Binding::anchor_words(&bound, &mut |entity| state.anchor_of(entity))?;
            let binding = slots::Binding::known(bound);
            let fuels = stmt.fuels.clone();
            let stmt = ModuleStmt {
                binding: lus_image::Words(here),
                ..stmt
            };
            terms_bound(&entry, &binding).then_some((entry, binding, fuels, stmt))
        });
    let state = ctx.cache_mut()?;
    let taking = state.taking.as_mut()?;
    taking.record.names = names;
    taking.stmt_of_name = stmt_of_name;
    // A record that misses one statement holds for none after it.
    if found.is_none() {
        taking.holds = false;
    }
    found
}

/// How a record names the statements its anchors are of: by its names, the
/// statement each keys as found so far, and the place among the names of
/// the statement begun.
struct Naming<'a> {
    names: &'a [String],
    stmts: &'a mut Vec<Option<u32>>,
    current: Option<u32>,
}

/// Whether every slot the terms of an entry name is bound.
fn terms_bound(entry: &Entry, binding: &slots::Binding) -> bool {
    entry.outside.iter().all(|reference| match reference {
        Ref::Slot(slot) => binding.get(*slot).is_some(),
        _ => true,
    })
}

/// A global a statement made, as a statement taken whole makes it again:
/// its declaration by the places in the piece of its type and body, and
/// every table of the signature that holds something of it.
#[derive(Clone, Debug)]
pub(crate) struct GlobalOut {
    name: String,
    ty: u32,
    body: Option<u32>,
    unfold: lus_term::term::Unfold,
    kind: lus_term::signature::GlobalKind,
    /// Whether it is the global of the statement's item.
    of_item: bool,
    /// What the signature says of it beside its declaration.
    marks: MarksOut,
    /// Its cell of static memory: the places of the type and the value, and
    /// the global of its access.
    cell: Option<(u32, u32, Ref)>,
    /// The global of its device.
    device: Option<Ref>,
    /// The shape of its type and what a read of its body finds, each with
    /// what it names: a run that takes the statement reads them off this.
    shapes: Option<(KeptShape, KeptShape)>,
}

/// The record of what the signature says of a global beside its declaration
/// (`lus_term::signature::GlobalMarks`), whole, with its C symbol by its text
/// and its scheme by reference. The module it is defined in is a number of
/// the run, which the run that takes the statement gives it.
#[derive(Clone, Debug)]
pub(crate) struct MarksOut {
    ghost: bool,
    runs_in_checker: bool,
    variadic: Option<u32>,
    c_symbol: Option<String>,
    action: bool,
    lemma: bool,
    compile: lus_term::signature::Compile,
    objective: Option<bool>,
    scheme: Option<SchemeOut>,
}

lus_image::image_struct!(MarksOut {
    ghost,
    runs_in_checker,
    variadic,
    c_symbol,
    action,
    lemma,
    compile,
    objective,
    scheme
});

/// A scheme of levels (`lus_term::instance::Scheme`) with its levels by
/// reference.
#[derive(Clone, Debug)]
pub(crate) struct SchemeOut {
    own: Vec<Ref>,
    edges: Vec<(Ref, Ref, u32)>,
    /// The own levels a field of a `type` names.
    kept: Vec<Ref>,
    inner: Vec<Ref>,
    mark: Option<Ref>,
    within: Vec<(Ref, Ref, u32)>,
    aliases: Vec<(Vec<Ref>, Ref)>,
}

lus_image::image_struct!(SchemeOut {
    own,
    edges,
    kept,
    inner,
    mark,
    within,
    aliases
});

impl SchemeOut {
    /// Every reference it holds, to change.
    fn refs<'a>(&'a mut self, refs: &mut Vec<&'a mut Ref>) {
        refs.extend(self.own.iter_mut());
        refs.extend(self.kept.iter_mut());
        for (from, to, _) in self.edges.iter_mut().chain(self.within.iter_mut()) {
            refs.push(from);
            refs.push(to);
        }
        refs.extend(self.inner.iter_mut());
        refs.extend(self.mark.as_mut());
        for (path, stands) in &mut self.aliases {
            refs.extend(path.iter_mut());
            refs.push(stands);
        }
    }

    /// The scheme by the ids of this run.
    fn resolved(
        &self,
        binding: &slots::Binding,
        starts: [u32; 4],
        limits: [u32; 4],
    ) -> Option<lus_term::instance::Scheme> {
        let level =
            |reference: &Ref| resolved(binding, starts, limits, reference).map(LevelId::new);
        let levels = |list: &[Ref]| list.iter().map(level).collect::<Option<Vec<LevelId>>>();
        let edges = |list: &[(Ref, Ref, u32)]| -> Option<Vec<(LevelId, LevelId, u32)>> {
            let mut out = Vec::with_capacity(list.len());
            for (from, to, steps) in list {
                out.push((level(from)?, level(to)?, *steps));
            }
            Some(out)
        };
        let mut aliases = Vec::with_capacity(self.aliases.len());
        for (path, stands) in &self.aliases {
            aliases.push((levels(path)?, level(stands)?));
        }
        Some(lus_term::instance::Scheme {
            own: levels(&self.own)?,
            edges: edges(&self.edges)?,
            kept: levels(&self.kept)?,
            inner: levels(&self.inner)?,
            mark: match &self.mark {
                Some(mark) => Some(level(mark)?),
                None => None,
            },
            within: edges(&self.within)?,
            aliases,
        })
    }

    /// The scheme by reference, as `reference` names what it holds.
    fn of(
        scheme: &lus_term::instance::Scheme,
        reference: &mut dyn FnMut(Outside) -> Option<Ref>,
    ) -> Option<SchemeOut> {
        let own = level_refs(&scheme.own, reference)?;
        let kept = level_refs(&scheme.kept, reference)?;
        let inner = level_refs(&scheme.inner, reference)?;
        let edges_out = edge_refs(&scheme.edges, reference)?;
        let within = edge_refs(&scheme.within, reference)?;
        let mark = match scheme.mark {
            Some(mark) => Some(reference(Outside::Level(mark))?),
            None => None,
        };
        let mut aliases = Vec::with_capacity(scheme.aliases.len());
        for (path, stands) in &scheme.aliases {
            aliases.push((
                level_refs(path, reference)?,
                reference(Outside::Level(*stands))?,
            ));
        }
        Some(SchemeOut {
            own,
            edges: edges_out,
            kept,
            inner,
            mark,
            within,
            aliases,
        })
    }
}

/// What a statement noted in the level graph besides its constraints
/// (`lus_core::level::Notes`), by reference: a level of the instance of a
/// mark that is an inner level is the level of the body and the mark it is
/// read at.
#[derive(Clone, Debug, Default)]
pub(crate) struct NotesOut {
    marks: Vec<MarkOut>,
    inners: Vec<(Ref, Ref, Ref)>,
    links: Vec<(Ref, Ref)>,
}

lus_image::image_struct!(NotesOut {
    marks,
    inners,
    links
});

/// A mark and the mention it marks (`lus_core::level::Marked`), by
/// reference.
#[derive(Clone, Debug)]
pub(crate) struct MarkOut {
    mark: Ref,
    global: Ref,
    levels: Vec<(Ref, Option<Ref>)>,
    written_by: Option<Ref>,
    inner_of: Option<(Ref, Ref)>,
}

lus_image::image_struct!(MarkOut {
    mark,
    global,
    levels,
    written_by,
    inner_of
});

impl NotesOut {
    /// Every reference it holds, to change.
    fn refs<'a>(&'a mut self, refs: &mut Vec<&'a mut Ref>) {
        for out in &mut self.marks {
            refs.push(&mut out.mark);
            refs.push(&mut out.global);
            for (level, mark) in &mut out.levels {
                refs.push(level);
                refs.extend(mark.as_mut());
            }
            refs.extend(out.written_by.as_mut());
            if let Some((body, mark)) = &mut out.inner_of {
                refs.push(body);
                refs.push(mark);
            }
        }
        for (mark, body, level) in &mut self.inners {
            refs.push(mark);
            refs.push(body);
            refs.push(level);
        }
        for (one, other) in &mut self.links {
            refs.push(one);
            refs.push(other);
        }
    }

    /// The notes by reference, as `reference` names what they hold.
    fn of(
        notes: &lus_core::level::Notes,
        cx: &lus_core::eval::Cx<'_>,
        reference: &mut dyn FnMut(Outside) -> Option<Ref>,
    ) -> Option<NotesOut> {
        let mut out = NotesOut::default();
        for (mark, marked) in &notes.marks {
            let mut levels = Vec::with_capacity(marked.levels.len());
            for &level in &marked.levels {
                levels.push(match cx.inner_parts(level) {
                    Some((body, at)) => (
                        reference(Outside::Level(body))?,
                        Some(reference(Outside::Level(at))?),
                    ),
                    None => (reference(Outside::Level(level))?, None),
                });
            }
            out.marks.push(MarkOut {
                mark: reference(Outside::Level(*mark))?,
                global: reference(Outside::Global(marked.global))?,
                levels,
                written_by: match marked.written_by {
                    Some(global) => Some(reference(Outside::Global(global))?),
                    None => None,
                },
                inner_of: match marked.inner_of {
                    Some((body, at)) => Some((
                        reference(Outside::Level(body))?,
                        reference(Outside::Level(at))?,
                    )),
                    None => None,
                },
            });
        }
        for &(mark, body, level) in &notes.inners {
            out.inners.push((
                reference(Outside::Level(mark))?,
                reference(Outside::Level(body))?,
                reference(Outside::Level(level))?,
            ));
        }
        for &(one, other) in &notes.links {
            out.links.push((
                reference(Outside::Level(one))?,
                reference(Outside::Level(other))?,
            ));
        }
        Some(out)
    }

    /// The notes by the ids of this run.
    fn resolved(
        &self,
        cx: &lus_core::eval::Cx<'_>,
        binding: &slots::Binding,
        starts: [u32; 4],
        limits: [u32; 4],
    ) -> Option<lus_core::level::Notes> {
        let id = |reference: &Ref| resolved(binding, starts, limits, reference);
        let level = |reference: &Ref| id(reference).map(LevelId::new);
        let mut notes = lus_core::level::Notes::default();
        for out in &self.marks {
            let mut levels = Vec::with_capacity(out.levels.len());
            for (at, mark) in &out.levels {
                levels.push(match mark {
                    Some(mark) => cx.inner_level(level(at)?, level(mark)?),
                    None => level(at)?,
                });
            }
            notes.marks.push((
                level(&out.mark)?,
                lus_core::level::Marked {
                    global: GlobalId::new(id(&out.global)?),
                    levels,
                    written_by: match &out.written_by {
                        Some(global) => Some(GlobalId::new(id(global)?)),
                        None => None,
                    },
                    inner_of: match &out.inner_of {
                        Some((body, mark)) => Some((level(body)?, level(mark)?)),
                        None => None,
                    },
                },
            ));
        }
        for (mark, body, at) in &self.inners {
            notes.inners.push((level(mark)?, level(body)?, level(at)?));
        }
        for (one, other) in &self.links {
            notes.links.push((level(one)?, level(other)?));
        }
        Some(notes)
    }
}

/// The levels `list` by reference.
fn level_refs(
    list: &[LevelId],
    reference: &mut dyn FnMut(Outside) -> Option<Ref>,
) -> Option<Vec<Ref>> {
    list.iter()
        .map(|&level| reference(Outside::Level(level)))
        .collect()
}

/// The constraints `list`, `(from, to, steps)`, by reference.
fn edge_refs(
    list: &[(LevelId, LevelId, u32)],
    reference: &mut dyn FnMut(Outside) -> Option<Ref>,
) -> Option<Vec<(Ref, Ref, u32)>> {
    let mut out = Vec::with_capacity(list.len());
    for &(from, to, steps) in list {
        out.push((
            reference(Outside::Level(from))?,
            reference(Outside::Level(to))?,
            steps,
        ));
    }
    Some(out)
}

/// A shape or what a read finds, with what it names as an entry names it.
type KeptShape = (Hash, Vec<Ref>);

lus_image::image_struct!(GlobalOut {
    name,
    ty,
    body,
    unfold,
    kind,
    of_item,
    marks,
    cell,
    device,
    shapes
});

/// What a statement taken whole leaves besides its body and its types: its
/// globals, the names of the table of builtins it declared as what it made,
/// whether its item is absent, whether it is a definition of the run, and
/// for the plain function of an async function what it saw at each `await`.
#[derive(Clone, Debug)]
pub(crate) struct Whole {
    globals: Vec<GlobalOut>,
    knowns: Vec<(u32, Ref)>,
    absent: bool,
    defined: bool,
    seen: Option<crate::machine::KeptSeen>,
}

lus_image::image_struct!(Whole {
    globals,
    knowns,
    absent,
    defined,
    seen
});

/// A type former a statement made, with the places in the piece of its
/// telescopes.
#[derive(Clone, Debug)]
pub(crate) struct TypeOut {
    name: String,
    params: u32,
    indices: u32,
    level: Ref,
    class: Option<lus_term::ids::Class>,
    tagged: Option<u32>,
    /// Whether it is a `proposition type` (`lang.md` 1.3).
    claim: bool,
    of_item: bool,
    is_pub: bool,
    /// The scheme a mention of it is read under, and the global of its
    /// statement, whose scheme it is.
    former: Option<(Ref, SchemeOut)>,
}

lus_image::image_struct!(TypeOut {
    name,
    params,
    indices,
    level,
    class,
    tagged,
    claim,
    of_item,
    is_pub,
    former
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
    /// The image of what they read, read only when they are checked: the
    /// record of a piece takes them with no read checked.
    reads: lus_image::Bytes,
    erased: lus_term::check::Kind,
    may_not_end: bool,
    holds_endless: u8,
    /// The sets of `CheckInfo::held`, each its binders and whether it is a
    /// `match`. Where the read stands is no part of it: a call refused by a
    /// set taken from here points at the call alone.
    held: Vec<(Vec<u32>, bool)>,
    action: bool,
    certificates: lus_term::check::Certificates,
    lets: Vec<(u32, lus_term::ids::Mark)>,
    loops: Vec<(u32, Vec<lus_term::ids::Mark>)>,
    /// What the passes gave the kernel of each local function and loop.
    fixes: Vec<(u32, lus_term::check::FixCertificates)>,
}

lus_image::image_struct!(Passes {
    per_part,
    reads,
    erased,
    may_not_end,
    holds_endless,
    held,
    action,
    certificates,
    lets,
    loops,
    fixes
});

/// What the passes found of a body taken from an entry, by the ids it has in
/// this run.
pub(crate) struct Taken {
    /// The sum of the row of the entry of a statement taken whole, which
    /// names the entry among those of its key.
    sum: Option<[u8; 16]>,
    per_part: bool,
    /// The image of what the passes read, read only when checked.
    reads: lus_image::Bytes,
    erased: lus_term::check::Kind,
    may_not_end: bool,
    holds_endless: u8,
    held: Vec<(Vec<u32>, bool)>,
    action: bool,
    certificates: lus_term::check::Certificates,
    lets: Vec<(lus_term::ids::LetId, lus_term::ids::Mark)>,
    loops: Vec<(lus_term::ids::FixId, Vec<lus_term::ids::Mark>)>,
    fixes: Vec<(lus_term::ids::FixId, lus_term::check::FixCertificates)>,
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

/// One statement the run went through, with the ids of what it made and
/// the module it is of.
struct Stmt {
    starts: [u32; 4],
    ends: [u32; 4],
    module: Option<ModuleId>,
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
    /// What the run held when the statement began, to read off what it
    /// left when it is kept whole: the table of builtins, how many level
    /// constraints, whether its item had a global already, and how many
    /// async functions.
    builtins: lus_term::signature::Builtins,
    edges: u32,
    notes: lus_core::level::NotesAt,
    had_global: bool,
    machines: usize,
    /// The async function the statement is a part of, or the record of,
    /// and whether it is the plain function.
    machine: Option<((ModuleId, lus_syntax::ast::ExprId), bool)>,
}

/// A run of `lus_term::read_set` the cache opened. It is closed when it is
/// dropped, with every run opened inside it and left open, so a part that
/// fails or is made again never leaves a run open past its own.
struct ReadRun {
    /// How many runs were open with it, itself included.
    depth: usize,
}

impl ReadRun {
    /// Opens a run inside the one open now, if any.
    fn start() -> ReadRun {
        read_set::start();
        ReadRun {
            depth: read_set::depth(),
        }
    }

    /// Closes the run and gives what it read, with what the runs opened
    /// inside it and left open read. The run around it notes the same.
    fn finish(self) -> Vec<Read> {
        let reads = self.close();
        std::mem::forget(self);
        reads
    }

    /// Closes every run opened inside this one, then this one, and gives
    /// what this one read; nothing when a `read_set::clear` closed it.
    fn close(&self) -> Vec<Read> {
        if read_set::depth() < self.depth {
            return Vec::new();
        }
        while read_set::depth() > self.depth {
            read_set::finish();
        }
        read_set::finish()
    }
}

impl Drop for ReadRun {
    fn drop(&mut self) {
        self.close();
    }
}

/// The body of the definition of the statement being elaborated, in the
/// attempt that stands.
enum Body {
    /// Taken from an entry, with what the passes found of it.
    Taken(Option<Taken>),
    /// Being elaborated, with its reads noted.
    Noting(Recording, ReadRun),
    /// Elaborated: what its entry will hold if its statement ends clean.
    Made(Box<Pending>),
}

/// The statement being elaborated: what it is, and what its entry took or
/// noted so far. It is made by [`begin_statement`] and ends with
/// [`end_statement`]; the attempts of its definition in between begin and
/// end the body, and a rewind of the context to before a body began drops
/// what the body took or noted ([`State::rewound`]).
struct Statement {
    current: Current,
    /// The reads of the whole statement, noted for an entry of it whole once
    /// no such entry holds, with the journal of the signature open.
    whole: Option<ReadRun>,
    /// The body, and the count of bodies begun in the run when it began.
    body: Option<(u64, Body)>,
    /// The entries kept under its key, once read.
    entries: Option<Entries>,
    /// Whether the attempts started from the fuels of an entry, and whether
    /// those fuels turned out not to hold.
    preset: bool,
    wrong: bool,
    /// What it was taken whole from.
    taken_now: Option<ModuleStmt>,
    /// Under `verify`, what the first lookup that would take it found.
    would: Option<Would>,
    /// When it began.
    began: std::time::Instant,
}

impl Statement {
    /// A body begins: what an earlier attempt left of one is dropped, and
    /// then `body` stands.
    fn begin_body(&mut self, epoch: u64, body: impl FnOnce() -> Body) {
        drop(self.body.take());
        self.body = Some((epoch, body()));
    }

    /// The body being noted ends: its record and what it read.
    fn end_body(&mut self) -> Option<(u64, Recording, Vec<Read>)> {
        match self.body.take() {
            Some((epoch, Body::Noting(recording, reads))) => {
                Some((epoch, recording, reads.finish()))
            }
            other => {
                self.body = other;
                None
            }
        }
    }

    /// Whether the statement was taken, whole or its body.
    fn taken(&self) -> bool {
        self.taken_now.is_some() || matches!(self.body, Some((_, Body::Taken(_))))
    }
}

/// A body being elaborated, with what the run held when it began.
struct Recording {
    levels: u32,
    edges: u32,
    notes: lus_core::level::NotesAt,
    globals: u32,
    type_cons: u32,
    ctors: u32,
    expected: Option<Shape>,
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
    edges: Vec<(LevelId, LevelId, u32, Origin)>,
    notes: lus_core::level::Notes,
    /// What the statement left besides, when it is kept whole.
    whole: Option<WholeHeld>,
    /// The counts the statement ended with, set as it ends.
    ends: Option<[u32; 4]>,
    /// Under `verify`, what the run would have taken for the statement.
    would: Option<Would>,
}

/// What a statement kept whole left, by the ids of this run, read when it
/// ended: its terms are written out when the run ends.
struct WholeHeld {
    globals: Vec<HeldGlobal>,
    knowns: Vec<(Known, Found)>,
    absent: bool,
    defined: bool,
    /// The async function the statement is the plain function of.
    plain: Option<(ModuleId, lus_syntax::ast::ExprId)>,
}

/// A global as the statement that made it left it.
struct HeldGlobal {
    id: GlobalId,
    decl: lus_term::signature::GlobalDecl,
    of_item: bool,
    marks: lus_term::signature::GlobalMarks,
    cell: Option<lus_term::signature::StaticCell>,
    device: Option<GlobalId>,
}

/// Where the time of the cache went in a run.
#[derive(Default)]
struct Timing {
    /// Reading the entries of statements.
    read: std::time::Duration,
    /// Checking their reads.
    checked: std::time::Duration,
    /// Reading the entries taken back into the run.
    taken: std::time::Duration,
    /// Writing what the run kept.
    written: std::time::Duration,
    /// The statements taken, whole or their body, from begin to end.
    statements_taken: std::time::Duration,
    /// The other statements, from begin to end.
    statements_elaborated: std::time::Duration,
}

/// What the run knows of the statements it went through, for the entries.
pub(crate) struct State {
    /// The cache the run was given.
    cache: Rc<Cache>,
    stmts: Vec<Stmt>,
    /// Each statement the run went through by its key, which names it by
    /// the names of the source, so the table keeps the standard hasher; it
    /// is never iterated.
    #[allow(clippy::disallowed_types)]
    by_key: std::collections::HashMap<String, usize>,
    owners: [Vec<(u32, u32)>; 4],
    keys: Vec<String>,
    stmt: Option<Statement>,
    /// How many bodies the run began: a checkpoint of the context holds
    /// it, so a rewind tells a body begun since.
    bodies: u64,
    /// The bodies of statements that ended clean, by the key of their
    /// statement, written when the run ends: what the passes give a body
    /// after its statement, such as the evidence of a hole they decide, is
    /// in the entry then.
    finished: Vec<(Hash, Pending)>,
    taken: u32,
    elaborated: u32,
    written: u32,
    /// Where the time of the cache went, for `LUS_CACHE_SAY`.
    timing: Timing,
    /// What a read finds of each thing a statement that ended made.
    pub(crate) found: RefCell<values::Finds>,
    /// What a read of a name finds among the parameters or the binders of
    /// the body of a global whose statement ended, by global, name and
    /// whether it is of the body; and the names the binders of each such
    /// body have. A body is set once, so these stand while the run lasts.
    pub(crate) names_found: RefCell<BTreeMap<(GlobalId, bool), BTreeMap<String, Hash>>>,
    /// The names of the parameters of the type of each global whose
    /// statement ended.
    pub(crate) param_names: RefCell<BTreeMap<GlobalId, Rc<[String]>>>,
    pub(crate) body_names: RefCell<BTreeMap<GlobalId, Rc<BTreeSet<String>>>>,
    /// The reads of the passes over each global whose statement wrote an
    /// entry, when they found nothing wrong.
    passed: BTreeMap<GlobalId, Reads>,
    /// What the passes found of each body taken from an entry, to write in
    /// place of passing it.
    taken_passes: BTreeMap<GlobalId, Taken>,
    passes_skipped: u32,
    /// What the passes read of each type former whose statement waits to
    /// keep its entry, when they passed it alone.
    type_passed: BTreeMap<TypeConId, TypePassed>,
    /// For each statement that has an entry, by its place among the
    /// statements the run went through: its key and the sum of its entry,
    /// which the key of a verdict of a global it made names.
    entry_sums: BTreeMap<u32, (Hash, [u8; 16])>,
    /// The statements, by place, that declared a global a later statement
    /// gave its body. Their entries hold no body, so what they made is
    /// summed by what a read of it finds now.
    bodied_later: BTreeSet<u32>,
    /// What the passes found of each type former taken from an entry that
    /// holds it, to write in place of passing it.
    taken_type_passes: BTreeMap<TypeConId, TypePasses>,
    /// Statements kept whole, and taken whole.
    kept_whole: u32,
    taken_whole: u32,
    /// Of those, the statements taken by the record of their module.
    by_record: u32,
    /// Whether the passes running now run over a part as the elaborator
    /// left it.
    per_part: bool,
    /// The same, for the passes that noted their reads for each global.
    passed_per_part: BTreeMap<GlobalId, bool>,
    /// What the tables held as each module went to the kernel, in order.
    sent: Vec<values::Sent>,
    refused: BTreeMap<&'static str, u32>,
    /// The prefix of each module, when the run keeps records of modules.
    chain: Option<Vec<Hash>>,
    /// The key of each module by what it is alone, when the run keeps records
    /// of modules: its name, its state, its source and the modules its
    /// imports reach. A record of the module is kept under it.
    own_keys: Option<Vec<Hash>>,
    /// The key of each module by what another module may read of it, when
    /// the run keeps records of modules: a record holds for each module it
    /// read while that key is the same.
    interface_keys: Option<Vec<Hash>>,
    /// The tables as the module begun last began, and the place of its
    /// first statement among those the run went through.
    module_tables: Option<Hash>,
    module_first_stmt: u32,
    /// Each module of the session by its name, which a record of a module
    /// names the modules its bindings hold by.
    module_ids: BTreeMap<String, ModuleId>,
    /// The module the statement begun last is of.
    at_module: Option<ModuleId>,
    /// The record of that module an earlier run kept, and the place of the
    /// next statement in it.
    taking: Option<Taking>,
    /// What that module's record keeps so far; `None` once a statement left
    /// nothing a record keeps.
    making: Option<Vec<Making>>,
    /// The records of the modules this run kept, to write as it ends.
    records: Vec<RecordMade>,
    /// The pieces sent to the kernel's thread this run, in order.
    pieces: Vec<PieceMade>,
    /// The records of verdicts read this run, by key, with `None` for a key
    /// that has none.
    verdict_records: BTreeMap<Hash, Option<Rc<PieceRecord>>>,
    /// The piece the passes go over now, and the records of the passes
    /// over the pieces before, to write as the run ends.
    passing: Option<Passing>,
    passes_records: Vec<(Hash, Vec<u8>)>,
    /// The groups of the passes over each module so far, counted from its
    /// first global, with whether the passes ran over parts and whether a
    /// piece found none kept under the record of the module, to keep under
    /// that record as the run ends.
    module_groups: BTreeMap<ModuleId, (bool, bool, Vec<PassesGroup>)>,
    /// The first global and the first type former of each module the run
    /// began.
    module_starts: BTreeMap<ModuleId, [u32; 2]>,
    /// The sum of the bytes of the record of each module the run made from
    /// its record or kept one of.
    record_ids: BTreeMap<ModuleId, Hash>,
    /// For each statement finished this run whose entry was written, in
    /// the order they finished, what the record of its module keeps of it.
    made: Vec<Option<ModuleStmt>>,
    /// What the names of the table of builtins hold, by the version of the
    /// table: each version is valued once in a run.
    names_values: RefCell<Vec<Option<slots::Value>>>,
    /// Whether the run ended: the passes over a piece after keep no record.
    ended: bool,
    /// Under `verify`, the verdicts the kernel would have been offered.
    would_offers: Vec<VerdictKept>,
}

impl State {
    /// The state of a run given `cache`.
    pub(crate) fn new(cache: Rc<Cache>) -> Option<Box<State>> {
        Some(Box::new(State {
            cache,
            stmts: Default::default(),
            by_key: Default::default(),
            owners: Default::default(),
            keys: Default::default(),
            stmt: Default::default(),
            bodies: Default::default(),
            finished: Default::default(),
            taken: Default::default(),
            elaborated: Default::default(),
            written: Default::default(),
            timing: Default::default(),
            found: Default::default(),
            names_found: Default::default(),
            param_names: Default::default(),
            body_names: Default::default(),
            passed: Default::default(),
            taken_passes: Default::default(),
            passes_skipped: Default::default(),
            type_passed: Default::default(),
            taken_type_passes: Default::default(),
            entry_sums: Default::default(),
            bodied_later: Default::default(),
            kept_whole: Default::default(),
            taken_whole: Default::default(),
            by_record: Default::default(),
            per_part: Default::default(),
            passed_per_part: Default::default(),
            sent: Default::default(),
            refused: Default::default(),
            chain: Default::default(),
            own_keys: None,
            interface_keys: None,
            module_tables: None,
            module_first_stmt: 0,
            module_ids: BTreeMap::new(),
            at_module: Default::default(),
            taking: Default::default(),
            making: Default::default(),
            records: Default::default(),
            pieces: Default::default(),
            verdict_records: Default::default(),
            passing: Default::default(),
            passes_records: Default::default(),
            module_groups: Default::default(),
            module_starts: Default::default(),
            record_ids: Default::default(),
            names_values: Default::default(),
            made: Default::default(),
            ended: Default::default(),
            would_offers: Default::default(),
        }))
    }

    /// The statement being elaborated.
    fn current(&self) -> Option<&Current> {
        self.stmt.as_ref().map(|stmt| &stmt.current)
    }

    /// The context went back to a checkpoint taken when the run had begun
    /// `bodies` bodies: a body begun since is gone, and so is what it took
    /// or noted.
    pub(crate) fn rewound(&mut self, bodies: u64) {
        if let Some(stmt) = &mut self.stmt
            && stmt.body.as_ref().is_some_and(|(epoch, _)| *epoch > bodies)
        {
            stmt.body = None;
        }
    }

    /// How many bodies the run began, for a checkpoint of the context.
    pub(crate) fn bodies(&self) -> u64 {
        self.bodies
    }

    fn refuse(&mut self, why: &'static str) {
        *self.refused.entry(why).or_insert(0) += 1;
    }

    /// The key of the thing of `kind` at `index` in this run: the module,
    /// name and part of the statement that made it, and its place among
    /// those of its kind it made.
    fn key_of(&self, kind: Kind, index: u32) -> (String, u32) {
        if let Some(current) = self.current()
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

    /// What the statement at `stmt` among those the run went through made,
    /// as a sum: the sum of its entry, when it has one that holds all it
    /// made; else a sum of what a read finds of each thing it made, each
    /// named thing by its key, which is what a statement of another module
    /// that reads them depends on.
    fn made_sum(&self, ctx: &Ctx<'_, '_>, stmt: u32) -> Option<[u8; 16]> {
        if let Some((_, sum)) = self.entry_sums.get(&stmt)
            && !self.bodied_later.contains(&stmt)
        {
            return Some(*sum);
        }
        let made = self.stmts.get(stmt as usize)?;
        let mut run = Run {
            ctx,
            closed: None,
            state: self,
            info: None,
            sent: None,
        };
        let mut hasher = Hasher::new("luminus cache 1 made by a statement");
        let named = |hasher: &mut Hasher, entity: Entity, run: &mut Run<'_, '_, '_>| {
            let (hash, things) = slots::Answers::value(run, of_entity(entity)?, entity)?;
            hasher.hash(&hash).u64(things.len() as u64);
            for thing in things.iter() {
                let (key, local) = self.anchor_key(*thing).unwrap_or_default();
                hasher.text(&key).u32(local);
            }
            Some(())
        };
        for at in made.starts[Kind::Global as usize]..made.ends[Kind::Global as usize] {
            let global = Entity::Global(GlobalId::new(at));
            let (body, things) = slots::Answers::value(&mut run, Of::Body, global)?;
            hasher.hash(&body).u64(things.len() as u64);
            named(&mut hasher, global, &mut run)?;
        }
        for at in made.starts[Kind::TypeCon as usize]..made.ends[Kind::TypeCon as usize] {
            named(&mut hasher, Entity::TypeCon(TypeConId::new(at)), &mut run)?;
        }
        for at in made.starts[Kind::Ctor as usize]..made.ends[Kind::Ctor as usize] {
            named(&mut hasher, Entity::Ctor(CtorId::new(at)), &mut run)?;
        }
        let hash = hasher.finish_hash();
        let mut sum = [0u8; 16];
        sum.copy_from_slice(hash.0.get(..16)?);
        Some(sum)
    }

    /// What finds `entity` in any run, while this run lasts: the statement
    /// that made it by its place among the statements the run went through,
    /// the statement begun now by the place it takes when it ends. As
    /// [`State::key_of`] names it.
    fn anchor_of(&self, entity: Entity) -> Option<slots::Anchor> {
        let (kind, index) = match entity {
            Entity::Global(id) => (Kind::Global, id.index()),
            Entity::TypeCon(id) => (Kind::TypeCon, id.index()),
            Entity::Ctor(id) => (Kind::Ctor, id.index()),
            Entity::Level(id) => (Kind::Level, id.index()),
            Entity::Module(id) => return Some(slots::Anchor::Module(id.index())),
            Entity::Item(item) => {
                return Some(slots::Anchor::Item(item.module.index(), item.index));
            }
            Entity::Decided(id) => return Some(slots::Anchor::Decided(id.index())),
        };
        let made = |stmt: Option<u32>, local: u32| slots::Anchor::Made {
            kind: entity.kind(),
            stmt,
            local,
        };
        if let Some(current) = self.current()
            && index >= current.starts[kind as usize]
        {
            let local = index - current.starts[kind as usize];
            return Some(made(Some(count_of(self.keys.len())), local));
        }
        Some(match self.owners[kind as usize].get(index as usize) {
            Some(&(stmt, local)) if stmt != u32::MAX => made(Some(stmt), local),
            _ => made(None, index),
        })
    }

    /// The thing of this run an anchor of a record finds, the record naming
    /// statements and modules as `found` says; `counts` is what the run has
    /// made of each kind.
    fn find_anchor(
        &self,
        anchor: slots::Anchor,
        found: &mut Naming<'_>,
        counts: [u32; 4],
        equations: &[(String, Option<lus_term::ids::DecidedId>)],
    ) -> Option<Entity> {
        let names = found.names;
        let module = |at: u32| self.module_ids.get(names.get(at as usize)?).copied();
        Some(match anchor {
            slots::Anchor::Module(at) => Entity::Module(module(at)?),
            slots::Anchor::Item(at, index) => Entity::Item(ItemRef {
                module: module(at)?,
                index,
            }),
            slots::Anchor::Decided(at) => {
                let name = names.get(at as usize)?;
                let (_, found) = equations.iter().find(|(equation, _)| equation == name)?;
                Entity::Decided((*found)?)
            }
            slots::Anchor::Made { kind, stmt, local } => {
                let made = match kind {
                    slots::EntityKind::Global => Kind::Global,
                    slots::EntityKind::TypeCon => Kind::TypeCon,
                    slots::EntityKind::Ctor => Kind::Ctor,
                    slots::EntityKind::Level => Kind::Level,
                    _ => return None,
                };
                let at = made as usize;
                let (start, end) = match stmt {
                    // The statement begun, which is not one the run went
                    // through yet.
                    Some(name) if Some(name) == found.current => {
                        (self.current()?.starts[at], counts[at])
                    }
                    Some(name) => {
                        let place = match found.stmts.get(name as usize).copied().flatten() {
                            Some(place) => place,
                            None => {
                                let place = count_of(*self.by_key.get(names.get(name as usize)?)?);
                                if let Some(slot) = found.stmts.get_mut(name as usize) {
                                    *slot = Some(place);
                                }
                                place
                            }
                        };
                        let made = self.stmts.get(place as usize)?;
                        (made.starts[at], made.ends[at])
                    }
                    // What the run made outside every statement, before the
                    // first.
                    None => (
                        0,
                        self.stmts
                            .first()
                            .map_or(counts[at], |first| first.starts[at]),
                    ),
                };
                let index = start.checked_add(local)?;
                Entity::of_index(kind, (index < end).then_some(index)?)?
            }
        })
    }

    /// The index in this run of the thing of `kind` with the key, when the
    /// run has it.
    pub(crate) fn resolve(&self, kind: Kind, stmt: &str, local: u32, count: u32) -> Option<u32> {
        let at = kind as usize;
        let (start, end) = if let Some(current) = self.current().filter(|c| c.name == stmt) {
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
        let Some(current) = self.current() else {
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

/// The name of the statement, `module.item/part`, the part (whether it is
/// the item's forward declaration), the module and the name of the item.
fn statement_name(
    ctx: &Ctx<'_, '_>,
    item: ItemRef,
    stmt: StmtId,
) -> (String, &'static str, String, String) {
    let session = ctx.session();
    let module = session.name_of(item.module);
    let found = session.items(item.module).get(item.index as usize);
    let name = found.map_or("", |found| session.interner.get(found.name.sym));
    let part = match found {
        Some(found) if found.declaration == Some(stmt) => "decl",
        _ => "def",
    };
    (
        format!("{module}.{name}/{part}"),
        part,
        module.to_string(),
        name.to_string(),
    )
}

/// The decided holes the table of the library holds by their ids, each by
/// a name of its place in the table.
pub(crate) fn equations(ctx: &Ctx<'_, '_>) -> Vec<(String, Option<lus_term::ids::DecidedId>)> {
    equations_in(ctx.cx().signature().builtins())
}

/// The same, of a table of builtins.
pub(crate) fn equations_in(
    builtins: &lus_term::signature::Builtins,
) -> Vec<(String, Option<lus_term::ids::DecidedId>)> {
    let equations = &builtins.equations();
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

/// The shape of a term, and the things it names in the order it first
/// names them.
pub(crate) type Shape = (Hash, Vec<Entity>);

/// The shape of a term and the things it names.
fn shape_of(ctx: &Ctx<'_, '_>, term: TermId) -> Option<Shape> {
    let text = |name| values::name_text(ctx, name);
    let known = |id| values::identified(ctx, id);
    let mut export = Export::new(ctx.cx().store(), &text, &known);
    let at = export.term(term).ok()?;
    let named = export
        .outside_list()
        .iter()
        .filter_map(|outside| values::entity_of(*outside))
        .collect();
    Some((export.hash_of(at)?, named))
}

// ---- statements --------------------------------------------------------------

/// Starts the statement `stmt` of `item`.
pub(crate) fn begin_statement(ctx: &mut Ctx<'_, '_>, item: ItemRef, stmt: StmtId) {
    if ctx.cache().is_none() {
        return;
    }
    if ctx
        .cache()
        .is_some_and(|state| state.at_module != Some(item.module))
    {
        module_begins(ctx, item.module);
    }
    let (name, part, module, own) = statement_name(ctx, item, stmt);
    let (file, span) = ctx
        .session()
        .module(item.module)
        .zip(ctx.ast())
        .map(|(module, ast)| {
            let span = ast.stmt_span(stmt);
            (module.file, (span.start, span.end))
        })
        .unwrap_or_else(|| (lus_diag::span::FileId::new(0), (0, 0)));
    // The record of the module gives the key of the statement it takes; any
    // other is lexed.
    let found = ctx.cache().and_then(|state| recorded_key(state, span));
    let (hash, tokens) = found.unwrap_or_else(|| {
        let text = ctx.session().sources.text(file);
        let text = text.get(span.0 as usize..span.1 as usize).unwrap_or("");
        key::statement_key(text, &module, &own, part)
    });
    let machine = crate::machine::of_statement(ctx, stmt);
    let starts = counts(ctx);
    let builtins = *ctx.cx().signature().builtins();
    let edges = ctx.levels().edge_count();
    let notes = ctx.levels().notes_at();
    let had_global = ctx.global_of_item(item).is_some();
    let machines = ctx.machine_count();
    // The fuels of a plain function are in the tree the checker builds for
    // it, which its machine numbers, and those of its other parts in the
    // tree of the parts.
    let base = match (ctx.stmt(stmt), machine) {
        (_, Some((key, true))) => Some((
            key.0.index() | (crate::machine::plain_tree(ctx, key) << 16),
            0,
        )),
        (
            lus_syntax::ast::Stmt::Def {
                value: Some(value), ..
            },
            Some((key, false)),
        ) if matches!(ctx.expr(value), lus_syntax::ast::Expr::Machine { .. }) => Some((
            key.0.index() | (crate::machine::parts_tree(ctx, key) << 16),
            0,
        )),
        (
            lus_syntax::ast::Stmt::Def {
                value: Some(value), ..
            },
            _,
        ) => Some(ctx.written(value).parts()),
        _ => None,
    };
    if let Some(state) = ctx.cache_mut() {
        state.stmt = Some(Statement {
            current: Current {
                name,
                hash,
                item,
                starts,
                file,
                span,
                tokens,
                base,
                builtins,
                edges,
                notes,
                had_global,
                machines,
                machine,
            },
            whole: None,
            body: None,
            entries: None,
            preset: false,
            wrong: false,
            taken_now: None,
            would: None,
            began: std::time::Instant::now(),
        });
    }
}

/// Ends the statement begun, and keeps its entry when it holds one and the
/// statement left nothing an entry cannot hold.
pub(crate) fn end_statement(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    clean: bool,
    fuels: &[SourceExpr],
    defined: bool,
) {
    let ends = counts(ctx);
    let relative = ctx.cache().and_then(|state| relative_fuels(state, fuels));
    // A body still noted, as one whose attempt failed, ends first: the whole
    // statement read what it read.
    let whole = ctx.cache_mut().and_then(|state| {
        let stmt = state.stmt.as_mut()?;
        if matches!(stmt.body, Some((_, Body::Noting(..)))) {
            stmt.body = None;
        }
        stmt.whole.take()
    });
    let mut held = None;
    if let Some(whole) = whole {
        let reads = whole.finish();
        let journal = ctx.cx_mut().signature_mut().take_journal();
        if clean && relative.is_some() {
            held = record_whole(ctx, closed, reads, &journal, ends, defined);
        } else if let Some(state) = ctx.cache_mut() {
            state.refuse(if clean {
                "whole: fuels of another tree"
            } else {
                "whole: not clean"
            });
        }
    }
    let item_global = ctx
        .cache()
        .and_then(|state| state.current())
        .and_then(|current| ctx.global_of_item(current.item));
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let Some(stmt) = state.stmt.take() else {
        return;
    };
    let taken = stmt.taken();
    let spent = stmt.began.elapsed();
    if taken {
        state.timing.statements_taken += spent;
    } else {
        state.timing.statements_elaborated += spent;
    }
    if state.cache.debug && !taken {
        eprintln!("cache: {}: elaborated in {spent:?}", stmt.current.name);
    }
    let Statement {
        current,
        body,
        taken_now,
        would,
        ..
    } = stmt;
    // What the statement took or made counts once it stands.
    let pending = match body {
        Some((_, Body::Made(pending))) => {
            state.elaborated += 1;
            Some(*pending)
        }
        Some((_, Body::Taken(passes))) => {
            state.taken += 1;
            if let Some(taken) = passes
                && let Some(global) = item_global
            {
                state.taken_passes.insert(global, taken);
            }
            None
        }
        _ => None,
    };
    if taken_now.is_some() {
        state.taken += 1;
        state.taken_whole += 1;
    }
    // The global of an item declared before its definition gets its body
    // here: what was kept of it is read again.
    if let Some(global) =
        item_global.filter(|global| global.index() < current.starts[Kind::Global as usize])
    {
        state.found.borrow_mut().forget(global);
        if let Some(&(declared, _)) =
            state.owners[Kind::Global as usize].get(global.index() as usize)
            && declared != u32::MAX
        {
            state.bodied_later.insert(declared);
        }
    }
    // What the module's record keeps of the statement: the entry it was
    // taken whole from, or the one it is kept whole as. A statement with
    // neither ends the record: what it holds before is written, since a
    // record that misses a statement holds for none after it.
    if let Some(taken) = &taken_now {
        let stmt = count_of(state.keys.len());
        state.entry_sums.insert(stmt, (taken.key, taken.sum));
    }
    let making = match (taken_now, &held, &relative) {
        (Some(taken), _, _) => Some(Making::Taken(taken)),
        (None, Some(_), Some(_)) => Some(Making::Kept {
            key: current.hash,
            // Its place among every statement the run finished: those
            // written already and those waiting.
            at: state.made.len() + state.finished.len(),
            span: current.span,
            tokens: current.tokens.words(),
        }),
        _ => None,
    };
    let stops = making.is_none() && state.making.is_some();
    if let (Some(making), Some(kept)) = (making, state.making.as_mut()) {
        kept.push(making);
    }
    // What the run would have taken for the statement under `verify` is
    // compared with the entry it keeps once the run ends.
    let mut would = would;
    match (held, relative.clone()) {
        (Some(mut whole), Some(fuels)) => {
            whole.fuels = fuels;
            whole.would = would.take();
            state.finished.push((current.hash, whole));
            state.kept_whole += 1;
        }
        _ => match (pending, relative) {
            (Some(mut pending), Some(fuels)) if clean => {
                pending.fuels = fuels;
                // What the statement made ends here, not where the
                // statement that declared its global ended.
                pending.ends = Some(ends);
                pending.would = would.take();
                state.finished.push((current.hash, pending));
            }
            (Some(_), None) => state.refuse("fuels of another tree"),
            (Some(_), _) => state.refuse("not clean"),
            (None, _) => {}
        },
    }
    if would.is_some() {
        state.cache.differ(format!(
            "{}: an entry would be taken, and the statement leaves none{}",
            current.name,
            if clean { "" } else { ": it has an error" }
        ));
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
        module: state.at_module,
    });
    if stops {
        record_stops(ctx);
    }
}

// ---- statements taken whole -------------------------------------------------

/// Takes the statement begun whole from an entry whose reads hold: what it
/// made is made again from the entry and nothing of it is elaborated. When
/// none holds, the reads and the writes of the whole statement are noted
/// from here, for an entry of it, and the answer is false. A statement that
/// is a `definition` is made within it, as elaborating it would be: each
/// place it makes again is then one of that definition.
pub(crate) fn take_whole(
    run: &mut Elaboration<'_, '_>,
    definition: Option<crate::ctx::Definition>,
) -> bool {
    let (ctx, closed) = run.ctx_and_closed();
    let Some(cache) = ctx.cache().map(|state| state.cache.clone()) else {
        return false;
    };
    let clock = std::time::Instant::now();
    // A module whose sources and those of every module before it are as
    // an earlier run had them is made again as that run made it: each of
    // its statements from the entry it was, under the things its slots
    // stood for, with no read checked.
    let mut chosen = recorded(ctx, closed);
    let by_record = chosen.is_some();
    let entries = match chosen {
        Some(_) => Rc::new(Vec::new()),
        None => match entries_of(ctx) {
            Some(entries) => entries,
            None => return false,
        },
    };
    let (key, span) = match ctx.cache().and_then(|state| state.current()) {
        Some(current) => (current.hash, current.span),
        None => return false,
    };
    for (kept, _) in entries
        .iter()
        .filter(|(kept, _)| kept.whole && chosen.is_none())
    {
        match holds(ctx, closed, kept, None) {
            Ok(binding) => match entry_named(&cache, &key, &kept.entry) {
                Some(entry) if terms_bound(&entry, &binding) => {
                    let tokens = ctx
                        .cache()
                        .and_then(|state| state.current())
                        .map(|current| current.tokens.words())
                        .unwrap_or_default();
                    let anchored = ctx.cache().and_then(|state| {
                        slots::Binding::anchor_words(binding.bound(), &mut |entity| {
                            state.anchor_of(entity)
                        })
                    });
                    let taken = ModuleStmt {
                        key,
                        sum: kept.entry,
                        fuels: kept.fuels.clone(),
                        binding: lus_image::Words(anchored.unwrap_or_default()),
                        closed: closed_reads(&kept.reads),
                        span,
                        tokens: lus_image::Words(tokens),
                    };
                    chosen = Some((entry, binding, kept.fuels.clone(), taken));
                    break;
                }
                _ if cache.debug => {
                    eprintln!("cache: {} whole: its terms do not hold", current_name(ctx));
                }
                _ => {}
            },
            Err(why) => {
                if cache.debug {
                    eprintln!("cache: {} whole: {why}", current_name(ctx));
                }
            }
        }
    }
    if let Some(state) = ctx.cache_mut() {
        state.timing.checked += clock.elapsed();
    }
    if let Some((entry, binding, fuels, taken)) = chosen {
        if cache.verify {
            // Under `verify` nothing is taken: the statement is elaborated
            // and noted whole, and what it makes is compared with this.
            if let Some(stmt) = run
                .ctx_mut()
                .cache_mut()
                .and_then(|state| state.stmt.as_mut())
            {
                stmt.would = Some(Would {
                    name: stmt.current.name.clone(),
                    whole: true,
                    entry,
                    binding,
                    fuels,
                });
            }
            let ctx = run.ctx_mut();
            ctx.cx_mut().signature_mut().open_journal();
            if let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut()) {
                stmt.whole = Some(ReadRun::start());
            }
            return false;
        }
        let clock = std::time::Instant::now();
        let mark = run.ctx().cx().signature().global_count();
        let start = run.ctx_mut().checkpoint();
        if let Some(definition) = definition {
            run.ctx_mut().begin_definition(definition);
        }
        match apply_whole(run.ctx_mut(), entry, taken.sum, &binding, &fuels) {
            Some(made) => {
                run.ctx_mut().end_definition();
                made.apply(run);
                if let Some(state) = run.ctx_mut().cache_mut() {
                    if by_record && let Some(taking) = &mut state.taking {
                        taking.took += 1;
                        state.by_record += 1;
                    }
                    state.timing.taken += clock.elapsed();
                    if let Some(stmt) = &mut state.stmt {
                        stmt.taken_now = Some(taken);
                    }
                }
                return true;
            }
            None => {
                // An entry that holds and cannot be made again is a fault
                // of the cache: the statement is elaborated from where it
                // began, and noted whole, and a record that gave the entry
                // holds for none after it.
                run.ctx_mut().rewind(start);
                if let Some(taking) = run
                    .ctx_mut()
                    .cache_mut()
                    .and_then(|state| state.taking.as_mut())
                {
                    taking.holds = false;
                }
                if cache.debug {
                    eprintln!(
                        "cache: {} whole: not made again at {mark}",
                        current_name(run.ctx())
                    );
                }
            }
        }
    }
    let ctx = run.ctx_mut();
    ctx.cx_mut().signature_mut().open_journal();
    if let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut()) {
        stmt.whole = Some(ReadRun::start());
    }
    false
}

/// What a statement taken whole leaves outside the context: what a read of
/// each of its globals finds, what the passes found of its body, its
/// definition and its fuels. It is applied once all of the statement is
/// made again, since a rewind of the context does not take it back.
struct WholeMade {
    /// Each global, with the shape of its type and what a read of its body
    /// finds.
    shapes: Vec<(GlobalId, Shape, Shape)>,
    passes: Option<(GlobalId, Taken)>,
    defined: Option<crate::top::Defined>,
    fuels: Option<(ItemRef, Vec<SourceExpr>)>,
}

impl WholeMade {
    /// Applies what the statement left outside the context.
    fn apply(self, run: &mut Elaboration<'_, '_>) {
        if let Some(defined) = self.defined
            && !run
                .definitions
                .iter()
                .any(|known| known.item == defined.item)
        {
            run.definitions.push(defined);
        }
        if let Some((item, fuels)) = self.fuels {
            run.set_item_fuels(item, fuels);
        }
        let Some(state) = run.ctx_mut().cache_mut() else {
            return;
        };
        {
            let mut found = state.found.borrow_mut();
            for (id, ty, (body, body_named)) in self.shapes {
                found.set_type(id, Some(ty));
                found.set(
                    Of::Body,
                    Entity::Global(id),
                    Some((body, Rc::from(body_named))),
                );
            }
        }
        if let Some((global, taken)) = self.passes {
            state.taken_passes.insert(global, taken);
        }
    }
}

/// Makes again in the context what a statement kept whole made: its levels,
/// its terms, its type formers and constructors, its globals with every
/// table that holds something of them, the names of the table of builtins
/// it declared, and what the context says of its item. What it left outside
/// the context is given back, to apply once this succeeded; on `None` the
/// caller rewinds the context, and nothing outside it changed.
fn apply_whole(
    ctx: &mut Ctx<'_, '_>,
    mut entry: Entry,
    sum: [u8; 16],
    binding: &slots::Binding,
    fuels_at: &[i64],
) -> Option<WholeMade> {
    let whole = entry.whole.as_ref()?;
    let state = ctx.cache()?;
    let current = state.current()?;
    let (starts, item, base) = (current.starts, current.item, current.base);
    let (start, tokens) = (current.span.0, current.tokens.clone());
    let machine = current.machine;
    let [globals, type_cons, ctors, levels] = counts(ctx);
    if [globals, type_cons, ctors, levels] != starts {
        return None;
    }
    let limits = [
        globals + count_of(whole.globals.len()),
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
    for (from, to, steps, place) in &entry.edges {
        edges.push((
            resolved(binding, starts, limits, from)?,
            resolved(binding, starts, limits, to)?,
            *steps,
            *place,
        ));
    }
    let mut type_levels = Vec::with_capacity(entry.types.len());
    for made in &entry.types {
        let former = match &made.former {
            Some((global, former)) => Some((
                GlobalId::new(resolved(binding, starts, limits, global)?),
                former.resolved(binding, starts, limits)?,
            )),
            None => None,
        };
        type_levels.push((resolved(binding, starts, limits, &made.level)?, former));
    }
    let mut cells = Vec::new();
    let mut devices = Vec::new();
    let mut levels_of = Vec::with_capacity(whole.globals.len());
    for (at, made) in whole.globals.iter().enumerate() {
        if let Some((_, _, access)) = &made.cell {
            cells.push((at, resolved(binding, starts, limits, access)?));
        }
        if let Some(device) = &made.device {
            devices.push((at, resolved(binding, starts, limits, device)?));
        }
        let scheme = |scheme: &Option<SchemeOut>| match scheme {
            Some(scheme) => scheme.resolved(binding, starts, limits).map(Some),
            None => Some(None),
        };
        levels_of.push(scheme(&made.marks.scheme)?);
    }
    let mut knowns = Vec::with_capacity(whole.knowns.len());
    for (known, reference) in &whole.knowns {
        let known = *Known::ALL.get(*known as usize)?;
        knowns.push((known, resolved(binding, starts, limits, reference)?));
    }
    for (at, text) in names {
        outside[at] = ctx.made_name(&text).0;
    }
    for _ in 0..entry.levels {
        ctx.fresh_level();
    }
    for (from, to, steps, place) in edges {
        let (from, to) = (LevelId::new(from), LevelId::new(to));
        let origin = match place {
            Some(place) => place_origin(ctx, place, &tokens, start)?,
            None => Origin::CHECKER,
        };
        ctx.levels_mut().add_steps(from, to, steps, origin).ok()?;
    }
    let notes = entry.notes.resolved(ctx.cx(), binding, starts, limits)?;
    ctx.levels_mut().take_notes(notes);
    // The piece is read once, each op as it goes into the store.
    let bytes = std::mem::take(&mut entry.piece.0);
    let piece = PieceImage::read(&bytes)?;
    let origins = place_origins(ctx, &piece.places, &tokens, start)?;
    let imported = ctx
        .cx_mut()
        .store_mut()
        .import_image(piece, &outside, &origins)
        .ok()?;
    if !entry.types.is_empty()
        && make_types(ctx, &entry, &imported, (type_cons, ctors), &type_levels).is_none()
    {
        return None;
    }
    take_type_passes(ctx, &entry, type_cons);
    let mut item_global = None;
    for (at, made) in whole.globals.iter().enumerate() {
        let name = ctx.made_name(&made.name);
        let decl = lus_term::signature::GlobalDecl::new(
            name,
            imported.term(made.ty),
            made.body.map(|body| imported.term(body)),
            made.unfold,
            made.kind,
        );
        let id = ctx
            .declare_global_as(made.of_item.then_some(item), decl, Some(made.marks.action))
            .ok()?;
        if id.index() != globals + count_of(at) {
            return None;
        }
        if made.of_item {
            item_global = Some((id, name));
        }
        let c_symbol = made
            .marks
            .c_symbol
            .as_deref()
            .map(|text| ctx.made_name(text));
        let signature = ctx.cx_mut().signature_mut();
        // The record is the one the statement left, in the module of this
        // run.
        let marks = lus_term::signature::GlobalMarks {
            ghost: made.marks.ghost,
            module: signature.marks_of(id)?.module,
            runs_in_checker: made.marks.runs_in_checker,
            variadic: made.marks.variadic,
            c_symbol,
            action: made.marks.action,
            lemma: made.marks.lemma,
            compile: made.marks.compile,
            objective: made.marks.objective,
            scheme: levels_of.get(at)?.clone(),
        };
        signature.set_marks(id, marks).ok()?;
    }
    for (at, access) in cells {
        let made = whole.globals.get(at)?;
        let (ty, value, _) = made.cell.as_ref()?;
        let cell = lus_term::signature::StaticCell {
            ty: imported.term(*ty),
            value: imported.term(*value),
            access: GlobalId::new(access),
        };
        ctx.cx_mut()
            .signature_mut()
            .set_static(GlobalId::new(globals + count_of(at)), cell)
            .ok()?;
    }
    for (at, device) in devices {
        ctx.cx_mut()
            .signature_mut()
            .set_device(GlobalId::new(globals + count_of(at)), GlobalId::new(device))
            .ok()?;
    }
    // A name of the table is noted where the statement noted it: the name
    // of a type or constructor as its type is made, from the definition
    // being elaborated, which a statement taken whole has none of.
    for (known, index) in knowns {
        let found = match known.kind() {
            lus_term::library::Kind::Global => Found::Global(GlobalId::new(index)),
            lus_term::library::Kind::Type => Found::Type(TypeConId::new(index)),
            lus_term::library::Kind::Ctor(_) => Found::Ctor(CtorId::new(index)),
        };
        crate::top::note_known(ctx, known, found);
    }
    // What a read of each global finds, as the run that kept the statement
    // found it: no shape of what is taken is made again.
    let mut shapes = Vec::new();
    for (at, made) in whole.globals.iter().enumerate() {
        let Some(((ty, ty_named), (body, body_named))) = &made.shapes else {
            continue;
        };
        let entities = |named: &[Ref]| -> Option<Vec<Entity>> {
            named
                .iter()
                .map(|reference| ref_entity(binding, starts, limits, reference))
                .collect()
        };
        let (Some(ty_named), Some(body_named)) = (entities(ty_named), entities(body_named)) else {
            continue;
        };
        let id = GlobalId::new(globals + count_of(at));
        shapes.push((id, (*ty, ty_named), (*body, body_named)));
    }
    if whole.absent {
        ctx.set_absent(item);
    }
    let mut passes_made = None;
    if let (Some(passes), Some((global, _))) = (entry.passes.take(), item_global) {
        let made = |op: u32| imported.made.get(op as usize).copied();
        let taken = Taken {
            sum: Some(sum),
            per_part: passes.per_part,
            reads: passes.reads,
            erased: passes.erased,
            may_not_end: passes.may_not_end,
            holds_endless: passes.holds_endless,
            held: passes.held.clone(),
            action: passes.action,
            certificates: passes.certificates,
            lets: passes
                .lets
                .iter()
                .filter_map(|(op, mark)| Some((lus_term::ids::LetId::new(made(*op)?), *mark)))
                .collect(),
            loops: passes
                .loops
                .iter()
                .filter_map(|(op, marks)| {
                    Some((lus_term::ids::FixId::new(made(*op)?), marks.clone()))
                })
                .collect(),
            fixes: passes
                .fixes
                .iter()
                .filter_map(|(op, given)| {
                    Some((lus_term::ids::FixId::new(made(*op)?), given.clone()))
                })
                .collect(),
        };
        passes_made = Some((global, taken));
    }
    let module = ctx.module();
    let defined = whole
        .defined
        .then_some(item_global)
        .flatten()
        .map(|(global, name)| crate::top::Defined {
            item,
            module,
            name,
            global,
        });
    let mut fuels = None;
    if let Some((tree, base)) = base {
        let mut found = Vec::with_capacity(fuels_at.len());
        for at in fuels_at {
            let expr = u32::try_from(i64::from(base) + at).ok()?;
            found.push(SourceExpr::from_parts(tree, expr));
        }
        fuels = Some((item, found));
    }
    // A part of an async function stands where its machine is made, and
    // the plain function leaves what it saw at each `await`, which the
    // other parts are built from. It comes last, and changes the machine
    // only once it cannot fail, so that a statement not made again leaves
    // no machine behind.
    match machine {
        Some((key, true)) => {
            let term = |at: u32| imported.made.get(at as usize).map(|_| imported.term(at));
            let site = |place: (u32, u32)| {
                let (from, to) = tokens.span(place)?;
                Some(lus_diag::span::Span {
                    start: start.checked_add(from)?,
                    end: start.checked_add(to)?,
                })
            };
            crate::machine::restore_seen(ctx, key, whole.seen.as_ref()?, &term, &site)?;
        }
        Some((key, false)) => crate::machine::enter(ctx, key),
        None => {}
    }
    Some(WholeMade {
        shapes,
        passes: passes_made,
        defined,
        fuels,
    })
}

/// What a statement noted whole left, to keep when every write it made is
/// of what it made itself or of names of the table of builtins it declared
/// as them: a later run can then take it whole. `None` when it wrote
/// anything else, which only elaborating it does again.
fn record_whole(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    reads: Vec<Read>,
    journal: &[lus_term::signature::Touched],
    ends: [u32; 4],
    defined: bool,
) -> Option<Pending> {
    use lus_term::signature::Touched;
    let state = ctx.cache()?;
    let current = state.current()?;
    let starts = current.starts;
    let refuse = |ctx: &mut Ctx<'_, '_>, why: &'static str| {
        if let Some(state) = ctx.cache_mut() {
            state.refuse(why);
        }
        None
    };
    if current.had_global {
        return refuse(ctx, "whole: defines what an earlier statement declared");
    }
    // A part of an async function makes its machine, which a part taken
    // whole makes again; no other statement adds one.
    let own_machine = current
        .machine
        .is_some_and(|(key, _)| ctx.machines().contains_key(&key));
    let added = ctx.machine_count().saturating_sub(current.machines);
    if added > usize::from(own_machine) {
        return refuse(ctx, "whole: adds an async function");
    }
    let mine = journal.iter().all(|touched| match touched {
        Touched::Global(id) => id.index() >= starts[Kind::Global as usize],
        Touched::TypeCon(id) => id.index() >= starts[Kind::TypeCon as usize],
        Touched::Ctor(id) => id.index() >= starts[Kind::Ctor as usize],
        Touched::Builtins => true,
    });
    if !mine {
        return refuse(ctx, "whole: writes what an earlier statement made");
    }
    let signature = ctx.cx().signature();
    let (before, now) = (current.builtins, *signature.builtins());
    if before.parts_unnoted() != now.parts_unnoted() {
        return refuse(ctx, "whole: changes the equations or the first thread");
    }
    let mut knowns = Vec::new();
    for known in Known::ALL {
        let (was, is) = (before.found_unnoted(*known), now.found_unnoted(*known));
        if was == is {
            continue;
        }
        match (was, is) {
            (None, Some(found))
                if made_since(
                    starts,
                    match found {
                        Found::Global(id) => Entity::Global(id),
                        Found::Type(id) => Entity::TypeCon(id),
                        Found::Ctor(id) => Entity::Ctor(id),
                    },
                ) =>
            {
                knowns.push((*known, found));
            }
            _ => return refuse(ctx, "whole: changes the builtins otherwise"),
        }
    }
    let item = current.item;
    let was = read_set::pause();
    let mut globals = Vec::new();
    for index in starts[Kind::Global as usize]..ends[Kind::Global as usize] {
        let id = GlobalId::new(index);
        let of = ctx.item_of_global(id);
        if of.is_some_and(|of| of != item) {
            read_set::resume(was);
            return refuse(ctx, "whole: makes the global of another item");
        }
        let Some(decl) = signature.global(id).copied() else {
            read_set::resume(was);
            return None;
        };
        globals.push(HeldGlobal {
            id,
            decl,
            of_item: of == Some(item),
            marks: signature.marks_of(id).cloned().unwrap_or_default(),
            cell: signature.static_cell(id).copied(),
            device: signature.device_of(id),
        });
    }
    read_set::resume(was);
    for index in starts[Kind::TypeCon as usize]..ends[Kind::TypeCon as usize] {
        if ctx.type_info(TypeConId::new(index)).is_none() {
            return refuse(ctx, "whole: a type with no info");
        }
    }
    // A name of the table the statement gave itself is read of what it
    // made: no earlier statement answers for it.
    let reads: Vec<Read> = reads
        .into_iter()
        .filter(|read| match read {
            Read::Builtin(at) => !Known::ALL
                .get(*at as usize)
                .and_then(|known| now.found_unnoted(*known))
                .is_some_and(|found| {
                    made_since(
                        starts,
                        match found {
                            Found::Global(id) => Entity::Global(id),
                            Found::Type(id) => Entity::TypeCon(id),
                            Found::Ctor(id) => Entity::Ctor(id),
                        },
                    )
                }),
            _ => true,
        })
        .collect();
    let state = ctx.cache()?;
    let current = state.current()?;
    let (file, span, tokens, edges_at, notes_at) = (
        current.file,
        current.span,
        current.tokens.clone(),
        current.edges,
        current.notes,
    );
    let plain = current
        .machine
        .and_then(|(key, plain)| plain.then_some(key));
    let item_global = ctx.global_of_item(item);
    let own = move |entity: Entity| made_since(starts, entity);
    let here = Entity::Module(ctx.module());
    let mut answers = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
        sent: None,
    };
    let mut recorder = Recorder::new(&mut answers, &[here], &own);
    record_reads(&mut recorder, reads, &[]);
    let parts = recorder.into_parts();
    let edges: Vec<(LevelId, LevelId, u32, Origin)> = ctx
        .levels()
        .edges()
        .get(edges_at as usize..)
        .unwrap_or(&[])
        .iter()
        .map(|edge| (edge.from, edge.to, edge.steps, edge.origin))
        .collect();
    let notes = ctx.levels().notes_since(notes_at);
    Some(Pending {
        item,
        starts,
        type_cons: (starts[Kind::TypeCon as usize], ends[Kind::TypeCon as usize]),
        ctors: (starts[Kind::Ctor as usize], ends[Kind::Ctor as usize]),
        fuels: Vec::new(),
        file,
        span,
        tokens,
        parts,
        expected: None,
        global: item_global.unwrap_or_else(|| GlobalId::new(u32::MAX)),
        own_made: true,
        levels: (starts[Kind::Level as usize], ends[Kind::Level as usize]),
        edges,
        notes,
        whole: Some(WholeHeld {
            globals,
            knowns,
            absent: ctx.is_absent(item),
            defined,
            plain,
        }),
        ends: Some(ends),
        would: None,
    })
}

/// The entries kept under the key of the statement being elaborated, read
/// once.
fn entries_of(ctx: &mut Ctx<'_, '_>) -> Option<Entries> {
    let state = ctx.cache_mut()?;
    let stmt = state.stmt.as_ref()?;
    if let Some(found) = &stmt.entries {
        return Some(found.clone());
    }
    let hash = stmt.current.hash;
    let found: Vec<(Kept, [u8; 16])> = rows(&state.cache, lus_cache::Table::Statement, &hash)
        .iter()
        .filter_map(|row| Some((read_row::<Kept>(&row.bytes)?, row.sum)))
        .collect();
    let found = Rc::new(found);
    state.stmt.as_mut()?.entries = Some(found.clone());
    Some(found)
}

/// The fuels of a statement counted from the place of its value, or `None`
/// for one of another tree.
fn relative_fuels(state: &State, fuels: &[SourceExpr]) -> Option<Vec<i64>> {
    // A statement with no value, as an `extern`, has no fuels to count.
    if fuels.is_empty() {
        return Some(Vec::new());
    }
    let (tree, base) = state.current()?.base?;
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
    entry: &Kept,
    expected: Option<&(Hash, Vec<Entity>)>,
) -> Result<slots::Binding, String> {
    let state = ctx.cache().ok_or_else(String::new)?;
    let here = Entity::Module(ctx.module());
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
        sent: None,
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
    Ok(binding)
}

/// The fuels an entry of the statement being elaborated ended with, when
/// it has fuels and all its reads hold: the attempts start from them.
pub(crate) fn fuels_to_try(ctx: &mut Ctx<'_, '_>, closed: &mut Table) -> Option<Vec<SourceExpr>> {
    let state = ctx.cache()?;
    let current = state.current()?;
    let (tree, base) = current.base?;
    let entries = entries_of(ctx)?;
    let here = Entity::Module(ctx.module());
    let state = ctx.cache()?;
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
        sent: None,
    };
    let (found, _) = entries.iter().find(|(entry, _)| {
        !entry.fuels.is_empty() && slots::check(&entry.reads, &[here], &mut run).is_some()
    })?;
    let mut fuels = Vec::with_capacity(found.fuels.len());
    for at in &found.fuels {
        let expr = u32::try_from(i64::from(base) + at).ok()?;
        fuels.push(SourceExpr::from_parts(tree, expr));
    }
    if let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut()) {
        stmt.preset = true;
    }
    Some(fuels)
}

/// Whether the fuels an entry gave the attempts did not lead to a body,
/// once: the attempts then start again as with no entry.
pub(crate) fn fuels_were_wrong(ctx: &mut Ctx<'_, '_>) -> bool {
    let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut()) else {
        return false;
    };
    let wrong = stmt.wrong;
    stmt.wrong = false;
    if wrong {
        stmt.preset = false;
    }
    wrong
}

/// What an entry gave a definition: its body, and the global of its item,
/// which the entry declared with the type it holds when the item had none.
pub(crate) struct Loaded {
    pub(crate) body: TermId,
    pub(crate) global: GlobalId,
}

/// Before the body of the definition of `item`, named `name`, is
/// elaborated, with the global its declaration made when there is one: the
/// body of an entry that holds, read into the run, or `None`, and then the
/// reads of the body are noted from here on. An entry that cannot be read
/// back is no entry: what reading it made is undone, and the body is
/// elaborated.
pub(crate) fn before_body(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    item: ItemRef,
    name: Name,
    expected: Option<GlobalId>,
) -> Option<Loaded> {
    let state = ctx.cache()?;
    let current = state.current()?;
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
    let cache = state.cache.clone();
    let clock = std::time::Instant::now();
    let entries = entries_of(ctx)?;
    let read_time = clock.elapsed();
    if cache.debug && entries.is_empty() {
        eprintln!("cache: {}: no entry", current_name(ctx));
    }
    let mut chosen = None;
    let fuels_now = relative_fuels(ctx.cache()?, &ctx.fuelled_sites());
    let key = ctx.cache()?.current()?.hash;
    for (kept, _) in entries.iter() {
        if kept.whole || Some(&kept.fuels) != fuels_now.as_ref() {
            continue;
        }
        match holds(ctx, closed, kept, expected_shape.as_ref()) {
            // An entry holds the type of its body when it declared the
            // global of its item, and only then.
            Ok(binding) => match entry_named(&cache, &key, &kept.entry) {
                Some(entry)
                    if terms_bound(&entry, &binding)
                        && entry.ty.is_some() == expected.is_none() =>
                {
                    chosen = Some((entry, binding, kept.fuels.clone()));
                    break;
                }
                _ if cache.debug => {
                    eprintln!("cache: {}: its terms do not hold", current_name(ctx))
                }
                _ => {}
            },
            Err(why) => {
                if cache.debug {
                    eprintln!("cache: {}: {why}", current_name(ctx));
                }
            }
        }
    }
    let checked_time = clock.elapsed() - read_time;
    if let Some(state) = ctx.cache_mut() {
        state.timing.read += read_time;
        state.timing.checked += checked_time;
    }
    // Under `verify` nothing is taken: the first entry that would be is
    // compared with what the statement makes.
    if cache.verify
        && let Some((entry, binding, fuels)) = chosen.take()
        && let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut())
        && stmt.would.is_none()
    {
        stmt.would = Some(Would {
            name: stmt.current.name.clone(),
            whole: false,
            entry,
            binding,
            fuels,
        });
    }
    if let Some((entry, binding, _)) = chosen {
        let clock = std::time::Instant::now();
        let start = ctx.checkpoint();
        let loaded = load(ctx, entry, &binding, name, expected);
        if let Some(state) = ctx.cache_mut() {
            state.timing.taken += clock.elapsed();
        }
        match loaded {
            Some((loaded, passes)) => {
                let state = ctx.cache_mut()?;
                state.bodies += 1;
                let epoch = state.bodies;
                state
                    .stmt
                    .as_mut()?
                    .begin_body(epoch, || Body::Taken(passes));
                return Some(loaded);
            }
            None => {
                ctx.rewind(start);
                if cache.debug {
                    eprintln!("cache: {}: not read back", current_name(ctx));
                }
            }
        }
    }
    let [globals, type_cons, ctors, levels] = counts(ctx);
    let edges = ctx.levels().edge_count();
    let notes = ctx.levels().notes_at();
    let state = ctx.cache_mut()?;
    state.bodies += 1;
    let epoch = state.bodies;
    let stmt = state.stmt.as_mut()?;
    if stmt.preset {
        // The fuels came from an entry that is not taken.
        stmt.wrong = true;
        drop(stmt.body.take());
        return None;
    }
    let recording = Recording {
        levels,
        edges,
        notes,
        globals,
        type_cons,
        ctors,
        expected: expected_shape,
    };
    stmt.begin_body(epoch, || Body::Noting(recording, ReadRun::start()));
    None
}

fn current_name(ctx: &Ctx<'_, '_>) -> String {
    ctx.cache()
        .and_then(|state| state.current())
        .map_or_else(String::new, |current| current.name.clone())
}

/// The thing of this run an entry names, under its binding.
fn ref_entity(
    binding: &slots::Binding,
    starts: [u32; 4],
    limits: [u32; 4],
    reference: &Ref,
) -> Option<Entity> {
    match reference {
        Ref::Slot(slot) => binding.get(*slot),
        Ref::Own(kind, _) => {
            let index = resolved(binding, starts, limits, reference)?;
            match *kind {
                0 => Some(Entity::Global(GlobalId::new(index))),
                1 => Some(Entity::TypeCon(TypeConId::new(index))),
                2 => Some(Entity::Ctor(CtorId::new(index))),
                3 => Some(Entity::Level(LevelId::new(index))),
                _ => None,
            }
        }
        Ref::Name(_) => None,
    }
}

/// The thing outside a piece an entity is.
fn outside_of(entity: Entity) -> Option<Outside> {
    match entity {
        Entity::Global(id) => Some(Outside::Global(id)),
        Entity::TypeCon(id) => Some(Outside::TypeCon(id)),
        Entity::Ctor(id) => Some(Outside::Ctor(id)),
        Entity::Level(id) => Some(Outside::Level(id)),
        Entity::Decided(id) => Some(Outside::Decided(id)),
        Entity::Module(_) | Entity::Item(_) => None,
    }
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
/// constraints, and the global of the item `name` when `expected`, the
/// global declared already, is none. What the passes found of the body
/// comes with it. On `None` the caller rewinds the context.
fn load(
    ctx: &mut Ctx<'_, '_>,
    mut entry: Entry,
    binding: &slots::Binding,
    name: Name,
    expected: Option<GlobalId>,
) -> Option<(Loaded, Option<Taken>)> {
    let state = ctx.cache()?;
    let current = state.current()?;
    let (starts, item) = (current.starts, current.item);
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
    for (from, to, steps, place) in &entry.edges {
        edges.push((
            resolved(binding, starts, limits, from)?,
            resolved(binding, starts, limits, to)?,
            *steps,
            *place,
        ));
    }
    let mut type_levels = Vec::with_capacity(entry.types.len());
    for made in &entry.types {
        let former = match &made.former {
            Some((global, former)) => Some((
                GlobalId::new(resolved(binding, starts, limits, global)?),
                former.resolved(binding, starts, limits)?,
            )),
            None => None,
        };
        type_levels.push((resolved(binding, starts, limits, &made.level)?, former));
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
    for (from, to, steps, place) in edges {
        let (from, to) = (LevelId::new(from), LevelId::new(to));
        let origin = match place {
            Some(place) => place_origin(ctx, place, &tokens, start)?,
            None => Origin::CHECKER,
        };
        ctx.levels_mut().add_steps(from, to, steps, origin).ok()?;
    }
    let notes = entry.notes.resolved(ctx.cx(), binding, starts, limits)?;
    ctx.levels_mut().take_notes(notes);
    // The piece is read once, each op as it goes into the store.
    let bytes = std::mem::take(&mut entry.piece.0);
    let piece = PieceImage::read(&bytes)?;
    let origins = place_origins(ctx, &piece.places, &tokens, start)?;
    let imported = ctx
        .cx_mut()
        .store_mut()
        .import_image(piece, &outside, &origins)
        .ok()?;
    if !entry.types.is_empty()
        && make_types(ctx, &entry, &imported, (type_cons, ctors), &type_levels).is_none()
    {
        return None;
    }
    take_type_passes(ctx, &entry, type_cons);
    let global = match (expected, entry.ty) {
        (Some(global), None) => global,
        // The piece named the global by the id it was to have.
        (None, Some(ty)) => {
            let ty = imported.term(ty);
            let global = ctx
                .declare_item(item, name, ty, lus_term::signature::GlobalKind::Def)
                .ok()?;
            ctx.set_definition_global(global);
            (global.index() == globals).then_some(global)?
        }
        _ => return None,
    };
    let mut taken_passes = None;
    if let Some(passes) = entry.passes.take() {
        let made = |op: u32| imported.made.get(op as usize).copied();
        let taken = Taken {
            sum: None,
            per_part: passes.per_part,
            reads: passes.reads,
            erased: passes.erased,
            may_not_end: passes.may_not_end,
            holds_endless: passes.holds_endless,
            held: passes.held.clone(),
            action: passes.action,
            certificates: passes.certificates,
            lets: passes
                .lets
                .iter()
                .filter_map(|(op, mark)| Some((lus_term::ids::LetId::new(made(*op)?), *mark)))
                .collect(),
            loops: passes
                .loops
                .iter()
                .filter_map(|(op, marks)| {
                    Some((lus_term::ids::FixId::new(made(*op)?), marks.clone()))
                })
                .collect(),
            fixes: passes
                .fixes
                .iter()
                .filter_map(|(op, given)| {
                    Some((lus_term::ids::FixId::new(made(*op)?), given.clone()))
                })
                .collect(),
        };
        taken_passes = Some(taken);
    }
    Some((
        Loaded {
            body: imported.term(entry.body),
            global,
        },
        taken_passes,
    ))
}

/// Makes again the type formers and constructors of an entry, at the ids
/// its piece named them by, and says what the elaborator knows of them, as
/// a `type` does.
fn make_types(
    ctx: &mut Ctx<'_, '_>,
    entry: &Entry,
    imported: &lus_term::store::portable::Imported,
    (first_type, first_ctor): (u32, u32),
    levels: &[(u32, Option<(GlobalId, lus_term::instance::Scheme)>)],
) -> Option<()> {
    let state = ctx.cache()?;
    let mut syms = Vec::with_capacity(entry.ctors.len());
    for made in &entry.ctors {
        syms.push(ctx.session().interner.find(&made.sym)?);
    }
    let module = ctx.module();
    let item = state.current()?.item;
    for (at, (made, (level, former))) in entry.types.iter().zip(levels).enumerate() {
        let name = ctx.made_name(&made.name);
        let id = ctx
            .cx_mut()
            .signature_mut()
            .add_type_con(lus_term::signature::TypeConDecl {
                name,
                own_params: imported.telescope(made.params),
                own_indices: imported.telescope(made.indices),
                own_level: LevelId::new(*level),
                class: made.class,
                ctors: Vec::new(),
                tagged: None,
                claim: made.claim,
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
        if let Some((global, former)) = former {
            ctx.cx_mut()
                .signature_mut()
                .set_former_scheme(id, *global, former.clone());
        }
    }
    for (at, made) in entry.ctors.iter().enumerate() {
        let name = ctx.made_name(&made.name);
        let visible = if made.everywhere {
            lus_term::signature::Visible::Everywhere
        } else {
            lus_term::signature::Visible::Module(module.index())
        };
        let id = ctx
            .cx_mut()
            .signature_mut()
            .add_ctor(lus_term::signature::CtorDecl {
                name,
                type_con: TypeConId::new(first_type + made.type_con),
                own_fields: imported.telescope(made.fields),
                own_result_indices: imported.list(made.result, made.result_len),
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
fn record_reads(recorder: &mut Recorder<'_>, reads: Vec<Read>, own: &[GlobalId]) {
    let mut values = Vec::new();
    let mut tables = Vec::new();
    let mut builtins = Vec::new();
    let mut params = Vec::new();
    for read in reads {
        match read {
            Read::Param { global, name } if !own.contains(&global) => {
                params.push((Entity::Global(global), name));
            }
            Read::Param { .. } => {}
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
            Read::Body(id) if !own.contains(&id) => values.push((Of::Body, Entity::Global(id))),
            Read::HasBody(id) if !own.contains(&id) => values.push((Of::Has, Entity::Global(id))),
            Read::TypeCon(id) => values.push((Of::TypeCon, Entity::TypeCon(id))),
            Read::Ctor(id) => values.push((Of::Ctor, Entity::Ctor(id))),
            Read::Derived(Derived::Closed, id) if !own.contains(&id) => {
                values.push((Of::Closed, Entity::Global(id)));
            }
            Read::Derived(Derived::Info, id) if !own.contains(&id) => {
                values.push((Of::Info, Entity::Global(id)));
            }
            Read::Derived(Derived::Seen, id) => values.push((Of::Seen, Entity::Global(id))),
            Read::Derived(Derived::NotBuiltin, id) => {
                values.push((Of::NotBuiltin, Entity::Global(id)));
            }
            Read::Derived(Derived::Function, id) if !own.contains(&id) => {
                values.push((Of::Function, Entity::Global(id)));
            }
            Read::Table(table) => tables.push(table),
            Read::Builtin(at) => builtins.push(at),
            // A read of the reader's own global, which is what it keeps.
            Read::Body(_)
            | Read::HasBody(_)
            | Read::Derived(Derived::Closed | Derived::Info | Derived::Function, _) => {}
        }
    }
    for table in tables {
        recorder.table(table);
    }
    for at in builtins {
        recorder.builtin(at);
    }
    // A value whose thing a read before it names goes first, so that fewer
    // things are found by anchors: each thing read waits until a value
    // recorded names it, and only when none waits so does the first left
    // take an anchor. Each value is recorded once, in an order the reads
    // alone decide.
    let mut waiting: BTreeMap<Entity, Vec<Of>> = BTreeMap::new();
    let mut first_met = Vec::new();
    for (of, entity) in values {
        waiting
            .entry(entity)
            .or_insert_with(|| {
                first_met.push(entity);
                Vec::new()
            })
            .push(of);
    }
    let mut ready: std::collections::VecDeque<Entity> = first_met
        .iter()
        .copied()
        .filter(|entity| recorder.bound(*entity).is_some())
        .collect();
    let mut slotted = recorder.slotted().len();
    let mut next_anchor = 0;
    loop {
        while let Some(entity) = ready.pop_front() {
            let Some(ofs) = waiting.remove(&entity) else {
                continue;
            };
            for of in ofs {
                recorder.value(of, entity);
            }
            let now = recorder.slotted();
            ready.extend(
                now.get(slotted..)
                    .unwrap_or_default()
                    .iter()
                    .filter(|entity| waiting.contains_key(entity)),
            );
            slotted = now.len();
        }
        while first_met
            .get(next_anchor)
            .is_some_and(|entity| !waiting.contains_key(entity))
        {
            next_anchor += 1;
        }
        let Some(&entity) = first_met.get(next_anchor) else {
            break;
        };
        ready.push_back(entity);
    }
    for (entity, name) in params {
        recorder.param(entity, &name, false);
    }
}

/// The words written in the bytes `span` of `file`: each run of letters,
/// digits and `_`.
fn written_words(
    ctx: &Ctx<'_, '_>,
    file: lus_diag::span::FileId,
    span: (u32, u32),
) -> BTreeSet<String> {
    let text = ctx.session().sources.text(file);
    let bytes = text
        .get(span.0 as usize..span.1 as usize)
        .unwrap_or_default();
    bytes
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .filter(|word| !word.is_empty())
        .map(str::to_string)
        .collect()
}

/// The reads of the names that the parameters of what a statement made may
/// hold copied: for each global of another statement the record names, each
/// name of one of its parameters, or of a binder of its body when the
/// statement unfolded it, that a name of `names` is. A type that a
/// definition takes from a call of another, such as `g = f(a)`, holds the
/// names of the parameters `f` has left, and a call of `g` goes by them, so
/// the statement reads them; a name it holds by chance makes a read too,
/// which only makes it read more.
fn copied_names(
    ctx: &Ctx<'_, '_>,
    recorder: &mut Recorder<'_>,
    names: &BTreeSet<String>,
    unfolded: &[GlobalId],
) {
    if names.is_empty() {
        return;
    }
    let globals: Vec<GlobalId> = recorder
        .slotted()
        .iter()
        .filter_map(|entity| match entity {
            Entity::Global(id) => Some(*id),
            _ => None,
        })
        .collect();
    for global in globals {
        let params = values::parameter_names(ctx, global);
        let mut seen = BTreeSet::new();
        for name in params.iter() {
            if names.contains(name) && seen.insert(name.clone()) {
                recorder.param(Entity::Global(global), name, false);
            }
        }
    }
    // A body unfolded may leave the names of its binders in what the
    // statement made, as a function it gives back.
    for &global in unfolded {
        let found = values::body_names(ctx, global);
        for name in found.intersection(names) {
            recorder.param(Entity::Global(global), name, true);
        }
    }
}

/// After the body of the definition of `item` is elaborated into `body`
/// for `global`, with its type when none was written: the entry the
/// statement will write if it ends with nothing an entry cannot hold.
pub(crate) fn after_body(ctx: &mut Ctx<'_, '_>, closed: &mut Table, global: GlobalId) {
    let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut()) else {
        return;
    };
    let Some((epoch, recording, reads)) = stmt.end_body() else {
        return;
    };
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
    let Some(current) = state.current() else {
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
                        Found::Global(id) => Entity::Global(id),
                        Found::Type(id) => Entity::TypeCon(id),
                        Found::Ctor(id) => Entity::Ctor(id),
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
        sent: None,
    };
    let mut recorder = Recorder::new(&mut run, &[here], &own);
    record_reads(&mut recorder, reads, &[global]);
    let expected = recording
        .expected
        .as_ref()
        .map(|(hash, named)| (*hash, recorder.outs(named)));
    let parts = recorder.into_parts();
    let edges: Vec<(LevelId, LevelId, u32, Origin)> = ctx
        .levels()
        .edges()
        .get(recording.edges as usize..)
        .unwrap_or(&[])
        .iter()
        .map(|edge| (edge.from, edge.to, edge.steps, edge.origin))
        .collect();
    let notes = ctx.levels().notes_since(recording.notes);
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
        notes,
        whole: None,
        ends: None,
        would: None,
    };
    if let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut()) {
        stmt.body = Some((epoch, Body::Made(Box::new(pending))));
    }
}

/// Writes the entries of the bodies the run elaborated, as the run leaves
/// them.
/// Writes the entries of the statements finished so far whose globals and
/// type formers all lie below `upto`, which the passes went over, and lets
/// go of what the run held of them: the run's memory holds the statements
/// of one piece at a time, not of the whole run.
///
/// # Cost
///
/// One export of each statement's terms and one write to the store for
/// them all.
pub(crate) fn keep_passed(
    ctx: &mut Ctx<'_, '_>,
    info: &lus_term::check::CheckInfo,
    upto: (u32, u32),
) {
    let clock = std::time::Instant::now();
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let passed = state
        .finished
        .iter()
        .take_while(|(_, pending)| {
            pending.ends.is_some_and(|ends| {
                ends[Kind::Global as usize] <= upto.0 && ends[Kind::TypeCon as usize] <= upto.1
            })
        })
        .count();
    if passed == 0 {
        return;
    }
    let batch: Vec<(Hash, Pending)> = state.finished.drain(..passed).collect();
    let (rows, held_rows) = entries_of_finished(ctx, info, batch);
    let Some(cache) = ctx.cache().map(|state| state.cache.clone()) else {
        return;
    };
    let mut write = cache.store.write();
    for (hash, bytes) in &rows {
        write.row(lus_cache::Table::Statement, hash, bytes);
    }
    for (hash, bytes) in &held_rows {
        write.row(lus_cache::Table::Entry, hash, bytes);
    }
    let written = if write.commit() { rows.len() } else { 0 };
    if let Some(state) = ctx.cache_mut() {
        state.written += count_of(written);
        state.timing.written += clock.elapsed();
    }
}

/// The rows of the entries of `batch`, of the statement and of what it
/// made, and what the record of each statement's module keeps of it, in
/// [`State::made`].
#[allow(clippy::type_complexity)]
fn entries_of_finished(
    ctx: &mut Ctx<'_, '_>,
    info: &lus_term::check::CheckInfo,
    batch: Vec<(Hash, Pending)>,
) -> (Vec<(Hash, Vec<u8>)>, Vec<(Hash, Vec<u8>)>) {
    let mut rows = Vec::new();
    let mut held_rows = Vec::new();
    let Some(cache) = ctx.cache().map(|state| state.cache.clone()) else {
        return (rows, held_rows);
    };
    for (hash, mut pending) in batch {
        let would = pending.would.take();
        // The statement, by its place among those the run went through, as
        // the first global it made names it.
        let stmt = ctx.cache().and_then(|state| {
            let first = pending.starts[Kind::Global as usize];
            let made = pending
                .ends
                .is_some_and(|ends| ends[Kind::Global as usize] > first);
            let (stmt, _) = *state.owners[Kind::Global as usize].get(first as usize)?;
            (made && stmt != u32::MAX).then_some(stmt)
        });
        let found = entry_of(ctx, info, pending);
        if let (Some(stmt), Some((kept, _, _))) = (stmt, &found)
            && let Some(state) = ctx.cache_mut()
        {
            state.entry_sums.insert(stmt, (hash, kept.entry));
        }
        if let Some(would) = &would {
            let differs = match &found {
                Some((kept, held, bound)) => difference(would, kept, held, bound),
                None => Some("keeps no entry".to_string()),
            };
            if let Some(why) = differs {
                cache.differ(format!(
                    "{}: an entry would be taken, and the statement {why}",
                    would.name
                ));
            }
        }
        let made = match found
            .and_then(|(kept, held, bound)| Some((row_bytes(&kept)?, kept, held, bound)))
        {
            Some((bytes, kept, held, bound)) => {
                let bound: Vec<Option<Entity>> = bound.into_iter().map(Some).collect();
                rows.push((hash, bytes));
                held_rows.push((hash, held));
                let anchored = ctx.cache().and_then(|state| {
                    slots::Binding::anchor_words(&bound, &mut |entity| state.anchor_of(entity))
                });
                let closed = closed_reads(&kept.reads);
                anchored.map(|anchored| ModuleStmt {
                    key: hash,
                    sum: kept.entry,
                    fuels: kept.fuels,
                    binding: lus_image::Words(anchored),
                    closed,
                    span: (0, 0),
                    tokens: lus_image::Words(Vec::new()),
                })
            }
            None => None,
        };
        if let Some(state) = ctx.cache_mut() {
            state.made.push(made);
        }
    }
    (rows, held_rows)
}

pub(crate) fn finish_run(ctx: &mut Ctx<'_, '_>, info: &lus_term::check::CheckInfo) {
    let clock = std::time::Instant::now();
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let finished = std::mem::take(&mut state.finished);
    let passes = std::mem::take(&mut state.passes_records);
    // The entries of the statements left first: the record of the last
    // module names what their bindings hold.
    let (rows, held_rows) = entries_of_finished(ctx, info, finished);
    module_ends(ctx);
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let records = std::mem::take(&mut state.records);
    state.ended = true;
    let reads: Vec<_> = records
        .iter()
        .map(|record| module_record_reads(ctx, record.module, &record.making))
        .collect();
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let made = std::mem::take(&mut state.made);
    // A module every statement of which is taken or kept whole keeps its
    // record.
    let mut modules = Vec::new();
    for (
        RecordMade {
            module,
            own,
            tables,
            making,
        },
        reads,
    ) in records.into_iter().zip(reads)
    {
        let Some((stmts_read, modules_read)) = reads else {
            continue;
        };
        let stmts: Option<Vec<ModuleStmt>> = making
            .into_iter()
            .map(|making| match making {
                Making::Taken(stmt) => Some(stmt),
                Making::Kept {
                    key,
                    at,
                    span,
                    tokens,
                } => made
                    .get(at)
                    .cloned()
                    .flatten()
                    .filter(|stmt| stmt.key == key)
                    .map(|stmt| ModuleStmt {
                        span,
                        tokens: lus_image::Words(tokens),
                        ..stmt
                    }),
            })
            .collect();
        let Some(stmts) = stmts else {
            continue;
        };
        let Some(record) = ctx
            .cache()
            .and_then(|state| named_record(state, ctx, stmts, tables, &stmts_read, &modules_read))
        else {
            continue;
        };
        if let Some(bytes) = row_bytes(&record) {
            if let Some(state) = ctx.cache_mut() {
                state.record_ids.insert(module, record_sum(&bytes));
            }
            modules.push((own, bytes));
        }
    }
    // The records of the passes over the pieces of a module with a record,
    // under that record.
    let by_record: Vec<(Hash, Vec<u8>)> = ctx
        .cache_mut()
        .map(|state| {
            let pending = std::mem::take(&mut state.module_groups);
            pending
                .into_iter()
                .filter(|(_, (_, missing, _))| *missing)
                .filter_map(|(module, (per_part, _, groups))| {
                    let record = state.record_ids.get(&module)?;
                    let bytes = row_bytes(&PassesRecord { groups })?;
                    Some((passes_key_by_record(record, per_part), bytes))
                })
                .collect()
        })
        .unwrap_or_default();
    let Some(cache) = ctx.cache().map(|state| state.cache.clone()) else {
        return;
    };
    let written = {
        let mut write = cache.store.write();
        for (hash, bytes) in &rows {
            write.row(lus_cache::Table::Statement, hash, bytes);
        }
        for (hash, bytes) in &held_rows {
            write.row(lus_cache::Table::Entry, hash, bytes);
        }
        for (prefix, bytes) in modules.iter().chain(&passes).chain(&by_record) {
            write.row(lus_cache::Table::Module, prefix, bytes);
        }
        if write.commit() { rows.len() } else { 0 }
    };
    if let Some(state) = ctx.cache_mut() {
        state.written += count_of(written);
        state.timing.written += clock.elapsed();
    }
}

/// The record of a module of these statements, their bindings naming the
/// statements and modules they hold things by in the record's table of
/// names, as a later run reads them.
fn named_record(
    state: &State,
    ctx: &Ctx<'_, '_>,
    stmts: Vec<ModuleStmt>,
    tables: Hash,
    stmts_read: &[(u32, [u8; 16])],
    modules_read: &[(ModuleId, Hash)],
) -> Option<ModuleRecord> {
    let session = ctx.session();
    let equations = equations(ctx);
    let mut names: Vec<String> = Vec::new();
    let mut at: BTreeMap<String, u32> = BTreeMap::new();
    let mut name = |text: &str| -> u32 {
        if let Some(found) = at.get(text) {
            return *found;
        }
        let place = count_of(names.len());
        names.push(text.to_string());
        at.insert(text.to_string(), place);
        place
    };
    let mut named = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        let mut words = stmt.binding.0.clone();
        slots::Binding::map_anchors(&mut words, &mut |anchor| {
            let module = |at: u32| {
                session
                    .modules()
                    .get(at as usize)
                    .map(|module| &module.name)
            };
            Some(match anchor {
                slots::Anchor::Made {
                    kind,
                    stmt: Some(at),
                    local,
                } => slots::Anchor::Made {
                    kind,
                    stmt: Some(name(state.keys.get(at as usize)?)),
                    local,
                },
                slots::Anchor::Module(at) => slots::Anchor::Module(name(module(at)?)),
                slots::Anchor::Item(at, index) => slots::Anchor::Item(name(module(at)?), index),
                // A decided hole a table holds is the one of its equation.
                slots::Anchor::Decided(id) => {
                    let (equation, _) = equations
                        .iter()
                        .find(|(_, found)| found.is_some_and(|found| found.index() == id))?;
                    slots::Anchor::Decided(name(equation))
                }
                other => other,
            })
        })?;
        named.push(ModuleStmt {
            binding: lus_image::Words(words),
            ..stmt
        });
    }
    let mut stmts_named = Vec::with_capacity(stmts_read.len());
    for (stmt, sum) in stmts_read {
        stmts_named.push((name(state.keys.get(*stmt as usize)?), *sum));
    }
    let mut modules_named = Vec::with_capacity(modules_read.len());
    for (module, own) in modules_read {
        let module = session.modules().get(module.index() as usize)?;
        modules_named.push((name(&module.name), *own));
    }
    Some(ModuleRecord {
        names,
        tables,
        stmts_read: stmts_named,
        modules_read: modules_named,
        stmts: named,
    })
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
        Outside::Decided(id) => return recorder.reach(Entity::Decided(id)).map(Ref::Slot),
    };
    let at = kind as usize;
    if index >= starts[at] && index < ends[at] {
        return Some(Ref::Own(u8::try_from(at).ok()?, index - starts[at]));
    }
    recorder.reach(values::entity_of(outside)?).map(Ref::Slot)
}

/// The entry of a body whose statement ended clean, its terms read off its
/// global as the statement left them: the row that checks it, the bytes of
/// the entry, and what each slot of the row's reads stood for.
fn entry_of(
    ctx: &mut Ctx<'_, '_>,
    info: &lus_term::check::CheckInfo,
    pending: Pending,
) -> Option<(Kept, Vec<u8>, Vec<Entity>)> {
    let state = ctx.cache()?;
    let ends = pending.ends?;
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
    let edge_places: Vec<Option<(u32, u32)>> = pending
        .edges
        .iter()
        .map(|(_, _, _, origin)| place(*origin))
        .collect();
    let mut export = Export::new(ctx.cx().store(), &text, &known)
        .with_places(&place)
        .without_hashes();
    // A statement kept whole holds every global it made; a body, its body,
    // and its type when the statement made its global.
    let mut held_out = Vec::new();
    let mut seen_out = None;
    let made = match &pending.whole {
        None => {
            let decl = *ctx.cx().signature().global(pending.global)?;
            let body = decl.body_unnoted()?;
            export.term(body).and_then(|body| {
                let ty = if pending.own_made {
                    Some(export.term(decl.ty)?)
                } else {
                    None
                };
                Ok((body, ty))
            })
        }
        Some(whole) => {
            let mut made = Ok((0, None));
            for global in &whole.globals {
                let ty = export.term(global.decl.ty);
                let body = global.decl.body_unnoted().map(|body| export.term(body));
                let cell = global
                    .cell
                    .map(|cell| (export.term(cell.ty), export.term(cell.value)));
                match (
                    ty,
                    body.transpose(),
                    cell.map(|(ty, value)| Ok::<_, lus_term::error::CoreError>((ty?, value?)))
                        .transpose(),
                ) {
                    (Ok(ty), Ok(body), Ok(cell)) => held_out.push((ty, body, cell)),
                    (Err(error), ..) | (_, Err(error), _) | (.., Err(error)) => {
                        made = Err(error);
                        break;
                    }
                }
            }
            // What the plain function saw, by its terms in the piece and
            // its sites in the statement.
            if let Some(key) = whole.plain {
                let site = |span: lus_diag::span::Span| {
                    if span.start < start || span.end > end {
                        return None;
                    }
                    tokens.place(span.start - start, span.end - start)
                };
                let kept =
                    crate::machine::kept_seen(ctx, key, &mut |term| export.term(term).ok(), &site);
                match kept {
                    Some(kept) => seen_out = Some(kept),
                    None => made = Err(lus_term::error::CoreError::BadId),
                }
            }
            made
        }
    };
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
    let mut type_formers = Vec::new();
    for at in pending.type_cons.0..pending.type_cons.1 {
        let id = TypeConId::new(at);
        let decl = ctx.cx().signature().type_con(id)?.clone();
        let Some(info) = ctx.type_info(id) else {
            if debugs(ctx) {
                eprintln!("cache: a type with no info");
            }
            return None;
        };
        type_levels.push(decl.own_level);
        let signature = ctx.cx().signature();
        type_formers.push(
            signature
                .former_global(id)
                .zip(signature.former_scheme(id).cloned()),
        );
        types.push(TypeOut {
            name: ctx.text_of(decl.name),
            params: export.telescope(decl.own_params).ok()?,
            indices: export.telescope(decl.own_indices).ok()?,
            level: Ref::Name(String::new()),
            class: decl.class,
            tagged: decl.tagged,
            claim: decl.claim,
            of_item: ctx.type_of_item(pending.item) == Some(id),
            is_pub: info.is_pub,
            former: None,
        });
    }
    let mut ctors = Vec::new();
    for at in pending.ctors.0..pending.ctors.1 {
        let id = CtorId::new(at);
        let decl = *ctx.cx().signature().ctor(id)?;
        let type_con = decl.type_con.index().checked_sub(pending.type_cons.0);
        let Some(type_con) = type_con.filter(|_| decl.type_con.index() < pending.type_cons.1)
        else {
            if debugs(ctx) {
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
            fields: export.telescope(decl.own_fields).ok()?,
            result: export.list(decl.own_result_indices).ok()?,
            result_len: decl.own_result_indices.len,
            everywhere: decl.visible == lus_term::signature::Visible::Everywhere,
            is_pub: found.is_pub,
        });
    }
    // What the passes found of the body, when they found nothing wrong.
    let global = pending.global;
    let passes_reads = state.passed.get(&global).cloned();
    let per_part = state.passed_per_part.get(&global).copied().unwrap_or(false);
    let passes = passes_reads.map(|reads| Passes {
        per_part,
        reads: lus_image::Bytes(reads_image(&reads)),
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
        holds_endless: info
            .holds_endless
            .get(global.index() as usize)
            .copied()
            .unwrap_or(0),
        held: info
            .held
            .get(global.index() as usize)
            .map(|sets| {
                sets.iter()
                    .map(|set| (set.binders.clone(), set.matched))
                    .collect()
            })
            .unwrap_or_default(),
        action: ctx.cx().signature().is_action(global),
        certificates: info.of_global(global),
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
        fixes: export
            .fix_places()
            .into_iter()
            .map(|(id, op)| (op, info.of_fix(id)))
            .collect(),
    });
    let piece = export.finish();
    let starts = pending.starts;
    // What a read of each global the statement made finds, which a run that
    // takes it reads off the entry.
    let mut held_shapes: Vec<Option<(Shape, slots::Value)>> = Vec::new();
    if let Some(whole) = &pending.whole {
        let mut run = Run {
            ctx,
            closed: None,
            state,
            info: None,
            sent: None,
        };
        for global in &whole.globals {
            // A global the run changed after the statement, as the body a
            // later definition gives a forward declaration, is read as it
            // is when it is read.
            let now = ctx.cx().signature().global(global.id).copied();
            let same = now.is_some_and(|now| {
                now.ty == global.decl.ty && now.body_unnoted() == global.decl.body_unnoted()
            });
            if !same {
                held_shapes.push(None);
                continue;
            }
            let ty = run.type_shape(global.id);
            let body = slots::Answers::value(&mut run, Of::Body, Entity::Global(global.id));
            held_shapes.push(ty.zip(body));
        }
    }
    let own = move |entity: Entity| made_since(starts, entity);
    let mut run = Run {
        ctx,
        closed: None,
        state,
        info: None,
        sent: None,
    };
    let mut recorder = Recorder::resume(&mut run, pending.parts, &own);
    let mut outside = Vec::with_capacity(piece.outside.len());
    for found in &piece.outside {
        outside.push(reference(&mut recorder, ctx, starts, ends, *found)?);
    }
    // The names a call of what the statement made goes by are those of the
    // parameters of their types; any other name a term holds is for
    // printing. A name the statement writes itself is its own, and one it
    // does not write came from what it read.
    let mut held_names: BTreeSet<String> = (starts[Kind::Global as usize]
        ..ends[Kind::Global as usize])
        .map(GlobalId::new)
        .chain(std::iter::once(pending.global))
        .flat_map(|global| values::parameter_names(ctx, global).to_vec())
        // A name the checker makes, with `#`, is no name a call can write.
        .filter(|name| !name.contains('#'))
        .collect();
    if !held_names.is_empty() {
        let written = written_words(ctx, file, (start, end));
        held_names.retain(|name| !written.contains(name));
    }
    let unfolded = recorder.bodies_read();
    copied_names(ctx, &mut recorder, &held_names, &unfolded);
    let mut edges = Vec::with_capacity(pending.edges.len());
    for ((from, to, steps, _), place) in pending.edges.iter().zip(edge_places) {
        edges.push((
            reference(&mut recorder, ctx, starts, ends, Outside::Level(*from))?,
            reference(&mut recorder, ctx, starts, ends, Outside::Level(*to))?,
            *steps,
            place,
        ));
    }
    let notes = {
        let cx = ctx.cx();
        let mut named = |outside| reference(&mut recorder, ctx, starts, ends, outside);
        NotesOut::of(&pending.notes, cx, &mut named)?
    };
    for ((made, level), former) in types.iter_mut().zip(type_levels).zip(&type_formers) {
        made.level = reference(&mut recorder, ctx, starts, ends, Outside::Level(level))?;
        if let Some((global, former)) = former {
            let mut named = |outside| reference(&mut recorder, ctx, starts, ends, outside);
            let global = named(Outside::Global(*global))?;
            made.former = Some((global, SchemeOut::of(former, &mut named)?));
        }
    }
    let mut whole_out = None;
    if let Some(whole) = &pending.whole {
        let mut globals = Vec::with_capacity(whole.globals.len());
        for (at, (global, (ty, body, cell))) in whole.globals.iter().zip(&held_out).enumerate() {
            let shapes = match held_shapes.get(at).cloned().flatten() {
                Some(((ty, ty_named), (body, body_named))) => {
                    let mut refs = |named: &[Entity]| -> Option<Vec<Ref>> {
                        named
                            .iter()
                            .map(|entity| {
                                reference(&mut recorder, ctx, starts, ends, outside_of(*entity)?)
                            })
                            .collect()
                    };
                    match (refs(&ty_named), refs(&body_named)) {
                        (Some(ty_refs), Some(body_refs)) => {
                            Some(((ty, ty_refs), (body, body_refs)))
                        }
                        _ => None,
                    }
                }
                None => None,
            };
            let cell = match (global.cell, cell) {
                (Some(found), Some((ty, value))) => Some((
                    *ty,
                    *value,
                    reference(
                        &mut recorder,
                        ctx,
                        starts,
                        ends,
                        Outside::Global(found.access),
                    )?,
                )),
                _ => None,
            };
            let device = match global.device {
                Some(device) => Some(reference(
                    &mut recorder,
                    ctx,
                    starts,
                    ends,
                    Outside::Global(device),
                )?),
                None => None,
            };
            let scheme = match &global.marks.scheme {
                Some(scheme) => {
                    let mut named = |outside| reference(&mut recorder, ctx, starts, ends, outside);
                    Some(SchemeOut::of(scheme, &mut named)?)
                }
                None => None,
            };
            globals.push(GlobalOut {
                name: ctx.text_of(global.decl.name),
                ty: *ty,
                body: *body,
                unfold: global.decl.unfold,
                kind: global.decl.kind,
                of_item: global.of_item,
                marks: MarksOut {
                    ghost: global.marks.ghost,
                    runs_in_checker: global.marks.runs_in_checker,
                    variadic: global.marks.variadic,
                    c_symbol: global.marks.c_symbol.map(|name| ctx.text_of(name)),
                    action: global.marks.action,
                    lemma: global.marks.lemma,
                    compile: global.marks.compile,
                    objective: global.marks.objective,
                    scheme,
                },
                cell,
                device,
                shapes,
            });
        }
        let mut knowns = Vec::with_capacity(whole.knowns.len());
        for (known, found) in &whole.knowns {
            let outside = match found {
                Found::Global(id) => Outside::Global(*id),
                Found::Type(id) => Outside::TypeCon(*id),
                Found::Ctor(id) => Outside::Ctor(*id),
            };
            knowns.push((
                *known as u32,
                reference(&mut recorder, ctx, starts, ends, outside)?,
            ));
        }
        whole_out = Some(Whole {
            globals,
            knowns,
            absent: whole.absent,
            seen: seen_out,
            defined: whole.defined,
        });
    }
    let Some((reads, bound)) = recorder.finish_bound() else {
        if let Some(state) = ctx.cache_mut() {
            state.refuse("a thing it read cannot be found again");
        }
        return None;
    };
    // What the passes found of each type former the statement made, when
    // they passed each alone with what they read noted; else none.
    let type_passes = {
        let state = ctx.cache()?;
        let signature = ctx.cx().signature();
        let made: Option<Vec<TypePasses>> = (pending.type_cons.0..pending.type_cons.1)
            .map(|at| {
                let id = TypeConId::new(at);
                let passed = state.type_passed.get(&id)?;
                let decl = signature.type_con(id)?;
                Some(TypePasses {
                    per_part: passed.per_part,
                    reads: lus_image::Bytes(reads_image(&passed.reads)),
                    formers: passed.formers.clone(),
                    ctors: passed.ctors.clone(),
                    positive: info.positive_params.get(at as usize)?.clone(),
                    code_only: decl
                        .ctors
                        .iter()
                        .map(|ctor| {
                            info.code_only
                                .get(ctor.index() as usize)
                                .cloned()
                                .unwrap_or_default()
                        })
                        .collect(),
                })
            })
            .collect();
        made.unwrap_or_default()
    };
    let mut image = Writer::new();
    piece.put(&mut image);
    let entry = Entry {
        piece: lus_image::Bytes(image.finish().ok()?),
        outside,
        body: body_at,
        ty: ty_at,
        levels: pending.levels.1 - pending.levels.0,
        edges,
        notes,
        passes,
        types,
        ctors,
        whole: whole_out,
        type_passes,
    };
    let mut writer = Writer::new();
    entry.put(&mut writer);
    let held = writer.finish().ok()?;
    let kept = Kept {
        reads,
        expected: pending.expected,
        fuels: pending.fuels,
        whole: entry.whole.is_some(),
        entry: lus_cache::row_sum(&held),
    };
    Some((kept, held, bound))
}

// ---- the passes ------------------------------------------------------------------

/// The reads of the passes over a group, noted while it lives: dropped,
/// as by passes that stop before their end, it closes its read run.
pub(crate) struct PassesReads(ReadRun);

/// The reads of the passes over `group` noted from here, when each member's
/// statement keeps an entry; then [`passes_end`] takes them.
pub(crate) fn passes_begin(ctx: &Ctx<'_, '_>, group: &[GlobalId]) -> Option<PassesReads> {
    let state = ctx.cache()?;
    let kept = group.iter().all(|global| {
        state
            .finished
            .iter()
            .any(|(_, pending)| pending.global == *global)
    });
    kept.then(|| PassesReads(ReadRun::start()))
}

/// Ends the passes over the group `group`, begun with its reads noted: what
/// they read is kept for the entry of each member when they found nothing
/// wrong. What the passes read of the members is theirs: the members are
/// passed together, and nothing else is.
pub(crate) fn passes_end(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    group: &[GlobalId],
    noted: PassesReads,
    clean: bool,
) {
    let reads = noted.0.finish();
    if !clean {
        return;
    }
    let Some(state) = ctx.cache() else {
        return;
    };
    let own = |entity: Entity| matches!(entity, Entity::Global(id) if group.contains(&id));
    let seeds = passes_seeds(ctx, group);
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
        sent: None,
    };
    let mut recorder = Recorder::new(&mut run, &seeds, &own);
    record_reads(&mut recorder, reads, group);
    let Some(reads) = recorder.finish() else {
        return;
    };
    if let Some(state) = ctx.cache_mut() {
        let per_part = state.per_part;
        for global in group {
            state.passed.insert(*global, reads.clone());
            state.passed_per_part.insert(*global, per_part);
        }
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

/// The first slots of what the passes over a group read: the module, then
/// the members, which the reads of others may name.
fn passes_seeds(ctx: &Ctx<'_, '_>, group: &[GlobalId]) -> Vec<Entity> {
    std::iter::once(Entity::Module(ctx.module()))
        .chain(group.iter().map(|global| Entity::Global(*global)))
        .collect()
}

/// Whether what the passes over the group `group`, whose bodies were taken
/// from entries, read holds now, when they would run.
pub(crate) fn passes_hold(
    ctx: &Ctx<'_, '_>,
    closed: &mut Table,
    taken: &Taken,
    group: &[GlobalId],
) -> bool {
    let Some(state) = ctx.cache() else {
        return false;
    };
    if taken.per_part != state.per_part {
        return false;
    }
    let mut reader = Reader::new(&taken.reads.0);
    let Ok(reads) = Reads::get(&mut reader) else {
        return false;
    };
    let seeds = passes_seeds(ctx, group);
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
        sent: None,
    };
    reader.left() == 0 && slots::check(&reads, &seeds, &mut run).is_some()
}

/// What the passes found of each type former an entry taken made, the first
/// of them at `first`, to write in place of passing them.
fn take_type_passes(ctx: &mut Ctx<'_, '_>, entry: &Entry, first: u32) {
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    for (at, passes) in entry.type_passes.iter().enumerate() {
        let id = TypeConId::new(first.saturating_add(count_of(at)));
        state.taken_type_passes.insert(id, passes.clone());
    }
}

/// The first slots of what the passes over a type former read: its module,
/// then the type former.
fn type_passes_seeds(ctx: &Ctx<'_, '_>, id: TypeConId) -> Vec<Entity> {
    vec![Entity::Module(ctx.module()), Entity::TypeCon(id)]
}

/// The reads of the passes over the type former `id`, passed alone, noted
/// from here, when its statement keeps an entry; then [`type_passes_end`]
/// takes them.
pub(crate) fn type_passes_begin(ctx: &Ctx<'_, '_>, id: TypeConId) -> Option<PassesReads> {
    let state = ctx.cache()?;
    let kept = state
        .finished
        .iter()
        .any(|(_, pending)| (pending.type_cons.0..pending.type_cons.1).contains(&id.index()));
    kept.then(|| PassesReads(ReadRun::start()))
}

/// Ends the passes over the type former `id`, begun with its reads noted:
/// what they read, and what the tables of the passes said of each other
/// type former and constructor they read, is kept for the entry of its
/// statement when they found nothing wrong.
pub(crate) fn type_passes_end(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    info: &lus_term::check::CheckInfo,
    id: TypeConId,
    noted: PassesReads,
    clean: bool,
) {
    let reads = noted.0.finish();
    if !clean {
        return;
    }
    let Some(state) = ctx.cache() else {
        return;
    };
    let own = |entity: Entity| entity == Entity::TypeCon(id);
    let seeds = type_passes_seeds(ctx, id);
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
        sent: None,
    };
    let mut recorder = Recorder::new(&mut run, &seeds, &own);
    let read_formers: Vec<TypeConId> = reads
        .iter()
        .filter_map(|read| match read {
            Read::TypeCon(other) if *other != id => Some(*other),
            _ => None,
        })
        .collect();
    // Its own constructors are what the passes fill, as the type former's
    // own positive parameters are.
    let own_ctors: Vec<CtorId> = ctx
        .cx()
        .signature()
        .type_con(id)
        .map(|decl| decl.ctors.clone())
        .unwrap_or_default();
    let read_ctors: Vec<CtorId> = reads
        .iter()
        .filter_map(|read| match read {
            Read::Ctor(ctor) if !own_ctors.contains(ctor) => Some(*ctor),
            _ => None,
        })
        .collect();
    record_reads(&mut recorder, reads, &[]);
    let Some((reads, bound)) = recorder.finish_bound() else {
        return;
    };
    let slot_of = |entity: Entity| {
        bound
            .iter()
            .position(|bound| *bound == entity)
            .map(count_of)
    };
    let mut formers = Vec::with_capacity(read_formers.len());
    for other in read_formers {
        let Some(slot) = slot_of(Entity::TypeCon(other)) else {
            return;
        };
        let flags = info
            .positive_params
            .get(other.index() as usize)
            .cloned()
            .unwrap_or_default();
        formers.push((slot, flags));
    }
    let mut ctors = Vec::with_capacity(read_ctors.len());
    for ctor in read_ctors {
        let Some(slot) = slot_of(Entity::Ctor(ctor)) else {
            return;
        };
        let fields = info
            .code_only
            .get(ctor.index() as usize)
            .cloned()
            .unwrap_or_default();
        ctors.push((slot, fields));
    }
    if let Some(state) = ctx.cache_mut() {
        let per_part = state.per_part;
        state.type_passed.insert(
            id,
            TypePassed {
                per_part,
                reads,
                formers,
                ctors,
            },
        );
    }
}

/// What the passes found of the type former `id`, taken from an entry, when
/// what they read reads the same now and the tables of the passes say now
/// of every other type former and constructor they read what they said
/// then: it is written into `info` in place of passing it again. What was
/// kept of it stays until it is taken, so a later try may take it once the
/// tables say what they said.
pub(crate) fn take_passed_type(
    ctx: &mut Ctx<'_, '_>,
    closed: &mut Table,
    info: &mut lus_term::check::CheckInfo,
    id: TypeConId,
) -> bool {
    let Some(taken) = ctx
        .cache()
        .and_then(|state| state.taken_type_passes.get(&id))
        .cloned()
    else {
        return false;
    };
    let Some(state) = ctx.cache() else {
        return false;
    };
    if taken.per_part != state.per_part {
        return false;
    }
    let mut reader = Reader::new(&taken.reads.0);
    let Ok(reads) = Reads::get(&mut reader) else {
        return false;
    };
    if reader.left() != 0 {
        return false;
    }
    let seeds = type_passes_seeds(ctx, id);
    let mut run = Run {
        ctx,
        closed: Some(closed),
        state,
        info: None,
        sent: None,
    };
    let Some(binding) = slots::check(&reads, &seeds, &mut run) else {
        return false;
    };
    let formers_hold = taken.formers.iter().all(|(slot, flags)| {
        matches!(binding.get(*slot), Some(Entity::TypeCon(other))
            if info.positive_params.get(other.index() as usize).map_or(flags.is_empty(), |now| now == flags))
    });
    let ctors_hold = taken.ctors.iter().all(|(slot, fields)| {
        matches!(binding.get(*slot), Some(Entity::Ctor(ctor))
            if info.code_only.get(ctor.index() as usize).map_or(fields.is_empty(), |now| now == fields))
    });
    let Some(decl) = ctx.cx().signature().type_con(id) else {
        return false;
    };
    if !formers_hold || !ctors_hold || decl.ctors.len() != taken.code_only.len() {
        return false;
    }
    let ctors = decl.ctors.clone();
    let place = id.index() as usize;
    if info.positive_params.len() <= place {
        info.positive_params
            .resize(place.saturating_add(1), Vec::new());
    }
    if let Some(slot) = info.positive_params.get_mut(place) {
        *slot = taken.positive;
    }
    for (ctor, fields) in ctors.iter().zip(taken.code_only) {
        let at = ctor.index() as usize;
        if info.code_only.len() <= at {
            info.code_only.resize(at.saturating_add(1), Vec::new());
        }
        if let Some(slot) = info.code_only.get_mut(at) {
            *slot = fields;
        }
    }
    if let Some(state) = ctx.cache_mut() {
        state.taken_type_passes.remove(&id);
        state.passes_skipped += 1;
    }
    true
}

/// The image of `reads`, as [`Reads::get`] reads it back.
fn reads_image(reads: &Reads) -> Vec<u8> {
    let mut writer = Writer::new();
    reads.put(&mut writer);
    writer.finish().unwrap_or_default()
}

/// Writes what the passes found of a body taken from an entry, as the passes
/// would. False, with nothing written, when the global is not of this run:
/// the passes then run.
pub(crate) fn apply_passes(
    ctx: &mut Ctx<'_, '_>,
    info: &mut lus_term::check::CheckInfo,
    global: GlobalId,
    taken: &Taken,
) -> bool {
    // An action is marked first: it is the one write that can fail.
    if taken.action && ctx.cx_mut().signature_mut().set_action(global).is_err() {
        return false;
    }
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
        lus_term::check::Kind::Runs,
    );
    put(
        &mut info.may_not_end,
        global.index(),
        taken.may_not_end,
        false,
    );
    put(
        &mut info.holds_endless,
        global.index(),
        taken.holds_endless,
        0,
    );
    *info.of_global_mut(global) = taken.certificates.clone();
    put(
        &mut info.held,
        global.index(),
        taken
            .held
            .iter()
            .map(|(binders, matched)| lus_term::check::Held {
                binders: binders.clone(),
                origin: lus_term::ids::Origin::CHECKER,
                matched: *matched,
            })
            .collect(),
        Vec::new(),
    );
    for (id, mark) in &taken.lets {
        put(
            &mut info.let_marks,
            id.index(),
            *mark,
            lus_term::ids::Mark::Erased,
        );
    }
    for (id, marks) in &taken.loops {
        put(&mut info.loop_marks, id.index(), marks.clone(), Vec::new());
    }
    for (id, given) in &taken.fixes {
        *info.of_fix_mut(*id) = given.clone();
    }
    true
}

/// Says what the run took and wrote, when `LUS_CACHE_SAY` asks.
pub(crate) fn report(run: &Elaboration<'_, '_>) {
    let Some(state) = run.ctx().cache() else {
        return;
    };
    if !state.cache.say {
        return;
    }
    eprintln!(
        "lus: cache: {} bodies taken ({} statements whole, {} by the records of modules, {} kept whole) ({} with their passes), {} elaborated, {} written, refused {:?}; read {:?}, checked {:?}, taken in {:?}, written in {:?}; statements taken {:?}, others {:?}",
        state.taken,
        state.taken_whole,
        state.by_record,
        state.kept_whole,
        state.passes_skipped,
        state.elaborated,
        state.written,
        state.refused,
        state.timing.read,
        state.timing.checked,
        state.timing.taken,
        state.timing.written,
        state.timing.statements_taken,
        state.timing.statements_elaborated
    );
}

// ---- verdicts of the kernel ------------------------------------------------------

/// A verdict of the kernel as the store keeps it, under the key of each of
/// its globals: the keys of all of them in order, what their check read in
/// slots, the first slots being the globals, and the sum that names the
/// kernel's own bytes, with ids numbered by those slots, in
/// [`lus_cache::Table::Entry`] under the key of the first global.
#[derive(Clone, Debug)]
struct KeptVerdict {
    members: Vec<Hash>,
    reads: Reads,
    payload: [u8; 16],
}

lus_image::image_struct!(KeptVerdict {
    members,
    reads,
    payload
});

/// The key of a global for a verdict, which covers what the global is: the
/// key of the statement that made it, its place among the globals that
/// statement made and the sum of the statement's entry, which holds its
/// type, its body and what the passes found of it; and what the tables of
/// the passes say of it. A global of a statement with no entry is keyed by
/// the shapes of its type and of its body. The verdict's record holds the
/// reads of all else.
fn verdict_key(
    ctx: &Ctx<'_, '_>,
    info: &lus_term::check::CheckInfo,
    global: GlobalId,
) -> Option<Hash> {
    let state = ctx.cache()?;
    if let Some(&(stmt, local)) = state.owners[Kind::Global as usize].get(global.index() as usize)
        && let Some((key, sum)) = state.entry_sums.get(&stmt)
    {
        let mut hasher = Hasher::new("luminus cache 1 verdict of an entry");
        hasher
            .hash(key)
            .u32(local)
            .bytes(sum)
            .hash(&info.global_hash(global));
        return Some(hasher.finish_hash());
    }
    let mut answers = Run {
        ctx,
        closed: None,
        state,
        info: None,
        sent: None,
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

impl lus_term::ids::Relocate for IntoRun {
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
    fn telescope(&mut self, _: lus_term::ids::TelescopeId) -> Option<lus_term::ids::TelescopeId> {
        None
    }
    fn let_id(&mut self, _: lus_term::ids::LetId) -> Option<lus_term::ids::LetId> {
        None
    }
    fn match_id(&mut self, _: lus_term::ids::MatchId) -> Option<lus_term::ids::MatchId> {
        None
    }
    fn fix(&mut self, _: lus_term::ids::FixId) -> Option<lus_term::ids::FixId> {
        None
    }
    fn decided(&mut self, _: lus_term::ids::DecidedId) -> Option<lus_term::ids::DecidedId> {
        None
    }
}

/// Moves the ids of this run into the slots of a record being written.
struct IntoSlots<'r, 'a>(&'r mut Recorder<'a>);

impl IntoSlots<'_, '_> {
    fn slot(&mut self, entity: Entity) -> Option<u32> {
        self.0.reach(entity)
    }
}

impl lus_term::ids::Relocate for IntoSlots<'_, '_> {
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
    fn telescope(&mut self, _: lus_term::ids::TelescopeId) -> Option<lus_term::ids::TelescopeId> {
        None
    }
    fn let_id(&mut self, _: lus_term::ids::LetId) -> Option<lus_term::ids::LetId> {
        None
    }
    fn match_id(&mut self, _: lus_term::ids::MatchId) -> Option<lus_term::ids::MatchId> {
        None
    }
    fn fix(&mut self, _: lus_term::ids::FixId) -> Option<lus_term::ids::FixId> {
        None
    }
    fn decided(&mut self, _: lus_term::ids::DecidedId) -> Option<lus_term::ids::DecidedId> {
        None
    }
}

/// The verdicts kept for `globals`, among those of this run, whose reads
/// read the same now, each once.
pub(crate) fn verdict_offers(
    run: &mut Elaboration<'_, '_>,
    globals: &[GlobalId],
    at: crate::verdicts::At,
) -> Vec<crate::verdicts::Offer> {
    let range = match (globals.first(), globals.last()) {
        (Some(first), Some(last)) => (first.index(), last.index() + 1),
        _ => return Vec::new(),
    };
    // The kernel reads the tables as they are now; a verdict it accepts is
    // kept with what they held then.
    let sent = values::Sent::now(run.ctx(), range);
    if let Some(state) = run.ctx_mut().cache_mut() {
        state.sent.push(sent);
    }
    // A module whose sources and those of every module before it are as
    // an earlier run had them gets the verdicts it got then.
    let piece = match at {
        crate::verdicts::At::Sent => run
            .ctx()
            .cache()
            .and_then(|state| module_verdicts_key(state, run.ctx().module())),
        crate::verdicts::At::End => run
            .ctx()
            .cache()
            .and_then(|state| end_key(state, globals.len())),
    };
    let Some(cache) = run.ctx().cache().map(|state| state.cache.clone()) else {
        return Vec::new();
    };
    let record = match (piece, run.ctx_mut().cache_mut()) {
        (Some(key), Some(state)) => verdicts_record(state, &key),
        _ => None,
    };
    let (mut offers, mut recorded) = match &record {
        Some(record) => recorded_offers(&cache, record, range),
        None => (Vec::new(), Vec::new()),
    };
    let covered: BTreeSet<GlobalId> = recorded
        .iter()
        .flat_map(|verdict| verdict.members.iter().map(|at| GlobalId::new(*at)))
        .collect();
    if globals.iter().all(|global| covered.contains(global)) {
        if let Some(state) = run.ctx_mut().cache_mut() {
            // Under `verify` the kernel checks every global, and what it
            // finds is compared with what it would have been offered.
            if cache.verify {
                state.would_offers.extend(recorded.iter().cloned());
            }
            if let Some(key) = piece {
                state.pieces.push(PieceMade {
                    key,
                    globals: range,
                    verdicts: recorded,
                    as_recorded: true,
                });
            }
        }
        return if cache.verify { Vec::new() } else { offers };
    }
    // A global the record has no verdict for is offered one whose reads
    // hold.
    let info = run.check_info().clone();
    let ctx = run.ctx();
    let Some(state) = ctx.cache() else {
        return Vec::new();
    };
    let keys: Vec<(GlobalId, Hash)> = globals
        .iter()
        .filter(|global| !covered.contains(global))
        .filter_map(|global| Some((*global, verdict_key(ctx, &info, *global)?)))
        .collect();
    let mut by_key: BTreeMap<Hash, Vec<GlobalId>> = BTreeMap::new();
    for (global, key) in &keys {
        by_key.entry(*key).or_default().push(*global);
    }
    // The rows of the globals, asked a batch of keys at a time: a batch's
    // rows are held only while its globals are offered.
    let mut offered = covered;
    let mut held: Vec<Holding> = Vec::new();
    let batches = keys.chunks(lus_cache::AT_ONCE).flat_map(|batch| {
        let asked: Vec<Hash> = batch.iter().map(|(_, key)| *key).collect();
        let found = state.cache.store.rows_of(lus_cache::Table::Verdict, &asked);
        batch.iter().zip(found)
    });
    for ((global, key), rows) in batches {
        if offered.contains(global) {
            continue;
        }
        for row in rows {
            let Some(kept) = read_row::<KeptVerdict>(&row.bytes) else {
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
                sent: None,
            };
            let Some(binding) = slots::check(&kept.reads, &seeds, &mut answers) else {
                if debugs(ctx) {
                    let why = slots::first_broken(&kept.reads, &seeds, &mut answers);
                    eprintln!("cache: verdict of {global:?}: {}", why.unwrap_or_default());
                }
                continue;
            };
            let bound: Vec<Option<Entity>> = (0..kept.reads.slots)
                .map(|slot| binding.get(slot))
                .collect();
            let Some(first) = kept.members.first() else {
                continue;
            };
            state.cache.store.used(&[row.id]);
            offered.extend(members.iter().copied());
            held.push(Holding {
                members,
                bound,
                named: (*first, kept.payload),
            });
            break;
        }
    }
    // The kernel's bytes of the verdicts that hold, asked at once.
    for batch in held.chunks(lus_cache::AT_ONCE) {
        let named: Vec<(Hash, [u8; 16])> = batch.iter().map(|holding| holding.named).collect();
        let found = state
            .cache
            .store
            .rows_named(lus_cache::Table::Entry, &named);
        for (holding, row) in batch.iter().zip(found) {
            let Some(row) = row else {
                continue;
            };
            state.cache.store.used(&[row.id]);
            let (key, sum) = holding.named;
            recorded.push(VerdictKept {
                members: holding
                    .members
                    .iter()
                    .map(|member| member.index())
                    .collect(),
                key,
                sum,
                binding: lus_image::Words(slots::Binding::words(&holding.bound)),
            });
            offers.push(crate::verdicts::Offer {
                globals: holding.members.clone(),
                payload: row.bytes,
                relocate: Box::new(IntoRun(holding.bound.clone())),
            });
        }
    }
    if let Some(state) = run.ctx_mut().cache_mut() {
        if cache.verify {
            state.would_offers.extend(recorded.iter().cloned());
        }
        if let Some(key) = piece {
            state.pieces.push(PieceMade {
                key,
                globals: range,
                verdicts: recorded,
                as_recorded: false,
            });
        }
    }
    if cache.verify { Vec::new() } else { offers }
}

/// How what the kernel accepted differs from a verdict it would have been
/// offered, when it does. A verdict none of whose globals the kernel
/// accepted is not said: the kernel stopped before them, or refused one,
/// which the run says.
fn verdict_difference(would: &VerdictKept, accepted: &[VerdictKept]) -> Option<&'static str> {
    let Some(made) = accepted.iter().find(|made| made.members == would.members) else {
        let any = would
            .members
            .iter()
            .any(|member| accepted.iter().any(|made| made.members.contains(member)));
        return any.then_some("accepts its globals in other groups");
    };
    if made.sum != would.sum {
        return Some("finds another verdict");
    }
    let (Some(was), Some(now)) = (
        slots::Binding::of_words(&would.binding.0),
        slots::Binding::of_words(&made.binding.0),
    ) else {
        return Some("finds a verdict that names other things");
    };
    let same = was.len() == now.len()
        && was
            .iter()
            .zip(&now)
            .all(|(was, now)| was.is_none() || was == now);
    (!same).then_some("finds a verdict that names other things")
}

/// Whether the verdict `would` offered and the one the kernel accepted for
/// the same globals say the same of this run, once each is read through
/// what its slots stood for: two runs may number those slots otherwise.
fn same_verdict(
    cache: &Cache,
    would: &VerdictKept,
    accepted: &[VerdictKept],
    accepted_bytes: &[Vec<u8>],
) -> bool {
    let Some(same) = cache.same_verdicts.get() else {
        return false;
    };
    let Some(at) = accepted
        .iter()
        .position(|made| made.members == would.members)
    else {
        return false;
    };
    let (Some(made), Some(payload)) = (accepted.get(at), accepted_bytes.get(at)) else {
        return false;
    };
    let offered = cache
        .store
        .rows_named(lus_cache::Table::Entry, &[(would.key, would.sum)]);
    let Some(Some(offered)) = offered.into_iter().next() else {
        return false;
    };
    let (Some(was), Some(now)) = (
        slots::Binding::of_words(&would.binding.0),
        slots::Binding::of_words(&made.binding.0),
    ) else {
        return false;
    };
    same(
        &offered.bytes,
        &mut IntoRun(was),
        payload,
        &mut IntoRun(now),
    )
}

/// A verdict whose reads hold, before the kernel's bytes of it are read:
/// its globals, what each slot of its reads stood for, and the key and sum
/// of the row of those bytes.
struct Holding {
    members: Vec<GlobalId>,
    bound: Vec<Option<Entity>>,
    named: (Hash, [u8; 16]),
}

/// Keeps what the kernel found, for a later run.
pub(crate) fn keep_verdicts(run: &mut Elaboration<'_, '_>, found: Vec<crate::verdicts::Found>) {
    let info = run.check_info().clone();
    let ctx = run.ctx();
    let Some(state) = ctx.cache() else {
        return;
    };
    let mut rows = Vec::new();
    let mut payloads = Vec::new();
    let mut accepted: Vec<VerdictKept> = Vec::new();
    // The bytes of each verdict accepted, beside it: two globals of one key
    // keep two verdicts under it.
    let mut accepted_bytes: Vec<Vec<u8>> = Vec::new();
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
        // The module of the verdict, as it went to the kernel: the latest,
        // for a run made again from an earlier statement.
        let first = verdict
            .globals
            .first()
            .map_or(u32::MAX, |global| global.index());
        let sent = state
            .sent
            .iter()
            .rev()
            .find(|sent| (sent.globals.0..sent.globals.1).contains(&first));
        let mut answers = Run {
            ctx,
            closed: None,
            state,
            info: Some(&info),
            sent,
        };
        let mut recorder = Recorder::new(&mut answers, &seeds, &own);
        // The kernel's reads of the members are what the key holds.
        let reads: Vec<Read> = verdict
            .reads
            .iter()
            .filter(|read| match read {
                Read::Decl(id) | Read::Body(id) | Read::HasBody(id) | Read::Derived(_, id) => {
                    !members.contains(id)
                }
                _ => true,
            })
            .collect();
        record_reads(&mut recorder, reads, &[]);
        let payload = (verdict.payload)(&mut IntoSlots(&mut recorder));
        let (Some(payload), Some((reads, bound))) = (payload, recorder.finish_bound()) else {
            continue;
        };
        let Some(first) = keys.first().copied() else {
            continue;
        };
        let kept = KeptVerdict {
            members: keys.clone(),
            reads,
            payload: lus_cache::row_sum(&payload),
        };
        if let Some(bytes) = row_bytes(&kept) {
            let bound: Vec<Option<Entity>> = bound.into_iter().map(Some).collect();
            accepted.push(VerdictKept {
                members: verdict
                    .globals
                    .iter()
                    .map(|global| global.index())
                    .collect(),
                key: first,
                sum: kept.payload,
                binding: lus_image::Words(slots::Binding::words(&bound)),
            });
            accepted_bytes.push(payload.clone());
            for key in keys {
                rows.push((key, bytes.clone()));
            }
            payloads.push((first, payload));
        }
    }
    // What the kernel accepted joins what the piece it was offered with
    // was offered, the last one holding it: the record of the run's end
    // holds every global.
    let mut pieces = Vec::new();
    if let Some(state) = run.ctx_mut().cache_mut() {
        for would in std::mem::take(&mut state.would_offers) {
            let Some(why) = verdict_difference(&would, &accepted) else {
                continue;
            };
            if same_verdict(&state.cache, &would, &accepted, &accepted_bytes) {
                continue;
            }
            state.cache.differ(format!(
                "the verdict of the globals {:?} would be taken, and the kernel {why}",
                would.members
            ));
        }
        for verdict in accepted {
            let first = verdict.members.first().copied().unwrap_or(u32::MAX);
            let piece = state
                .pieces
                .iter_mut()
                .rev()
                .find(|piece| (piece.globals.0..piece.globals.1).contains(&first));
            if let Some(piece) = piece {
                piece.verdicts.push(verdict);
                piece.as_recorded = false;
            }
        }
        // The pieces of one module share its record, which is written
        // when one of them has something new.
        let mut by_key: BTreeMap<Hash, (bool, Vec<VerdictKept>)> = BTreeMap::new();
        for piece in std::mem::take(&mut state.pieces) {
            let entry = by_key.entry(piece.key).or_insert((true, Vec::new()));
            entry.0 &= piece.as_recorded;
            entry.1.extend(piece.verdicts);
        }
        for (key, (as_recorded, verdicts)) in by_key {
            if as_recorded {
                continue;
            }
            // A global offered a verdict and then checked again keeps what
            // the kernel found last, and no other verdict.
            let mut seen: BTreeSet<u32> = BTreeSet::new();
            let mut kept: Vec<VerdictKept> = verdicts
                .into_iter()
                .rev()
                .filter(|verdict| {
                    let fresh = verdict.members.iter().all(|at| !seen.contains(at));
                    seen.extend(verdict.members.iter().copied());
                    fresh
                })
                .collect();
            kept.reverse();
            let record = PieceRecord { verdicts: kept };
            if let Some(bytes) = row_bytes(&record) {
                pieces.push((key, bytes));
            }
        }
    }
    let Some(cache) = run.ctx().cache().map(|state| state.cache.clone()) else {
        return;
    };
    {
        let mut write = cache.store.write();
        for (key, bytes) in &rows {
            write.row(lus_cache::Table::Verdict, key, bytes);
        }
        for (key, bytes) in &payloads {
            write.row(lus_cache::Table::Entry, key, bytes);
        }
        for (key, bytes) in &pieces {
            write.row(lus_cache::Table::Module, key, bytes);
        }
        write.commit();
    }
}

/// The orders an earlier run found for the cycle of forward declarations of
/// `members`, the items of a cycle the text has: one for each member, empty
/// for one no order holds (`lang.md` 2.14). A hint: the run that gives the
/// fuel checks it. The cache keeps none yet, so there is none.
pub(crate) fn cycle_orders(_ctx: &mut Ctx<'_, '_>, _members: &[ItemRef]) -> Option<Vec<Vec<u32>>> {
    None
}

/// Keeps the orders a run found for the cycle of forward declarations of
/// `members`, as [`cycle_orders`] gives them back. The cache keeps none
/// yet.
pub(crate) fn keep_cycle_orders(
    _ctx: &mut Ctx<'_, '_>,
    _members: &[ItemRef],
    _orders: &[Vec<u32>],
) {
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_read_run_dropped_closes_the_runs_left_open_inside_it() {
        read_set::clear();
        let whole = ReadRun::start();
        let body = ReadRun::start();
        // A part that failed left its own run open.
        read_set::start();
        drop(body);
        assert_eq!(read_set::depth(), 1);
        // A second attempt opens its body inside the whole again.
        let again = ReadRun::start();
        assert_eq!(read_set::depth(), 2);
        read_set::note(|| Read::Builtin(0));
        // Every run reads the names of the table of builtins.
        let read = vec![Read::Table(read_set::Table::Names), Read::Builtin(0)];
        assert_eq!(again.finish(), read);
        assert_eq!(whole.finish(), read);
        assert_eq!(read_set::depth(), 0);
    }
}
