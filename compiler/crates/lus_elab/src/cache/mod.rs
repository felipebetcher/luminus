//! The cache of checking in the elaborator (`docs/compiler.md` 3.10).
//!
//! A block, a top-level statement until the levels design's blocks, is
//! taken from a record found under its key (`block`): its statement key and
//! the identities (`known`) of what its names reach and of the tables of the
//! signature. The record is the entry of the statement whole: its terms as
//! a portable piece (`lus_term::store::portable`), the levels it made with
//! their constraints, its type formers, constructors and globals with what
//! the signature says of each. A term an entry keeps names a thing outside
//! the statement by a slot, which the record names by its identity, a thing
//! the statement made by its place among what the statement made, and a name
//! by its text. A place of a term is a span of tokens of the statement.
//!
//! The kernel's verdicts are kept by the identity the kernel reads
//! (`verdict`), and decided goals by their goal (`holes`).

mod block;
mod entity;
mod holes;
mod key;
pub(crate) mod known;

pub(crate) mod verdict;

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

use lus_image::hash::{Hash, Hasher};
use lus_image::{Image, Reader, Writer};
use lus_syntax::ast::StmtId;
use lus_term::ids::{CtorId, GlobalId, LevelId, Origin, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::read_set;
use lus_term::store::portable::{Export, Outside, PieceImage};

use self::entity::{Binding, Entity};
use self::key::Tokens;
use crate::ctx::{Ctx, SourceExpr};
use crate::items::ItemRef;
use crate::session::ModuleId;
use crate::top::Elaboration;

/// The version of the bytes of what the cache keeps. It is part of the
/// identity of the compiler, which names the store, so no row repeats it.
const VERSION: u32 = 28;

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
            debug: lus_term::debug_on!("LUS_CACHE_DEBUG"),
            differences: RefCell::new(Vec::new()),
        }))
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
    entry: Entry,
    binding: Binding,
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
        }
        refs.extend(whole.knowns.iter_mut().map(|(_, reference)| reference));
    }
    refs
}

/// The entry with each slot it names replaced by what the slot stands for
/// under `binding`: two entries whose reads number their slots apart then
/// compare alike when they name the same things.
fn bound_entry(entry: &Entry, binding: &Binding) -> Entry {
    let mut entry = entry.clone();
    for reference in entry_refs(&mut entry) {
        if let Ref::Slot(slot) = reference {
            *reference = Ref::Name(format!("{:?}", binding.get(*slot)));
        }
    }
    entry
}

/// How what a statement made differs from what a run would have taken for
/// it, when it does: the entry the statement made is `held`, with its fuels,
/// and its slots stand for `bound`.
fn difference(would: &Would, fuels: &[i64], held: &[u8], bound: &[Entity]) -> Option<String> {
    if would.fuels != fuels {
        return Some("is made with other fuels".to_string());
    }
    let Some(made) = open_entry(held) else {
        return Some("keeps an entry that cannot be read".to_string());
    };
    fn same<T: Image>(one: &T, other: &T) -> bool {
        image_of(one) == image_of(other)
    }
    let was = bound_entry(&would.entry, &would.binding);
    let made = bound_entry(
        &made,
        &Binding::known(bound.iter().copied().map(Some).collect()),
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
                && edge_set(&was.edges) == edge_set(&made.edges)
                && same(&was.notes.marks, &made.notes.marks)
                && same(&was.notes.inners, &made.notes.inners)
                && link_set(&was.notes.links) == link_set(&made.notes.links),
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

/// The links of an entry as a set: a conversion a run made before is
/// remembered, and one that converts again links its marks again.
fn link_set(links: &[(Ref, Ref)]) -> Vec<Option<Vec<u8>>> {
    let mut found: Vec<Option<Vec<u8>>> = links.iter().map(image_of).collect();
    found.sort();
    found.dedup();
    found
}

/// The constraints of an entry as a set: a run may note one twice.
fn edge_set(edges: &[KeptEdge]) -> Vec<Option<Vec<u8>>> {
    let mut found: Vec<Option<Vec<u8>>> = edges.iter().map(image_of).collect();
    found.sort();
    found.dedup();
    found
}

/// The bytes of `value`.
fn image_of<T: Image>(value: &T) -> Option<Vec<u8>> {
    let mut writer = Writer::new();
    value.put(&mut writer);
    writer.finish().ok()
}

// ---- the store -------------------------------------------------------------

/// What the bytes of a row hold, when they hold one whole and nothing after.
fn read_row<T: Image>(bytes: &[u8]) -> Option<T> {
    let mut reader = Reader::new(bytes);
    let value = T::get(&mut reader).ok()?;
    (reader.left() == 0).then_some(value)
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
    types: Vec<TypeOut>,
    ctors: Vec<CtorOut>,
    /// What the statement left besides its terms.
    whole: Option<Whole>,
}

lus_image::image_struct!(Entry {
    piece,
    outside,
    body,
    ty,
    levels,
    edges,
    notes,
    types,
    ctors,
    whole
});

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

/// Whether every slot the terms of an entry name is bound.
fn terms_bound(entry: &Entry, binding: &Binding) -> bool {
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

/// A scheme of levels (`lus_term::level::LevelContext`) with its levels by
/// reference.
#[derive(Clone, Debug)]
pub(crate) struct SchemeOut {
    own: Vec<Ref>,
    edges: Vec<(Ref, Ref, u32)>,
    /// The variance of each of `own`, by place.
    variance: Vec<lus_term::level::Variance>,
    inner: Vec<Ref>,
    mark: Option<Ref>,
    within: Vec<(Ref, Ref, u32)>,
    aliases: Vec<(Vec<Ref>, Ref)>,
}

lus_image::image_struct!(SchemeOut {
    own,
    edges,
    variance,
    inner,
    mark,
    within,
    aliases
});

impl SchemeOut {
    /// Every reference it holds, to change.
    fn refs<'a>(&'a mut self, refs: &mut Vec<&'a mut Ref>) {
        refs.extend(self.own.iter_mut());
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
        binding: &Binding,
        starts: [u32; 4],
        limits: [u32; 4],
    ) -> Option<lus_term::level::LevelContext> {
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
        Some(lus_term::level::LevelContext {
            levels: levels(&self.own)?,
            edges: edges(&self.edges)?,
            variance: self.variance.clone(),
            inner: levels(&self.inner)?,
            mark: match &self.mark {
                Some(mark) => Some(level(mark)?),
                None => None,
            },
            within: edges(&self.within)?,
            aliases,
            block: None,
            held: Vec::new(),
        })
    }

    /// The scheme by reference, as `reference` names what it holds.
    fn of(
        scheme: &lus_term::level::LevelContext,
        reference: &mut dyn FnMut(Outside) -> Option<Ref>,
    ) -> Option<SchemeOut> {
        let own = level_refs(&scheme.levels, reference)?;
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
            variance: scheme.variance.clone(),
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
        binding: &Binding,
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
                    former: None,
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

lus_image::image_struct!(GlobalOut {
    name,
    ty,
    body,
    unfold,
    kind,
    of_item,
    marks,
    cell,
    device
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
    /// The traces of its pairs of constructors (`lang.md` 3.3). A pair's
    /// trace names no constructor, so it is kept as it is.
    tags: Vec<Vec<lus_term::term::Step>>,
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
    tags,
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

// ---- what the run knows of its statements ----------------------------------

/// The kinds of things a statement makes, in the order of the `starts` of a
/// piece.
#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Global = 0,
    TypeCon = 1,
    Ctor = 2,
    Level = 3,
}

/// The statement being elaborated.
struct Current {
    /// The module, the name of the item and the part of it the statement
    /// is: how an anchor finds what it made.
    name: String,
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
    /// The key of its block (`block`), when every name it writes reaches a
    /// thing with an identity.
    block_key: Option<Hash>,
}

/// The statement being elaborated, with what the run notes of it.
struct Statement {
    current: Current,
    /// Whether it is elaborated with the journal of the signature open, to
    /// be kept as the record of its block.
    noting: bool,
    /// Whether it was taken from the record of its block.
    taken_block: bool,
    /// Under `verify`, the record that would have been taken.
    would: Option<Would>,
    /// When it began.
    began: std::time::Instant,
}

/// A statement kept whole, by the ids of this run, read when it ended: its
/// record is written once the run ends, when the passes have attached what
/// they decide of it.
struct Pending {
    item: ItemRef,
    starts: [u32; 4],
    ends: [u32; 4],
    fuels: Vec<i64>,
    file: lus_diag::span::FileId,
    span: (u32, u32),
    tokens: Tokens,
    edges: Vec<(LevelId, LevelId, u32, Origin)>,
    notes: lus_core::level::Notes,
    whole: WholeHeld,
    /// Under `verify`, what the run would have taken for the statement.
    would: Option<Would>,
    /// The key of its block.
    block_key: Hash,
    /// The epoch of the identities as it ended, before its own things were
    /// given theirs: its record names what lies outside it as it was then.
    epoch: u64,
}

/// What a statement kept whole left beside its terms.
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
    decl: lus_term::signature::GlobalDecl,
    of_item: bool,
    marks: lus_term::signature::GlobalMarks,
    /// The level context `marks` names.
    context: Option<lus_term::level::LevelContext>,
    cell: Option<lus_term::signature::StaticCell>,
    device: Option<GlobalId>,
}

/// Where the time of the cache went in a run.
#[derive(Default)]
struct Timing {
    /// Looking records up.
    checked: std::time::Duration,
    /// Making blocks again from their records.
    taken: std::time::Duration,
    /// Writing what the run kept.
    written: std::time::Duration,
    /// The statements taken, from begin to end.
    statements_taken: std::time::Duration,
    /// The other statements, from begin to end.
    statements_elaborated: std::time::Duration,
    /// Giving blocks their identities.
    identified: std::time::Duration,
    /// Making the keys of blocks.
    keyed: std::time::Duration,
}

/// What the run knows of its blocks for the cache.
pub(crate) struct State {
    /// The cache the run was given.
    cache: Rc<Cache>,
    stmt: Option<Statement>,
    /// The statements kept whole, written when the run ends.
    finished: Vec<Pending>,
    elaborated: u32,
    timing: Timing,
    refused: BTreeMap<&'static str, u32>,
    /// The identities the kernel reads, and the verdicts kept by them.
    verdicts: verdict::Verdicts,
    /// The identities a block's elaboration reads of the blocks before it.
    elab: known::Known,
    /// How many blocks were taken from their records, and kept.
    blocks_taken: u32,
    blocks_kept: u32,
    /// How many decided goals were taken from their records, and kept.
    holes_taken: std::cell::Cell<u32>,
    holes_kept: std::cell::Cell<u32>,
    /// The levels of no block the goal keyed last names, in the order it
    /// first names them: a record names them by their place.
    hole_levels: RefCell<Vec<LevelId>>,
    /// The decided holes of the site of the goal keyed last, in the order
    /// its key first reads them: a record names them by their place.
    hole_decided: RefCell<Vec<lus_term::ids::DecidedId>>,
    /// The places in the source the goal keyed last and its site come from,
    /// in the order its key first reads them: a record names them by their
    /// place in this list.
    hole_origins: RefCell<Vec<lus_term::ids::Origin>>,
    /// Under `verify`, the record of the goal keyed last, which its
    /// decision is compared with, under its key.
    hole_would: RefCell<Option<(lus_image::hash::Hash, Vec<u8>)>>,
    /// The key of the goal last found with a record this run did not take:
    /// its decision keeps none over it. What a decision names in `Cx`
    /// depends on what the run made before it, so the record a run with no
    /// record made stands.
    hole_found: std::cell::Cell<Option<lus_image::hash::Hash>>,
    /// The keys of the goals of the statement decided so far, hashed in
    /// order, which the key of the next goal holds: a decision reads what
    /// the decisions before it in its definition kept of the scope
    /// (`crate::reads`), which a goal taken from its record keeps none of.
    /// `None` once a goal with no key was decided: no goal after it in the
    /// statement has a key.
    hole_chain: std::cell::Cell<Option<lus_image::hash::Hash>>,
}

impl State {
    /// The state of a run given `cache`.
    pub(crate) fn new(cache: Rc<Cache>) -> Option<Box<State>> {
        Some(Box::new(State {
            cache,
            stmt: None,
            finished: Vec::new(),
            elaborated: 0,
            timing: Timing::default(),
            refused: BTreeMap::new(),
            verdicts: verdict::Verdicts::default(),
            elab: known::Known::default(),
            blocks_taken: 0,
            blocks_kept: 0,
            holes_taken: std::cell::Cell::new(0),
            holes_kept: std::cell::Cell::new(0),
            hole_levels: RefCell::new(Vec::new()),
            hole_decided: RefCell::new(Vec::new()),
            hole_origins: RefCell::new(Vec::new()),
            hole_would: RefCell::new(None),
            hole_found: std::cell::Cell::new(None),
            hole_chain: std::cell::Cell::new(None),
        }))
    }

    /// The statement being elaborated.
    fn current(&self) -> Option<&Current> {
        self.stmt.as_ref().map(|stmt| &stmt.current)
    }

    /// Counts a statement not kept, by why.
    fn refuse(&mut self, why: &'static str) {
        *self.refused.entry(why).or_default() += 1;
        if self.cache.debug
            && let Some(current) = self.current()
        {
            eprintln!("cache: {}: not kept: {why}", current.name);
        }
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

// ---- statements --------------------------------------------------------------

/// Starts the statement `stmt` of `item`.
pub(crate) fn begin_statement(ctx: &mut Ctx<'_, '_>, item: ItemRef, stmt: StmtId) {
    if ctx.cache().is_none() {
        return;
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
    let text = ctx.session().sources.text(file);
    let text = text.get(span.0 as usize..span.1 as usize).unwrap_or("");
    let (hash, tokens) = key::statement_key(text, &module, &own, part);
    let clock = std::time::Instant::now();
    let block_key = block::key(ctx, item, &hash, text);
    let keyed = clock.elapsed();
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
        state.timing.keyed += keyed;
        state.hole_chain.set(Some(lus_image::hash::Hash::default()));
        state.stmt = Some(Statement {
            current: Current {
                name,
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
                block_key,
            },
            noting: false,
            taken_block: false,
            would: None,
            began: std::time::Instant::now(),
        });
    }
}

/// Ends the statement begun: one noted, clean and with fuels of its own
/// tree waits to be kept as the record of its block, and the things it made
/// get their identities.
pub(crate) fn end_statement(
    ctx: &mut Ctx<'_, '_>,
    clean: bool,
    fuels: &[SourceExpr],
    defined: bool,
) {
    let ends = counts(ctx);
    let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.take()) else {
        return;
    };
    let relative = relative_fuels(&stmt.current, fuels);
    let journal = match stmt.noting {
        true => ctx.cx_mut().signature_mut().take_journal(),
        false => Vec::new(),
    };
    let spent = stmt.began.elapsed();
    let mut would = stmt.would;
    let mut held = None;
    if stmt.noting {
        match (clean, relative, stmt.current.block_key) {
            (true, Some(fuels), Some(key)) => {
                held = record_whole(ctx, &stmt.current, &journal, ends, defined, fuels, key);
            }
            (false, ..) => refuse(ctx, "not clean"),
            (true, None, _) => refuse(ctx, "fuels of another tree"),
            (true, Some(_), None) => refuse(ctx, "no key"),
        }
    }
    if let Some(state) = ctx.cache_mut() {
        if stmt.taken_block {
            state.timing.statements_taken += spent;
        } else {
            state.timing.statements_elaborated += spent;
            state.elaborated += 1;
        }
        if state.cache.debug && !stmt.taken_block {
            eprintln!("cache: {}: elaborated in {spent:?}", stmt.current.name);
        }
        match held {
            Some(mut pending) => {
                pending.would = would.take();
                state.finished.push(pending);
            }
            None => {
                if would.is_some() {
                    state.cache.differ(format!(
                        "{}: a record would be taken, and the statement leaves none{}",
                        stmt.current.name,
                        if clean { "" } else { ": it has an error" }
                    ));
                }
            }
        }
    }
    block_ends(ctx);
}

/// Counts a statement not kept, by why.
fn refuse(ctx: &mut Ctx<'_, '_>, why: &'static str) {
    if let Some(state) = ctx.cache_mut() {
        state.refuse(why);
    }
}

/// Gives the things a block made the identity a later block's elaboration
/// reads (`known`): a block ends with each top-level statement, and a
/// global declared ahead waits for the statement that gives its body.
///
/// # Cost
///
/// Two walks of what the block made.
pub(crate) fn block_ends(ctx: &mut Ctx<'_, '_>) {
    let Some(mut elab) = ctx.cache_mut().map(|state| std::mem::take(&mut state.elab)) else {
        return;
    };
    let clock = std::time::Instant::now();
    let globals = ctx.cx().signature().global_count();
    elab.identify(ctx, globals);
    if let Some(state) = ctx.cache_mut() {
        state.elab = elab;
        state.timing.identified += clock.elapsed();
    }
}

// ---- statements taken whole -------------------------------------------------

/// Takes the block begun from the record found under its key: what it made
/// is made again from the record and nothing of it is elaborated. When none
/// is found, or under `verify`, the answer is false and the statement is
/// elaborated, with the journal of the signature open, so that it may be
/// kept. A statement that is a `definition` is made within it, as
/// elaborating it would be.
pub(crate) fn take_whole(
    run: &mut Elaboration<'_, '_>,
    definition: Option<crate::ctx::Definition>,
) -> bool {
    if run.ctx().cache().is_none() {
        return false;
    }
    if let Some(taken) = take_block(run, definition) {
        return taken;
    }
    let ctx = run.ctx_mut();
    ctx.cx_mut().signature_mut().open_journal();
    if let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut()) {
        stmt.noting = true;
    }
    false
}

/// The record of the block begun found under its key, with the things of
/// this run its identities name: no read is checked (`block`).
fn block_record(ctx: &Ctx<'_, '_>) -> Option<(Entry, Binding, Vec<i64>)> {
    let state = ctx.cache()?;
    let say = |why: &str| {
        if state.cache.debug {
            eprintln!("cache: {} block: {why}", current_name(ctx));
        }
    };
    let Some(key) = state.current()?.block_key else {
        say("no key");
        return None;
    };
    let Some(bytes) = state.cache.store.result(&key) else {
        say("no record");
        return None;
    };
    let record = block::BlockRecord::read(&bytes)?;
    let Some(bound) = block::binding(ctx, &state.elab, &record.things) else {
        say("a thing it names is not in the run");
        return None;
    };
    let binding = Binding::known(bound);
    let entry = open_entry(&record.entry.0)?;
    if !terms_bound(&entry, &binding) {
        say("its terms name a thing it does not bind");
        return None;
    }
    Some((entry, binding, record.fuels))
}

/// Takes the block begun from its record when one is found: `Some(true)`
/// when it was made again, and `None` when none is found, when it cannot be
/// made again, and under `verify`, where the record is kept to compare with
/// what elaborating the block makes.
fn take_block(
    run: &mut Elaboration<'_, '_>,
    definition: Option<crate::ctx::Definition>,
) -> Option<bool> {
    let clock = std::time::Instant::now();
    let found = block_record(run.ctx());
    let verify = run.ctx().cache()?.cache.verify;
    if let Some(state) = run.ctx_mut().cache_mut() {
        state.timing.checked += clock.elapsed();
    }
    let (entry, binding, fuels) = found?;
    if verify {
        let ctx = run.ctx_mut();
        if let Some(stmt) = ctx.cache_mut().and_then(|state| state.stmt.as_mut()) {
            stmt.would = Some(Would {
                name: stmt.current.name.clone(),
                entry,
                binding,
                fuels,
            });
        }
        return None;
    }
    let clock = std::time::Instant::now();
    let start = run.ctx_mut().checkpoint();
    if let Some(definition) = definition {
        run.ctx_mut().begin_definition(definition);
    }
    match apply_whole(run.ctx_mut(), entry, &binding, &fuels) {
        Some(made) => {
            run.ctx_mut().end_definition();
            made.apply(run);
            if let Some(state) = run.ctx_mut().cache_mut() {
                state.timing.taken += clock.elapsed();
                state.blocks_taken += 1;
                if let Some(stmt) = &mut state.stmt {
                    stmt.taken_block = true;
                }
            }
            Some(true)
        }
        None => {
            run.ctx_mut().rewind(start);
            if run.ctx().cache().is_some_and(|state| state.cache.debug) {
                eprintln!(
                    "cache: {} block: not made again from its record",
                    current_name(run.ctx())
                );
            }
            None
        }
    }
}

/// What a statement taken whole leaves outside the context: its definition
/// and its fuels. It is applied once all of the statement is made again,
/// since a rewind of the context does not take it back.
struct WholeMade {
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
    binding: &Binding,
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
            context: None,
        };
        signature.set_marks(id, marks).ok()?;
        if let Some(context) = levels_of.get(at)?.clone() {
            let context = signature.add_context(context);
            signature.set_context(id, context);
        }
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
    if whole.absent {
        ctx.set_absent(item);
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
    Some(WholeMade { defined, fuels })
}

/// What a statement noted whole left, to keep when every write it made is
/// of what it made itself or of names of the table of builtins it declared
/// as them: a later run can then take it whole. `None` when it wrote
/// anything else, which only elaborating it does again.
fn record_whole(
    ctx: &mut Ctx<'_, '_>,
    current: &Current,
    journal: &[lus_term::signature::Touched],
    ends: [u32; 4],
    defined: bool,
    fuels: Vec<i64>,
    block_key: Hash,
) -> Option<Pending> {
    use lus_term::signature::Touched;
    let starts = current.starts;
    let refuse = |ctx: &mut Ctx<'_, '_>, why: &'static str| {
        refuse(ctx, why);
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
            decl,
            of_item: of == Some(item),
            marks: signature.marks_of(id).cloned().unwrap_or_default(),
            context: signature.level_context(id).cloned(),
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
    let edges: Vec<(LevelId, LevelId, u32, Origin)> = ctx
        .levels()
        .edges()
        .get(current.edges as usize..)
        .unwrap_or(&[])
        .iter()
        .map(|edge| (edge.from, edge.to, edge.steps, edge.origin))
        .collect();
    let notes = ctx.levels().notes_since(current.notes);
    let plain = current
        .machine
        .and_then(|(key, plain)| plain.then_some(key));
    Some(Pending {
        item,
        starts,
        ends,
        fuels,
        file: current.file,
        span: current.span,
        tokens: current.tokens.clone(),
        edges,
        notes,
        whole: WholeHeld {
            globals,
            knowns,
            absent: ctx.is_absent(item),
            defined,
            plain,
        },
        would: None,
        block_key,
        epoch: ctx.cache().map_or(0, |state| state.elab.things.epoch()),
    })
}

/// The fuels of a statement counted from the place of its value, or `None`
/// for one of another tree.
fn relative_fuels(current: &Current, fuels: &[SourceExpr]) -> Option<Vec<i64>> {
    // A statement with no value, as an `extern`, has no fuels to count.
    if fuels.is_empty() {
        return Some(Vec::new());
    }
    let (tree, base) = current.base?;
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

fn current_name(ctx: &Ctx<'_, '_>) -> String {
    ctx.cache()
        .and_then(|state| state.current())
        .map_or_else(String::new, |current| current.name.clone())
}

/// The id in this run of a thing an entry names, under its binding.
fn resolved(binding: &Binding, starts: [u32; 4], limits: [u32; 4], reference: &Ref) -> Option<u32> {
    match reference {
        Ref::Slot(slot) => match binding.get(*slot)? {
            Entity::Global(id) => Some(id.index()),
            Entity::TypeCon(id) => Some(id.index()),
            Entity::Ctor(id) => Some(id.index()),
            Entity::Level(id) => Some(id.index()),
            Entity::Decided(id) => Some(id.index()),
        },
        Ref::Own(kind, local) => {
            let at = *kind as usize;
            let index = starts.get(at)?.checked_add(*local)?;
            (index < *limits.get(at)?).then_some(index)
        }
        Ref::Name(_) => Some(0),
    }
}

/// Makes again the type formers and constructors of an entry, at the ids
/// its piece named them by, and says what the elaborator knows of them, as
/// a `type` does.
fn make_types(
    ctx: &mut Ctx<'_, '_>,
    entry: &Entry,
    imported: &lus_term::store::portable::Imported,
    (first_type, first_ctor): (u32, u32),
    levels: &[(u32, Option<(GlobalId, lus_term::level::LevelContext)>)],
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
                tags: made.tags.clone(),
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
            let signature = ctx.cx_mut().signature_mut();
            let context = signature.add_context(former.clone());
            signature.set_former_context(id, *global, context);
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
        Entity::Decided(_) => false,
    }
}

/// Keeps the entry of a statement kept whole as the record of its block,
/// under its key, each thing it names outside by its identity: a thing with
/// none keeps no record.
fn keep_block(
    ctx: &mut Ctx<'_, '_>,
    (key, epoch): (&Hash, u64),
    fuels: Vec<i64>,
    held: Vec<u8>,
    bound: &[Entity],
) {
    let Some(state) = ctx.cache() else {
        return;
    };
    let things: Option<Vec<(u8, Hash)>> = bound
        .iter()
        .map(|entity| block::thing_identity(ctx, &state.elab, *entity, epoch))
        .collect();
    let Some(things) = things else {
        if state.cache.debug {
            let lacking: Vec<String> = bound
                .iter()
                .filter(|entity| block::thing_identity(ctx, &state.elab, **entity, epoch).is_none())
                .take(4)
                .map(|entity| format!("{entity:?}"))
                .collect();
            eprintln!(
                "cache: a block names a thing with no identity: no record ({})",
                lacking.join(", ")
            );
        }
        return;
    };
    let record = block::BlockRecord {
        things,
        fuels,
        entry: lus_image::Bytes(held),
    };
    if let Some(bytes) = record.bytes() {
        state.cache.store.keep(key, bytes);
        if let Some(state) = ctx.cache_mut() {
            state.blocks_kept += 1;
        }
    }
}

/// Writes the record of each block the run kept, once the passes attached
/// what they decide of its terms; under `verify`, compares each with the
/// record that would have been taken.
///
/// # Cost
///
/// One export of the terms of each block kept, and one write each, sent to
/// the writer thread, which is waited for.
pub(crate) fn finish_run(ctx: &mut Ctx<'_, '_>) {
    let Some(state) = ctx.cache_mut() else {
        return;
    };
    let finished = std::mem::take(&mut state.finished);
    let cache = state.cache.clone();
    let clock = std::time::Instant::now();
    for mut pending in finished {
        let would = pending.would.take();
        let key = pending.block_key;
        let epoch = pending.epoch;
        let fuels = pending.fuels.clone();
        let found = entry_of(ctx, pending);
        if let Some(would) = &would {
            let differs = match &found {
                Some((held, bound)) => difference(would, &fuels, held, bound),
                None => Some("keeps no record".to_string()),
            };
            if let Some(why) = differs {
                cache.differ(format!(
                    "{}: a record would be taken, and the statement {why}",
                    would.name
                ));
            }
        }
        if let (Some((held, bound)), false) = (found, cache.verify) {
            keep_block(ctx, (&key, epoch), fuels, held, &bound);
        }
    }
    // The records go through the writer thread: they are written before the
    // run can end.
    cache.store.flush();
    if let Some(state) = ctx.cache_mut() {
        state.timing.written += clock.elapsed();
    }
}

/// The slots of an entry: the thing outside the statement each stands
/// for, in order, and the slot of each thing.
#[derive(Default)]
struct Slots {
    order: Vec<Entity>,
    at: BTreeMap<Entity, u32>,
}

impl Slots {
    /// The slot of `entity`, a new one the first time.
    fn of(&mut self, entity: Entity) -> u32 {
        if let Some(&at) = self.at.get(&entity) {
            return at;
        }
        let at = count_of(self.order.len());
        self.order.push(entity);
        self.at.insert(entity, at);
        at
    }
}

/// How a kept term by the statement that began with `starts` and ended with
/// `ends` names a thing outside itself: what the statement made by its
/// place, a name by its text, anything else by a slot.
fn reference(
    slots: &mut Slots,
    ctx: &Ctx<'_, '_>,
    starts: [u32; 4],
    ends: [u32; 4],
    outside: Outside,
) -> Option<Ref> {
    let (kind, index, entity) = match outside {
        Outside::Name(name) => return Some(Ref::Name(ctx.text_of(name))),
        Outside::Global(id) => (Kind::Global, id.index(), Entity::Global(id)),
        Outside::TypeCon(id) => (Kind::TypeCon, id.index(), Entity::TypeCon(id)),
        Outside::Ctor(id) => (Kind::Ctor, id.index(), Entity::Ctor(id)),
        Outside::Level(id) => (Kind::Level, id.index(), Entity::Level(id)),
        Outside::Decided(id) => return Some(Ref::Slot(slots.of(Entity::Decided(id)))),
    };
    let at = kind as usize;
    if index >= starts[at] && index < ends[at] {
        return Some(Ref::Own(u8::try_from(at).ok()?, index - starts[at]));
    }
    Some(Ref::Slot(slots.of(entity)))
}

/// The entry of a statement kept whole, its terms read off its globals as
/// the statement and the passes left them: its bytes, and the thing each
/// slot stands for.
fn entry_of(ctx: &mut Ctx<'_, '_>, pending: Pending) -> Option<(Vec<u8>, Vec<Entity>)> {
    let ends = pending.ends;
    let text = |name| ctx.text_of(name);
    let table = equations(ctx);
    let known = |id| table.iter().any(|(_, found)| *found == Some(id));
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
    let made = match Some(&pending.whole) {
        None => Ok((0, None)),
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
    let type_cons = (
        pending.starts[Kind::TypeCon as usize],
        ends[Kind::TypeCon as usize],
    );
    for at in type_cons.0..type_cons.1 {
        let id = TypeConId::new(at);
        let decl = ctx.cx().signature().type_con(id)?.clone();
        let Some(info) = ctx.type_info(id) else {
            refuse(ctx, "a type with no info");
            return None;
        };
        type_levels.push(decl.own_level);
        let signature = ctx.cx().signature();
        type_formers.push(
            signature
                .former_global(id)
                .zip(signature.former_context(id).cloned()),
        );
        types.push(TypeOut {
            name: ctx.text_of(decl.name),
            params: export.telescope(decl.own_params).ok()?,
            indices: export.telescope(decl.own_indices).ok()?,
            level: Ref::Name(String::new()),
            class: decl.class,
            tagged: decl.tagged,
            claim: decl.claim,
            tags: decl.tags.clone(),
            of_item: ctx.type_of_item(pending.item) == Some(id),
            is_pub: info.is_pub,
            former: None,
        });
    }
    let mut ctors = Vec::new();
    for at in pending.starts[Kind::Ctor as usize]..ends[Kind::Ctor as usize] {
        let id = CtorId::new(at);
        let decl = *ctx.cx().signature().ctor(id)?;
        let type_con = decl.type_con.index().checked_sub(type_cons.0);
        let Some(type_con) = type_con.filter(|_| decl.type_con.index() < type_cons.1) else {
            refuse(ctx, "a constructor of a type made elsewhere");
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
    let piece = export.finish();
    let starts = pending.starts;
    let mut slots = Slots::default();
    let mut outside = Vec::with_capacity(piece.outside.len());
    for found in &piece.outside {
        outside.push(reference(&mut slots, ctx, starts, ends, *found)?);
    }
    let mut edges = Vec::with_capacity(pending.edges.len());
    for ((from, to, steps, _), place) in pending.edges.iter().zip(edge_places) {
        edges.push((
            reference(&mut slots, ctx, starts, ends, Outside::Level(*from))?,
            reference(&mut slots, ctx, starts, ends, Outside::Level(*to))?,
            *steps,
            place,
        ));
    }
    let notes = {
        let cx = ctx.cx();
        let mut named = |outside| reference(&mut slots, ctx, starts, ends, outside);
        NotesOut::of(&pending.notes, cx, &mut named)?
    };
    for ((made, level), former) in types.iter_mut().zip(type_levels).zip(&type_formers) {
        made.level = reference(&mut slots, ctx, starts, ends, Outside::Level(level))?;
        if let Some((global, former)) = former {
            let mut named = |outside| reference(&mut slots, ctx, starts, ends, outside);
            let global = named(Outside::Global(*global))?;
            made.former = Some((global, SchemeOut::of(former, &mut named)?));
        }
    }
    let whole_out;
    {
        let whole = &pending.whole;
        let mut globals = Vec::with_capacity(whole.globals.len());
        for (global, (ty, body, cell)) in whole.globals.iter().zip(&held_out) {
            let cell = match (global.cell, cell) {
                (Some(found), Some((ty, value))) => Some((
                    *ty,
                    *value,
                    reference(&mut slots, ctx, starts, ends, Outside::Global(found.access))?,
                )),
                _ => None,
            };
            let device = match global.device {
                Some(device) => Some(reference(
                    &mut slots,
                    ctx,
                    starts,
                    ends,
                    Outside::Global(device),
                )?),
                None => None,
            };
            let scheme = match &global.context {
                Some(scheme) => {
                    let mut named = |outside| reference(&mut slots, ctx, starts, ends, outside);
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
                reference(&mut slots, ctx, starts, ends, outside)?,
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
    let mut image = Writer::new();
    piece.put(&mut image);
    let entry = Entry {
        piece: lus_image::Bytes(image.finish().ok()?),
        outside,
        body: body_at,
        ty: ty_at,
        levels: ends[Kind::Level as usize] - starts[Kind::Level as usize],
        edges,
        notes,
        types,
        ctors,
        whole: whole_out,
    };
    Some((image_of(&entry)?, slots.order))
}

// ---- the passes ------------------------------------------------------------------

/// Says what the run took and wrote, when `LUS_CACHE_SAY` asks.
pub(crate) fn report(run: &Elaboration<'_, '_>) {
    let Some(state) = run.ctx().cache() else {
        return;
    };
    if !state.cache.say {
        return;
    }
    let identified = (0..run.ctx().cx().signature().global_count())
        .filter(|at| {
            state
                .elab
                .things
                .of(lus_term::identity::Thing::Global(GlobalId::new(*at)))
                .is_some()
        })
        .count();
    eprintln!(
        "lus: cache: blocks: {} taken, {} elaborated, {} kept, refused {:?}; goals: {} taken, {} kept; looked up in {:?}, taken in {:?}, written in {:?}; statements taken {:?}, others {:?}; {identified} globals identified in {:?}, keyed in {:?}",
        state.blocks_taken,
        state.elaborated,
        state.blocks_kept,
        state.refused,
        state.holes_taken.get(),
        state.holes_kept.get(),
        state.timing.checked,
        state.timing.taken,
        state.timing.written,
        state.timing.statements_taken,
        state.timing.statements_elaborated,
        state.timing.identified,
        state.timing.keyed
    );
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
