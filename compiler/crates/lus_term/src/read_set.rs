//! What the elaboration of one top-level item read of the items before it.
//!
//! A run started with [`start`] notes every read of a global, a type former,
//! a constructor, a builtin, a table of the signature or a name of the top
//! level, until [`finish`]. A thread with no run open pays one load of a
//! flag and a branch at each place a read is noted. A read is noted once
//! however often it is made: the reads of the declarations, bodies, type
//! formers and constructors are bits by id.
//!
//! Runs nest: a [`start`] inside a run begins one that notes the reads of a
//! part, such as one decided hole, and its [`finish`] gives them and notes
//! them in the run around it too, since the whole read what its part read.
//! Each thread notes its own reads.
//!
//! A memo, which answers without making the reads its answer rests on,
//! keeps what they are ([`capture`], [`Deps`]) and notes it where it answers
//! ([`replay`]): a run that reads a memo filled in another run reads what
//! the memo read. What a memo rests on is a set of the reads its work made
//! and of the memos it read, each a word, kept once per thread however many
//! memos read alike; a run walks what its answers rest on once, where it
//! ends.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;

use crate::ids::{CtorId, GlobalId, TypeConId};

/// One read of what an earlier item made.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Read {
    /// The declaration of a global: its type, its kind and its flags.
    Decl(GlobalId),
    /// The body of a global.
    Body(GlobalId),
    /// Whether a global has a body.
    HasBody(GlobalId),
    /// A type former, with its parameters, indices and constructors.
    TypeCon(TypeConId),
    /// A constructor, with its fields.
    Ctor(CtorId),
    /// A whole table of the signature or of the run.
    Table(Table),
    /// What the library declared for a name of the table of builtins, by
    /// the place of the name in the table.
    Builtin(u32),
    /// What a table of the run derives about a global, such as whether it
    /// may not end: the reader depends on the answer, not on what the table
    /// read to find it.
    Derived(Derived, GlobalId),
    /// A name of the top level looked up in a module: the module, the name,
    /// and what it reached as the module and place of an item, or a module.
    Name {
        /// True for a name looked up among the `pub` names of `module`,
        /// false for one looked up from a statement of `module`.
        member: bool,
        /// The module the name was looked up from, or in.
        module: u32,
        /// The text of the name, shared with the table of names that holds
        /// it: noting a read makes no copy of it.
        name: std::sync::Arc<str>,
        /// What it reached.
        answer: Option<(u32, u32)>,
    },
    /// Where the parameters of a global's type have a name: a call that
    /// gives an argument by name, or by a bare name of a binder, reads
    /// this, and a hash of the type does not hold the names of its
    /// parameters.
    Param {
        /// The global.
        global: GlobalId,
        /// The name, shared as that of [`Read::Name`].
        name: std::sync::Arc<str>,
    },
}

/// A table of the signature or of the run, read whole.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Table {
    /// The table of builtins past its names: the equations, the roots and
    /// the name of a some-type.
    Builtins,
    /// The decided holes of the equations of machine externs.
    Equations,
    /// The tokens a program's first thread starts with.
    Roots,
    /// The name a tuple type ends with when it is a some-type.
    SomeValue,
    /// The cells of static memory.
    Statics,
    /// The declared values of devices.
    Devices,
    /// Whether the program declares an action.
    Actions,
    /// The names of the table of builtins: which declaration of the
    /// library each one names. Every run reads it whole ([`start`]), so a
    /// read of one name, or of what a global is to the table, is no read
    /// of its own.
    Names,
}

impl Table {
    /// Every table, in the order of their tags.
    pub const ALL: [Table; 8] = [
        Table::Builtins,
        Table::Equations,
        Table::Roots,
        Table::SomeValue,
        Table::Statics,
        Table::Devices,
        Table::Actions,
        Table::Names,
    ];

    /// The name a log of reads gives the table.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn name(self) -> &'static str {
        match self {
            Table::Builtins => "builtins",
            Table::Equations => "equations",
            Table::Roots => "roots",
            Table::SomeValue => "some value",
            Table::Statics => "statics",
            Table::Devices => "devices",
            Table::Actions => "actions",
            Table::Names => "names",
        }
    }
}

lus_image::image_enum!(Table {
    0 = Builtins,
    1 = Equations,
    2 = Roots,
    3 = SomeValue,
    4 = Statics,
    5 = Devices,
    6 = Actions,
    7 = Names,
});

/// A table of the run that derives something of a global.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Derived {
    /// What `check::closed` derives of the global.
    Closed,
    /// What the tables of the passes say of the global.
    Info,
    /// What the plain function of an async function saw at each `await`.
    Seen,
    /// That the global is no name of the table of builtins: what a name of
    /// the table is, is the read of that name.
    NotBuiltin,
    /// Whether the body of the global is a function, a `Lam` or a `Fix`:
    /// what a reader that asks only that depends on, so that a body edited
    /// inside its function leaves the reader as it was.
    Function,
}

impl Derived {
    /// Every table, in the order of their tags.
    pub const ALL: [Derived; 5] = [
        Derived::Closed,
        Derived::Info,
        Derived::Seen,
        Derived::NotBuiltin,
        Derived::Function,
    ];

    /// The name a log of reads gives the table.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn name(self) -> &'static str {
        match self {
            Derived::Closed => "closed",
            Derived::Info => "info",
            Derived::Seen => "seen",
            Derived::NotBuiltin => "not builtin",
            Derived::Function => "function",
        }
    }
}

lus_image::image_enum!(Derived {
    0 = Closed,
    1 = Info,
    2 = Seen,
    3 = NotBuiltin,
    4 = Function,
});

/// A set of ids, one bit each.
#[derive(Default)]
struct Bits(Vec<u64>);

impl Bits {
    fn insert(&mut self, index: u32) {
        let (word, bit) = ((index / 64) as usize, index % 64);
        if self.0.len() <= word {
            self.0.resize(word + 1, 0);
        }
        if let Some(found) = self.0.get_mut(word) {
            *found |= 1 << bit;
        }
    }

    fn take(&mut self) -> Vec<u32> {
        let words = std::mem::take(&mut self.0);
        let mut found = Vec::new();
        for (word, bits) in words.into_iter().enumerate() {
            let mut left = bits;
            while left != 0 {
                let bit = left.trailing_zeros();
                found.push(crate::count(word) * 64 + bit);
                left &= left - 1;
            }
        }
        found
    }
}

/// The reads noted since [`start`].
#[derive(Default)]
struct Noted {
    /// The number of the run among those of the thread, never 0.
    serial: u32,
    /// True while [`pause`] holds the notes back.
    paused: bool,
    decls: Bits,
    bodies: Bits,
    has: Bits,
    type_cons: Bits,
    ctors: Bits,
    /// By table, in the order of [`Derived::ALL`].
    derived: [Bits; Derived::ALL.len()],
    builtins: Bits,
    /// By table, one bit each in the order of [`Table::ALL`].
    tables: u8,
    names: BTreeSet<Read>,
    /// The memos whose answers the run read, by their place in the book of
    /// the thread, maybe more than once.
    parts: Vec<u32>,
}

impl Noted {
    fn insert(&mut self, read: Read) {
        match pack(&read) {
            Some(word) => self.insert_word(word),
            None => {
                self.names.insert(read);
            }
        }
    }

    /// Notes the read whose word is `word`, which is no name.
    fn insert_word(&mut self, word: u64) {
        let (kind, table, id) = (word >> 56, (word >> 32) & 0xff, word as u32);
        match kind {
            0 => self.decls.insert(id),
            1 => self.bodies.insert(id),
            2 => self.has.insert(id),
            3 => self.type_cons.insert(id),
            4 => self.ctors.insert(id),
            5 => self.tables |= 1 << table,
            6 => self.builtins.insert(id),
            7 => {
                if let Some(bits) = self.derived.get_mut(table as usize) {
                    bits.insert(id);
                }
            }
            _ => {}
        }
    }

    /// Notes what the memos the run read rest on, each memo walked once.
    fn take_parts(&mut self, book: &mut Book) {
        let walk = book.next_walk();
        let mut todo = std::mem::take(&mut self.parts);
        while let Some(node) = todo.pop() {
            let Some([start, end]) = book.visit(node, walk) else {
                continue;
            };
            for at in start..end {
                let Some(&word) = book.words.get(at as usize) else {
                    break;
                };
                match word >> 56 {
                    PART_KIND => todo.push(word as u32),
                    NAME_KIND => {
                        if let Some(name) = book.names.get(word as u32 as usize) {
                            self.names.insert(name.clone());
                        }
                    }
                    _ => self.insert_word(word),
                }
            }
        }
    }

    /// The reads, each once, in order.
    fn into_reads(mut self) -> Vec<Read> {
        let mut reads: Vec<Read> = Vec::new();
        let ids = |bits: &mut Bits| bits.take().into_iter();
        reads.extend(ids(&mut self.decls).map(|at| Read::Decl(GlobalId::new(at))));
        reads.extend(ids(&mut self.bodies).map(|at| Read::Body(GlobalId::new(at))));
        reads.extend(ids(&mut self.has).map(|at| Read::HasBody(GlobalId::new(at))));
        reads.extend(ids(&mut self.type_cons).map(|at| Read::TypeCon(TypeConId::new(at))));
        reads.extend(ids(&mut self.ctors).map(|at| Read::Ctor(CtorId::new(at))));
        for (table, bits) in Derived::ALL.into_iter().zip(&mut self.derived) {
            reads.extend(ids(bits).map(|at| Read::Derived(table, GlobalId::new(at))));
        }
        reads.extend(ids(&mut self.builtins).map(Read::Builtin));
        reads.extend(
            Table::ALL
                .into_iter()
                .filter(|table| self.tables & (1 << *table as u8) != 0)
                .map(Read::Table),
        );
        reads.extend(std::mem::take(&mut self.names));
        reads.sort();
        reads
    }
}

/// The kind of a word of the [`Book`] that names a memo read, by its place.
const PART_KIND: u64 = 0xfe;
/// The kind of a word of the [`Book`] that names a read of a name, by its
/// place in [`Book::names`].
const NAME_KIND: u64 = 0xfd;

/// What the memos of a thread rest on, for as long as the thread runs: each
/// distinct set of reads once, its words one after another, a read or a memo
/// read each. Memos that read alike, which most do, share one set.
struct Book {
    /// The number of the book among those of every thread, never 0 once a
    /// memo was kept: what a [`Deps`] of another thread differs by.
    id: u32,
    /// The words of every set kept.
    words: Vec<u64>,
    /// Where the words of each set begin and end; the first is no set.
    sets: Vec<[u32; 2]>,
    /// The sets by a hash of their words, to keep each once.
    index: Option<hashbrown::HashTable<u32>>,
    /// The names the words point to.
    names: Vec<Read>,
    /// For each set, the walk of [`Noted::take_parts`] that saw it last.
    walks: Vec<u32>,
    walk: u32,
    /// What the memos being filled have read so far, as they read it.
    tape: Vec<u64>,
    /// Where each memo being filled begins on the tape, the innermost last.
    frames: Vec<u32>,
}

/// The number the next book takes.
static NEXT_BOOK: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1);

/// A hash of the words of a set.
fn hash_words(words: &[u64]) -> u64 {
    words.iter().fold(0, |hash: u64, word| {
        (hash.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95)
    })
}

/// The words of the set at `at`.
fn set_words<'w>(words: &'w [u64], sets: &[[u32; 2]], at: u32) -> &'w [u64] {
    sets.get(at as usize)
        .and_then(|[start, end]| words.get(*start as usize..*end as usize))
        .unwrap_or(&[])
}

impl Book {
    /// A walk no set was seen by yet.
    fn next_walk(&mut self) -> u32 {
        self.walk = self.walk.wrapping_add(1);
        if self.walk == 0 {
            self.walks.fill(0);
            self.walk = 1;
        }
        self.walk
    }

    /// The span of the set at `node` when `walk` did not see it yet, and
    /// says it saw it.
    fn visit(&mut self, node: u32, walk: u32) -> Option<[u32; 2]> {
        let seen = self.walks.get_mut(node as usize)?;
        if *seen == walk {
            return None;
        }
        *seen = walk;
        self.sets.get(node as usize).copied()
    }

    /// Writes a read on the tape, for the memos being filled.
    fn write(&mut self, read: &Read) {
        match pack(read) {
            Some(word) => self.tape.push(word),
            None => {
                let at = crate::count(self.names.len());
                self.names.push(read.clone());
                self.tape.push(NAME_KIND << 56 | u64::from(at));
            }
        }
    }

    /// Ends the memo begun when `depth` memos were open: what it rests on,
    /// or `None` when a [`clear`] inside it closed it. The memo around it
    /// keeps it as one word.
    fn close(&mut self, depth: usize) -> Kept {
        if self.frames.len() != depth {
            self.frames.truncate(depth.saturating_sub(1));
            if self.frames.is_empty() {
                self.tape.clear();
            }
            return None;
        }
        let start = self.frames.pop()? as usize;
        if self.id == 0 {
            self.id = NEXT_BOOK.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        let tail = self.tape.get_mut(start..)?;
        tail.sort_unstable();
        let mut kept = 0;
        for at in 0..tail.len() {
            if kept == 0 || tail[at] != tail[kept - 1] {
                tail[kept] = tail[at];
                kept += 1;
            }
        }
        let deps = match tail.get(..kept) {
            None | Some([]) => Deps::NOTHING,
            // A memo whose work only read another rests on what that one does.
            Some(&[word]) if word >> 56 == PART_KIND => Deps::new(self.id, word as u32),
            Some(_) => Deps::new(self.id, self.intern(start, start + kept)),
        };
        self.tape.truncate(start);
        if !self.frames.is_empty() && !deps.is_empty() {
            self.tape.push(PART_KIND << 56 | u64::from(deps.node()));
        }
        Some(deps)
    }

    /// The place of the set whose words are `tape[start..end]`, kept now if
    /// no set kept has them.
    fn intern(&mut self, start: usize, end: usize) -> u32 {
        if self.sets.is_empty() {
            self.sets.push([0, 0]);
            self.walks.push(0);
        }
        let Book {
            words,
            sets,
            index,
            tape,
            walks,
            ..
        } = self;
        let set = tape.get(start..end).unwrap_or(&[]);
        let hash = hash_words(set);
        let index = index.get_or_insert_with(hashbrown::HashTable::new);
        if let Some(&found) = index.find(hash, |&at| set_words(words, sets, at) == set) {
            return found;
        }
        let at = crate::count(sets.len());
        let begin = crate::count(words.len());
        words.extend_from_slice(set);
        sets.push([begin, crate::count(words.len())]);
        walks.push(0);
        index.insert_unique(hash, at, |&at| hash_words(set_words(words, sets, at)));
        at
    }
}

/// The runs of a thread, and what its memos rest on.
struct Notes {
    runs: Vec<Noted>,
    book: Book,
    /// The number of the latest run started.
    serial: u32,
}

/// What a memo's answer rests on: a set of the book of the thread, by the
/// number of the book below the top bit of the upper half and the place of
/// the set in the lower; place 0 for nothing. The top bit is always set, so
/// an `Option<Deps>` takes no more room than a `Deps`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Deps(std::num::NonZeroU64);

/// The bit every [`Deps`] sets.
const SET: u64 = 1 << 63;

impl Deps {
    /// What an answer that read nothing rests on.
    const NOTHING: Deps = Deps(std::num::NonZeroU64::MIN.saturating_add(SET - 1));

    fn new(book: u32, node: u32) -> Deps {
        let word = SET | (u64::from(book) & 0x7fff_ffff) << 32 | u64::from(node);
        Deps(std::num::NonZeroU64::new(word).unwrap_or(Deps::NOTHING.0))
    }

    fn word(self) -> u64 {
        self.0.get()
    }

    fn book(self) -> u32 {
        ((self.word() >> 32) & 0x7fff_ffff) as u32
    }

    fn node(self) -> u32 {
        self.word() as u32
    }

    /// Whether the answer rests on nothing.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn is_empty(&self) -> bool {
        self.node() == 0
    }
}

impl Notes {
    /// What [`Fast::noting`] says now: whether a run notes, and whether a
    /// memo is being filled.
    fn state(&self) -> u8 {
        match self.runs.last() {
            Some(run) if !run.paused => {
                NOTES
                    | if self.book.frames.is_empty() {
                        0
                    } else {
                        TAPES
                    }
            }
            _ => 0,
        }
    }

    /// Notes `read` in the innermost run, and on the tape when a memo is
    /// being filled. The caller has checked that a run notes.
    fn note(&mut self, read: Read) {
        if !self.book.frames.is_empty() {
            self.book.write(&read);
        }
        if let Some(run) = self.runs.last_mut() {
            run.insert(read);
        }
    }

    /// Notes that an answer resting on `deps` was read, in the innermost
    /// run and on the tape when a memo is being filled: false when `deps`
    /// is of another thread, whose book this one cannot read.
    fn rest_on(&mut self, deps: Deps) -> bool {
        if deps.book() != self.book.id {
            return false;
        }
        if !self.book.frames.is_empty() {
            self.book
                .tape
                .push(PART_KIND << 56 | u64::from(deps.node()));
        }
        if let Some(run) = self.runs.last_mut() {
            run.parts.push(deps.node());
        }
        true
    }
}

/// A run notes the reads made now.
const NOTES: u8 = 1;
/// A memo being filled keeps the reads made now.
const TAPES: u8 = 2;

/// What a read noted asks first, kept apart from the notes in one constant
/// with no destructor, so that it costs one look at the thread's storage and
/// no check that the thread's copy was made.
struct Fast {
    /// What [`Notes::state`] gives.
    noting: Cell<u8>,
    /// Changes where a read goes would hold none noted before: at each run
    /// started and each memo begun. A memo that ends holds nothing the one
    /// around it misses, since its span is inside that one's, and a run
    /// that ends notes what it read in the run around it.
    epoch: Cell<u32>,
    /// The reads and memos noted lately, by a hash of their word, each with
    /// the epoch it was noted in: one noted again in the same epoch is in
    /// every place it would go already, and costs a look here.
    recent: [(Cell<u64>, Cell<u32>); RECENT_SIZE],
}

impl Fast {
    /// True when `key` was noted in this epoch already; otherwise it is
    /// kept as noted now.
    #[inline]
    fn noted_lately(&self, key: u64) -> bool {
        let at = (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 56) as usize % RECENT_SIZE;
        let epoch = self.epoch.get();
        match self.recent.get(at) {
            Some((kept, when)) if kept.get() == key && when.get() == epoch => true,
            Some((kept, when)) => {
                kept.set(key);
                when.set(epoch);
                false
            }
            None => false,
        }
    }
}

thread_local! {
    static FAST: Fast = const {
        Fast {
            noting: Cell::new(0),
            epoch: Cell::new(1),
            recent: [const { (Cell::new(u64::MAX), Cell::new(0)) }; RECENT_SIZE],
        }
    };
    static NOTED: RefCell<Notes> = const {
        RefCell::new(Notes {
            runs: Vec::new(),
            book: Book {
                id: 0,
                words: Vec::new(),
                sets: Vec::new(),
                index: None,
                names: Vec::new(),
                walks: Vec::new(),
                walk: 0,
                tape: Vec::new(),
                frames: Vec::new(),
            },
            serial: 0,
        })
    };
}

/// How many reads [`Fast::recent`] keeps.
const RECENT_SIZE: usize = 256;

/// Whether a run notes reads now, as [`Notes::state`] said last.
#[inline]
fn noting() -> u8 {
    FAST.with(|fast| fast.noting.get())
}

/// Begins an epoch of [`Fast::recent`]: what was noted before need not be
/// where reads go now.
fn new_epoch() {
    FAST.with(|fast| fast.epoch.set(fast.epoch.get().wrapping_add(1).max(1)));
}

/// Runs `change` on the notes of the thread, and sets the flag again.
fn with_notes<T>(change: impl FnOnce(&mut Notes) -> T) -> T {
    NOTED.with(|noted| {
        let mut noted = noted.borrow_mut();
        let found = change(&mut noted);
        let state = noted.state();
        FAST.with(|fast| fast.noting.set(state));
        found
    })
}

/// Starts noting reads inside the run open now if there is one, with one
/// read noted: the names of the table of builtins, which a run reads at
/// nearly every step, as it asks what a global it meets is.
///
/// # Cost
///
/// One push on the runs of the thread, and one set of its flag.
pub fn start() {
    new_epoch();
    with_notes(|notes| {
        notes.serial = notes.serial.wrapping_add(1).max(1);
        notes.runs.push(Noted {
            serial: notes.serial,
            tables: 1 << Table::Names as u8,
            ..Noted::default()
        });
    });
}

/// The number of the innermost run open, never 0, which no other run of the
/// thread has had lately; 0 with no run open.
///
/// # Cost
///
/// One look at the thread's notes.
pub fn run_serial() -> u32 {
    if noting() == 0 {
        return 0;
    }
    NOTED.with(|noted| noted.borrow().runs.last().map_or(0, |run| run.serial))
}

/// Stops every run of this thread, and forgets what they noted. What the
/// memos kept rest on stays.
///
/// # Cost
///
/// The drop of what the runs noted.
pub fn clear() {
    new_epoch();
    with_notes(|notes| {
        notes.runs.clear();
        notes.book.frames.clear();
        notes.book.tape.clear();
    });
}

/// How many runs are open on this thread.
pub fn depth() -> usize {
    NOTED.with(|noted| noted.borrow().runs.len())
}

/// Stops the innermost run and gives the reads it noted, each once, in
/// order: those it made, and those the memos it read rest on. The run
/// around it, if any, notes them too.
///
/// # Cost
///
/// Linear in the ids read and in the words of their sets, and in the spans
/// of the memos read, each walked once; twice when a run is around it.
pub fn finish() -> Vec<Read> {
    with_notes(|notes| {
        let Some(mut run) = notes.runs.pop() else {
            return Vec::new();
        };
        run.take_parts(&mut notes.book);
        let reads = run.into_reads();
        if notes.state() & NOTES != 0 {
            for read in &reads {
                notes.note(read.clone());
            }
        }
        reads
    })
}

/// Notes in the innermost run reads noted elsewhere, such as those an
/// entry recorded for a part this run takes in place of doing it.
///
/// # Cost
///
/// One look at the flag; when a run notes, linear in `reads`.
pub fn note_all(reads: &[Read]) {
    if noting() == 0 {
        return;
    }
    with_notes(|notes| {
        for read in reads {
            notes.note(read.clone());
        }
    });
}

/// Whether reads are being noted.
///
/// # Cost
///
/// One load of the flag of the thread.
#[inline]
pub fn on() -> bool {
    noting() != 0
}

/// Notes one read, when reads are being noted.
///
/// # Cost
///
/// One load of the flag of the thread and a branch; when reads are noted
/// and the read was not noted lately where it goes, `read` and a bit set,
/// or an insert in an ordered set for a name, and a word on the log while
/// a memo is filled.
#[inline]
pub fn note(read: impl FnOnce() -> Read) {
    FAST.with(|fast| {
        if fast.noting.get() != 0 {
            let read = read();
            if let Some(word) = pack(&read)
                && fast.noted_lately(word)
            {
                return;
            }
            note_one(read);
        }
    });
}

/// Notes one read in the run open now, which was not noted there lately.
#[inline(never)]
fn note_one(read: Read) {
    NOTED.with(|noted| noted.borrow_mut().note(read));
}

/// Notes a read of the body of `id`.
#[inline]
pub fn body(id: GlobalId) {
    note(|| Read::Body(id));
}

/// Notes a read of whether `id` has a body, and gives `body` back.
#[inline]
pub fn has_body<T: Copy>(id: GlobalId, body: Option<T>) -> Option<T> {
    note(|| Read::HasBody(id));
    body
}

/// Stops noting reads for a while, and gives back whether they were noted.
///
/// # Cost
///
/// Constant: one look at the thread's notes.
pub fn pause() -> bool {
    with_notes(|notes| match notes.runs.last_mut() {
        Some(run) => !std::mem::replace(&mut run.paused, true),
        None => false,
    })
}

/// Notes reads again if `was`, as [`pause`] gave it.
///
/// # Cost
///
/// Constant: one look at the thread's notes.
pub fn resume(was: bool) {
    if was {
        with_notes(|notes| {
            if let Some(run) = notes.runs.last_mut() {
                run.paused = false;
            }
        });
    }
}

/// What a memo's answer rests on; `None` when it was filled with no read
/// noted, and so knows none.
pub type Kept = Option<Deps>;

/// What a memo that read nothing rests on: a guess that stands while the
/// answer is found, as a height of `0` stands for a global met again
/// inside its own height.
pub fn nothing() -> Kept {
    Some(Deps::NOTHING)
}

/// Runs `make`, the work that fills a memo, and gives what its answer rests
/// on, to keep with the answer: `None` when no run notes reads now, so that
/// the work costs nothing more then, or when a [`clear`] inside it closed
/// the runs.
///
/// # Cost
///
/// One load of the flag when no run notes. Otherwise two looks at the
/// thread's notes: the reads `make` notes go on a tape as they are made,
/// and at the end they are sorted, each kept once, and looked up among the
/// sets of the thread, the same set kept once.
#[inline]
pub fn capture<T>(make: impl FnOnce() -> T) -> (T, Kept) {
    if noting() == 0 {
        return (make(), None);
    }
    new_epoch();
    let depth = with_notes(|notes| {
        let at = crate::count(notes.book.tape.len());
        notes.book.frames.push(at);
        notes.book.frames.len()
    });
    let made = make();
    let kept = with_notes(|notes| notes.book.close(depth));
    (made, kept)
}

/// Notes that an answer resting on `deps` was read, when reads are noted:
/// false when `deps` is of another thread, whose answer is found again
/// here.
///
/// # Cost
///
/// One load of the flag when no run notes, or when it was noted lately;
/// otherwise a word on the tape and one on the parts of the run.
pub fn rest_on(deps: &Deps) -> bool {
    if deps.is_empty() {
        return true;
    }
    let skip = FAST.with(|fast| fast.noting.get() == 0 || fast.noted_lately(deps.word() | PART));
    skip || with_notes(|notes| notes.rest_on(*deps))
}

/// What marks the key of a memo in [`Fast::recent`] apart from the word of
/// a read, whose top byte is its kind, below 8.
const PART: u64 = 0xff << 56;

/// Notes what a memo's answer rests on, where it answers: true when the
/// answer may be used, which is when no run notes or the memo knows what
/// it rests on. A memo that answers false is filled again by its caller,
/// under [`capture`], and keeps what it rests on then.
///
/// # Cost
///
/// One load of the flag when no run notes; otherwise one [`rest_on`].
#[inline]
pub fn replay(kept: &Kept) -> bool {
    if noting() == 0 {
        return true;
    }
    match kept {
        Some(deps) => rest_on(deps),
        None => false,
    }
}

/// An answer kept once, with what it rests on, which a read of the answer
/// notes.
#[derive(Clone, Debug)]
pub struct Memo<T> {
    answer: std::sync::OnceLock<T>,
    reads: std::sync::OnceLock<Deps>,
}

impl<T> Default for Memo<T> {
    fn default() -> Self {
        Memo {
            answer: std::sync::OnceLock::new(),
            reads: std::sync::OnceLock::new(),
        }
    }
}

impl<T> Memo<T> {
    /// The answer, with what it rests on noted; `None` when there is none,
    /// or when a run notes and what found it is not known here.
    ///
    /// # Cost
    ///
    /// A look at the answer and a load of the flag; when a run notes, one
    /// [`rest_on`].
    #[inline]
    pub fn get(&self) -> Option<&T> {
        let answer = self.answer.get()?;
        if noting() == 0 {
            return Some(answer);
        }
        rest_on(self.reads.get()?).then_some(answer)
    }

    /// Keeps `answer` and what it rests on. An answer kept already stays,
    /// and takes what it rests on if it had none.
    ///
    /// # Cost
    ///
    /// Constant: two cells set at most.
    pub fn keep(&self, answer: T, reads: Kept) {
        let _ = self.answer.set(answer);
        if let Some(reads) = reads {
            let _ = self.reads.set(reads);
        }
    }
}

/// Reads kept one word each, in the order of [`Read`], each once: what a
/// reader that keeps many sets of reads holds, as the kernel's verdicts do,
/// in a sixth of the bytes of a `Vec<Read>`. A read of a name, which takes
/// text, is kept whole beside the words.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Packed {
    words: Box<[u64]>,
    names: Box<[Read]>,
}

impl Packed {
    /// The reads, each once.
    ///
    /// # Cost
    ///
    /// A sort of their words.
    pub fn new(reads: impl IntoIterator<Item = Read>) -> Packed {
        let mut words = Vec::new();
        let mut names = Vec::new();
        for read in reads {
            match pack(&read) {
                Some(word) => words.push(word),
                None => names.push(read),
            }
        }
        Packed::of(words, names)
    }

    /// The reads of every one of `parts`, each once.
    ///
    /// # Cost
    ///
    /// A sort of the words of all of them.
    pub fn union<'p>(parts: impl IntoIterator<Item = &'p Packed>) -> Packed {
        let mut words = Vec::new();
        let mut names = Vec::new();
        for part in parts {
            words.extend_from_slice(&part.words);
            names.extend(part.names.iter().cloned());
        }
        Packed::of(words, names)
    }

    fn of(mut words: Vec<u64>, mut names: Vec<Read>) -> Packed {
        words.sort_unstable();
        words.dedup();
        names.sort();
        names.dedup();
        Packed {
            words: words.into_boxed_slice(),
            names: names.into_boxed_slice(),
        }
    }

    /// Each read, in order.
    ///
    /// # Cost
    ///
    /// Constant for each read given.
    pub fn iter(&self) -> impl Iterator<Item = Read> + '_ {
        self.words
            .iter()
            .filter_map(|word| unpack(*word))
            .chain(self.names.iter().cloned())
    }

    /// Whether `read` is among them.
    ///
    /// # Cost
    ///
    /// A binary search of the words, or a scan of the names.
    pub fn contains(&self, read: &Read) -> bool {
        match pack(read) {
            Some(word) => self.words.binary_search(&word).is_ok(),
            None => self.names.contains(read),
        }
    }

    /// How many reads there are.
    pub fn len(&self) -> usize {
        self.words.len() + self.names.len()
    }

    /// Whether there is none.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// A read as one word: its kind in the top byte, the table it names in the
/// byte below, and its id in the low half. The kinds go in the order of the
/// cases of [`Read`], so the words sort as the reads do. `None` for a name.
#[inline]
fn pack(read: &Read) -> Option<u64> {
    let (kind, table, id): (u64, u64, u32) = match read {
        Read::Decl(id) => (0, 0, id.index()),
        Read::Body(id) => (1, 0, id.index()),
        Read::HasBody(id) => (2, 0, id.index()),
        Read::TypeCon(id) => (3, 0, id.index()),
        Read::Ctor(id) => (4, 0, id.index()),
        Read::Table(table) => (5, *table as u64, 0),
        Read::Builtin(at) => (6, 0, *at),
        Read::Derived(table, id) => (7, *table as u64, id.index()),
        Read::Name { .. } | Read::Param { .. } => return None,
    };
    Some(kind << 56 | table << 32 | u64::from(id))
}

/// The read [`pack`] made `word` of.
fn unpack(word: u64) -> Option<Read> {
    let (kind, table, id) = (word >> 56, (word >> 32) & 0xff, word as u32);
    Some(match kind {
        0 => Read::Decl(GlobalId::new(id)),
        1 => Read::Body(GlobalId::new(id)),
        2 => Read::HasBody(GlobalId::new(id)),
        3 => Read::TypeCon(TypeConId::new(id)),
        4 => Read::Ctor(CtorId::new(id)),
        5 => Read::Table(*Table::ALL.get(table as usize)?),
        6 => Read::Builtin(id),
        7 => Read::Derived(*Derived::ALL.get(table as usize)?, GlobalId::new(id)),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_reads_come_back_each_once_in_order() {
        let name = Read::Name {
            member: false,
            module: 1,
            name: "x".into(),
            answer: None,
        };
        let reads = vec![
            Read::Derived(Derived::NotBuiltin, GlobalId::new(2)),
            Read::Body(GlobalId::new(7)),
            name.clone(),
            Read::Table(Table::Roots),
            Read::Decl(GlobalId::new(u32::MAX - 1)),
            Read::Builtin(3),
            Read::Body(GlobalId::new(7)),
            Read::Ctor(CtorId::new(0)),
        ];
        let packed = Packed::new(reads.clone());
        let mut sorted = reads;
        sorted.sort();
        sorted.dedup();
        assert_eq!(packed.iter().collect::<Vec<_>>(), sorted);
        assert!(packed.contains(&name));
        assert!(packed.contains(&Read::Builtin(3)));
        assert!(!packed.contains(&Read::Builtin(4)));
        let other = Packed::new([Read::Builtin(4), Read::Builtin(3)]);
        assert_eq!(Packed::union([&packed, &other]).len(), packed.len() + 1);
    }

    #[test]
    fn a_memo_notes_again_what_it_read_where_it_answers() {
        start();
        let (answer, kept) = capture(|| {
            note(|| Read::Body(GlobalId::new(1)));
            1
        });
        let first = finish();
        assert_eq!(answer, 1);
        assert_eq!(
            first,
            vec![Read::Body(GlobalId::new(1)), Read::Table(Table::Names)]
        );
        start();
        assert!(replay(&kept));
        assert_eq!(finish(), first);
        // A memo filled with no run open knows no reads, and a run that
        // reads it fills it again.
        let (_, none) = capture(|| note(|| Read::Body(GlobalId::new(1))));
        assert!(none.is_none());
        start();
        assert!(!replay(&none));
        finish();
        assert!(replay(&none));
    }
}
