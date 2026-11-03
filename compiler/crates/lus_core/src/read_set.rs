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
//! keeps those reads ([`capture`]) and notes them again where it answers
//! ([`replay`]): a run that reads a memo filled in another run reads what
//! the memo read.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::sync::Arc;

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
}

impl Table {
    /// Every table, in the order of their tags.
    pub const ALL: [Table; 7] = [
        Table::Builtins,
        Table::Equations,
        Table::Roots,
        Table::SomeValue,
        Table::Statics,
        Table::Devices,
        Table::Actions,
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
}

impl Derived {
    /// Every table, in the order of their tags.
    pub const ALL: [Derived; 4] = [
        Derived::Closed,
        Derived::Info,
        Derived::Seen,
        Derived::NotBuiltin,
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
        }
    }
}

lus_image::image_enum!(Derived {
    0 = Closed,
    1 = Info,
    2 = Seen,
    3 = NotBuiltin,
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
    derived: [Bits; 4],
    builtins: Bits,
    /// By table, one bit each in the order of [`Table::ALL`].
    tables: u8,
    names: BTreeSet<Read>,
}

impl Noted {
    fn insert(&mut self, read: Read) {
        match read {
            Read::Decl(id) => self.decls.insert(id.index()),
            Read::Body(id) => self.bodies.insert(id.index()),
            Read::HasBody(id) => self.has.insert(id.index()),
            Read::TypeCon(id) => self.type_cons.insert(id.index()),
            Read::Ctor(id) => self.ctors.insert(id.index()),
            Read::Derived(table, id) => {
                if let Some(bits) = self.derived.get_mut(table as usize) {
                    bits.insert(id.index());
                }
            }
            Read::Builtin(at) => self.builtins.insert(at),
            Read::Table(table) => self.tables |= 1 << table as u8,
            name @ Read::Name { .. } => {
                self.names.insert(name);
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

/// The runs of a thread, and the reads a memo being filled has made.
struct Notes {
    runs: Vec<Noted>,
    /// Every read noted since the outermost [`capture`] open began, as many
    /// times as it was noted. A capture that ends keeps what it added, once
    /// each, for the captures around it.
    tape: Vec<Read>,
    /// How many captures are open.
    capturing: u32,
    /// The number of the latest run started.
    serial: u32,
}

impl Notes {
    /// What [`NOTING`] says now: whether a run notes, and whether a
    /// capture listens.
    fn state(&self) -> u8 {
        match self.runs.last() {
            Some(run) if !run.paused => NOTES | if self.capturing > 0 { TAPES } else { 0 },
            _ => 0,
        }
    }

    /// Notes `read` in the innermost run, and on the tape when a capture
    /// listens. The caller has checked that a run notes.
    fn note(&mut self, read: Read) {
        if self.capturing > 0 {
            self.tape.push(read.clone());
        }
        if let Some(run) = self.runs.last_mut() {
            run.insert(read);
        }
    }
}

/// A run notes the reads made now.
const NOTES: u8 = 1;
/// A capture keeps the reads made now on the tape.
const TAPES: u8 = 2;

thread_local! {
    /// What [`Notes::state`] gives, kept apart from the notes so that a read
    /// noted with no run open costs one load: a constant with no destructor
    /// needs no check that the thread's copy was made.
    static NOTING: Cell<u8> = const { Cell::new(0) };
    static NOTED: RefCell<Notes> = const {
        RefCell::new(Notes {
            runs: Vec::new(),
            tape: Vec::new(),
            capturing: 0,
            serial: 0,
        })
    };
}

/// Runs `change` on the notes of the thread, and sets the flag again.
fn with_notes<T>(change: impl FnOnce(&mut Notes) -> T) -> T {
    NOTED.with(|noted| {
        let mut noted = noted.borrow_mut();
        let found = change(&mut noted);
        NOTING.set(noted.state());
        found
    })
}

/// Starts noting reads, with none noted yet, inside the run open now if
/// there is one.
///
/// # Cost
///
/// One push on the runs of the thread, and one set of its flag.
pub fn start() {
    with_notes(|notes| {
        notes.serial = notes.serial.wrapping_add(1).max(1);
        notes.runs.push(Noted {
            serial: notes.serial,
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
    if NOTING.get() == 0 {
        return 0;
    }
    NOTED.with(|noted| noted.borrow().runs.last().map_or(0, |run| run.serial))
}

/// Stops every run of this thread, and forgets what they noted.
///
/// # Cost
///
/// The drop of what the runs noted.
pub fn clear() {
    with_notes(|notes| {
        notes.runs.clear();
        notes.tape.clear();
        notes.capturing = 0;
    });
}

/// How many runs are open on this thread.
pub fn depth() -> usize {
    NOTED.with(|noted| noted.borrow().runs.len())
}

/// Stops the innermost run and gives the reads it noted, each once, in
/// order. The run around it, if any, notes them too.
///
/// # Cost
///
/// Linear in the ids read and in the words of their sets, twice when a run
/// is around it.
pub fn finish() -> Vec<Read> {
    with_notes(|notes| {
        let Some(run) = notes.runs.pop() else {
            return Vec::new();
        };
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
    if NOTING.get() == 0 {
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
    NOTING.get() != 0
}

/// Notes one read, when reads are being noted.
///
/// # Cost
///
/// One load of the flag of the thread and a branch; when reads are noted,
/// `read` and a bit set, or an insert in an ordered set for a name, and a
/// push on the tape while a memo is filled.
#[inline]
pub fn note(read: impl FnOnce() -> Read) {
    if NOTING.get() != 0 {
        note_one(read());
    }
}

/// Notes one read in the run open now.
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

/// The reads a memo made to find an answer it keeps, each once, in order;
/// `None` when it was filled with no read noted, and so knows none.
pub type Kept = Option<Arc<[Read]>>;

/// The reads of a memo that read nothing: a guess that stands while the
/// answer is found, as a height of `0` stands for a global met again
/// inside its own height.
pub fn nothing() -> Kept {
    Some(Arc::from(Vec::new()))
}

/// Runs `make`, the work that fills a memo, and gives what it read, to keep
/// with the answer: `None` when no run notes reads now, so that the work
/// costs nothing more then.
///
/// # Cost
///
/// One load of the flag when no run notes. Otherwise a push on the tape of
/// each read `make` notes, and a sort of them at the end.
#[inline]
pub fn capture<T>(make: impl FnOnce() -> T) -> (T, Kept) {
    if NOTING.get() == 0 {
        return (make(), None);
    }
    let mark = with_notes(|notes| {
        notes.capturing = notes.capturing.saturating_add(1);
        notes.tape.len()
    });
    let made = make();
    let kept = with_notes(|notes| {
        notes.capturing = notes.capturing.saturating_sub(1);
        let mut reads: Vec<Read> = notes.tape.drain(mark.min(notes.tape.len())..).collect();
        reads.sort();
        reads.dedup();
        if notes.capturing > 0 {
            notes.tape.extend(reads.iter().cloned());
        }
        Arc::from(reads)
    });
    (made, Some(kept))
}

/// Notes again the reads a memo kept, where it answers: true when the
/// answer may be used, which is when no run notes or the memo knows its
/// reads. A memo that answers false is filled again by its caller, under
/// [`capture`], and keeps the reads then.
///
/// # Cost
///
/// One load of the flag when no run notes; otherwise one note for each
/// read kept.
#[inline]
pub fn replay(kept: &Kept) -> bool {
    if NOTING.get() == 0 {
        return true;
    }
    match kept {
        Some(reads) => {
            note_all(reads);
            true
        }
        None => false,
    }
}

/// An answer kept once, with the reads that found it, which a read of the
/// answer notes again.
#[derive(Clone, Debug)]
pub struct Memo<T> {
    answer: std::sync::OnceLock<T>,
    reads: std::sync::OnceLock<Arc<[Read]>>,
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
    /// The answer, with its reads noted again; `None` when there is none,
    /// or when a run notes and the reads that found it are not known.
    ///
    /// # Cost
    ///
    /// A look at the answer and a load of the flag; when a run notes, one
    /// note for each read kept.
    #[inline]
    pub fn get(&self) -> Option<&T> {
        let answer = self.answer.get()?;
        if NOTING.get() == 0 {
            return Some(answer);
        }
        note_all(self.reads.get()?);
        Some(answer)
    }

    /// Keeps `answer` and the reads that found it. An answer kept already
    /// stays, and takes the reads if it had none.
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
        Read::Name { .. } => return None,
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
        assert_eq!(first, vec![Read::Body(GlobalId::new(1))]);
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
