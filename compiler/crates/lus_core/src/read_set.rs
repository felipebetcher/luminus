//! What the elaboration of one top-level item read of the items before it.
//!
//! A run started with [`start`] notes every read of a global, a type former,
//! a constructor, a builtin, a table of the signature or a name of the top
//! level, until [`finish`]. A run that is not watched pays one read of a
//! flag at each place a read is noted. A read is noted once however often
//! it is made: the reads of the declarations, bodies, type formers and
//! constructors are bits by id.
//!
//! Runs nest: a [`start`] inside a run begins one that notes the reads of a
//! part, such as one decided hole, and its [`finish`] gives them and notes
//! them in the run around it too, since the whole read what its part read.
//! Each thread notes its own reads.

use std::cell::RefCell;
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
        /// The text of the name.
        name: String,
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
}

impl Derived {
    /// Every table, in the order of their tags.
    pub const ALL: [Derived; 3] = [Derived::Closed, Derived::Info, Derived::Seen];

    /// The name a log of reads gives the table.
    pub fn name(self) -> &'static str {
        match self {
            Derived::Closed => "closed",
            Derived::Info => "info",
            Derived::Seen => "seen",
        }
    }
}

lus_image::image_enum!(Derived {
    0 = Closed,
    1 = Info,
    2 = Seen,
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
    /// True while [`pause`] holds the notes back.
    paused: bool,
    decls: Bits,
    bodies: Bits,
    has: Bits,
    type_cons: Bits,
    ctors: Bits,
    /// By table, in the order of [`Derived::ALL`].
    derived: [Bits; 3],
    builtins: Bits,
    /// By table, one bit each in the order of [`Table::ALL`].
    tables: u8,
    names: BTreeSet<Read>,
}

thread_local! {
    static NOTED: RefCell<Vec<Noted>> = const { RefCell::new(Vec::new()) };
}

/// Starts noting reads, with none noted yet, inside the run open now if
/// there is one.
pub fn start() {
    NOTED.with(|noted| noted.borrow_mut().push(Noted::default()));
}

/// Stops every run of this thread, and forgets what they noted.
pub fn clear() {
    NOTED.with(|noted| noted.borrow_mut().clear());
}

/// How many runs are open on this thread.
pub fn depth() -> usize {
    NOTED.with(|noted| noted.borrow().len())
}

/// Stops the innermost run and gives the reads it noted, each once, in
/// order. The run around it, if any, notes them too.
///
/// # Cost
///
/// Linear in the ids read and in the words of their sets, twice when a run
/// is around it.
pub fn finish() -> Vec<Read> {
    let reads = finish_alone();
    let around = NOTED.with(|noted| !noted.borrow().is_empty());
    if around {
        for read in &reads {
            note(|| read.clone());
        }
    }
    reads
}

/// Notes in the innermost run reads noted elsewhere, such as those an
/// entry recorded for a part this run takes in place of doing it.
pub fn note_all(reads: &[Read]) {
    for read in reads {
        note(|| read.clone());
    }
}

/// Stops the innermost run and gives its reads, without noting them in the
/// run around it.
fn finish_alone() -> Vec<Read> {
    let Some(mut noted) = NOTED.with(|noted| noted.borrow_mut().pop()) else {
        return Vec::new();
    };
    let mut reads: Vec<Read> = Vec::new();
    reads.extend(
        noted
            .decls
            .take()
            .into_iter()
            .map(|at| Read::Decl(GlobalId::new(at))),
    );
    reads.extend(
        noted
            .bodies
            .take()
            .into_iter()
            .map(|at| Read::Body(GlobalId::new(at))),
    );
    reads.extend(
        noted
            .has
            .take()
            .into_iter()
            .map(|at| Read::HasBody(GlobalId::new(at))),
    );
    reads.extend(
        noted
            .type_cons
            .take()
            .into_iter()
            .map(|at| Read::TypeCon(TypeConId::new(at))),
    );
    reads.extend(
        noted
            .ctors
            .take()
            .into_iter()
            .map(|at| Read::Ctor(CtorId::new(at))),
    );
    for (table, bits) in Derived::ALL.into_iter().zip(&mut noted.derived) {
        reads.extend(
            bits.take()
                .into_iter()
                .map(|at| Read::Derived(table, GlobalId::new(at))),
        );
    }
    reads.extend(noted.builtins.take().into_iter().map(Read::Builtin));
    reads.extend(
        Table::ALL
            .into_iter()
            .filter(|table| noted.tables & (1 << *table as u8) != 0)
            .map(Read::Table),
    );
    reads.extend(std::mem::take(&mut noted.names));
    reads.sort();
    reads
}

/// Whether reads are being noted.
#[inline]
pub fn on() -> bool {
    NOTED.with(|noted| noted.borrow().last().is_some_and(|noted| !noted.paused))
}

/// Notes one read, when reads are being noted.
///
/// # Cost
///
/// One read of a flag; when reads are noted, `read` and a bit set, or an
/// insert in an ordered set for a name.
#[inline]
pub fn note(read: impl FnOnce() -> Read) {
    NOTED.with(|noted| {
        if let Some(noted) = noted.borrow_mut().last_mut()
            && !noted.paused
        {
            {
                match read() {
                    Read::Decl(id) => noted.decls.insert(id.index()),
                    Read::Body(id) => noted.bodies.insert(id.index()),
                    Read::HasBody(id) => noted.has.insert(id.index()),
                    Read::TypeCon(id) => noted.type_cons.insert(id.index()),
                    Read::Ctor(id) => noted.ctors.insert(id.index()),
                    Read::Derived(table, id) => {
                        if let Some(bits) = noted.derived.get_mut(table as usize) {
                            bits.insert(id.index());
                        }
                    }
                    Read::Builtin(at) => noted.builtins.insert(at),
                    Read::Table(table) => noted.tables |= 1 << table as u8,
                    name @ Read::Name { .. } => {
                        noted.names.insert(name);
                    }
                }
            }
        }
    });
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
    NOTED.with(|noted| match noted.borrow_mut().last_mut() {
        Some(noted) => !std::mem::replace(&mut noted.paused, true),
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
        NOTED.with(|noted| {
            if let Some(noted) = noted.borrow_mut().last_mut() {
                noted.paused = false;
            }
        });
    }
}
