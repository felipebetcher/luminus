//! What the elaboration of one top-level item read of the items before it.
//!
//! A run started with [`start`] notes every read of a global, a type former,
//! a constructor, a builtin, a table of the signature or a name of the top
//! level, until [`finish`]. A run that is not watched pays one read of a
//! flag at each place a read is noted. A read is noted once however often
//! it is made: the reads of the declarations, bodies, type formers and
//! constructors are bits by id.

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
    Table(&'static str),
    /// What the library declared for a name of the table of builtins, by
    /// the place of the name in the table.
    Builtin(u32),
    /// What a table of the run derives about a global, such as whether it
    /// may not end: the reader depends on the answer, not on what the table
    /// read to find it.
    Derived(&'static str, GlobalId),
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
    closed: Bits,
    builtins: Bits,
    rest: BTreeSet<Read>,
}

thread_local! {
    static NOTED: RefCell<Option<Noted>> = const { RefCell::new(None) };
}

/// Starts noting reads, with none noted yet.
pub fn start() {
    NOTED.with(|noted| *noted.borrow_mut() = Some(Noted::default()));
}

/// Stops noting reads and gives those noted since [`start`], each once, in
/// order.
///
/// # Cost
///
/// Linear in the ids read and in the words of their sets.
pub fn finish() -> Vec<Read> {
    let Some(mut noted) = NOTED.with(|noted| noted.borrow_mut().take()) else {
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
    reads.extend(
        noted
            .closed
            .take()
            .into_iter()
            .map(|at| Read::Derived("closed", GlobalId::new(at))),
    );
    reads.extend(noted.builtins.take().into_iter().map(Read::Builtin));
    reads.extend(std::mem::take(&mut noted.rest));
    reads.sort();
    reads
}

/// Whether reads are being noted.
#[inline]
pub fn on() -> bool {
    NOTED.with(|noted| noted.borrow().as_ref().is_some_and(|noted| !noted.paused))
}

/// Notes one read, when reads are being noted.
///
/// # Cost
///
/// One read of a flag; when reads are noted, `read` and a bit set, or an
/// insert in an ordered set for a table or a name.
#[inline]
pub fn note(read: impl FnOnce() -> Read) {
    NOTED.with(|noted| {
        if let Some(noted) = noted.borrow_mut().as_mut()
            && !noted.paused
        {
            {
                match read() {
                    Read::Decl(id) => noted.decls.insert(id.index()),
                    Read::Body(id) => noted.bodies.insert(id.index()),
                    Read::HasBody(id) => noted.has.insert(id.index()),
                    Read::TypeCon(id) => noted.type_cons.insert(id.index()),
                    Read::Ctor(id) => noted.ctors.insert(id.index()),
                    Read::Derived("closed", id) => noted.closed.insert(id.index()),
                    Read::Builtin(at) => noted.builtins.insert(at),
                    other => {
                        noted.rest.insert(other);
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
    NOTED.with(|noted| match noted.borrow_mut().as_mut() {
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
            if let Some(noted) = noted.borrow_mut().as_mut() {
                noted.paused = false;
            }
        });
    }
}
