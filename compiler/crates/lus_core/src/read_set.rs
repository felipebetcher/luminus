//! What the elaboration of one top-level item read of the items before it.
//!
//! A run started with [`start`] notes every read of a global, a type former,
//! a constructor, a builtin, a table of the signature or a name of the top
//! level, until [`finish`]. A run that is not watched pays one read of a
//! flag at each place a read is noted.

use std::cell::{Cell, RefCell};

use crate::ids::{CtorId, GlobalId, TypeConId};

/// One read of what an earlier item made.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Read {
    /// The declaration of a global: its type, its kind and its flags.
    Decl(GlobalId),
    /// The declaration of a global read by `Signature::global`, with the
    /// file and line that asked: a place that goes on to read the body is
    /// told apart from one that reads the type alone.
    DeclAt(GlobalId, &'static str, u32),
    /// The body of a global.
    Body(GlobalId),
    /// Whether a global has a body, with the answer read.
    HasBody(GlobalId, bool),
    /// A type former, with its parameters, indices and constructors.
    TypeCon(TypeConId),
    /// A constructor, with its fields.
    Ctor(CtorId),
    /// A whole table of the signature or of the run.
    Table(&'static str),
    /// What a table of the run derives about a global, such as whether it
    /// may not end: the reader depends on the answer, not on what the table
    /// read to find it.
    Derived(&'static str, GlobalId),
    /// A name of the top level looked up in a module: the module, the name,
    /// and what it reached as the module and place of an item, or a module.
    Name {
        /// The module the name was looked up from, or in.
        module: u32,
        /// The text of the name.
        name: String,
        /// What it reached.
        answer: Option<(u32, u32)>,
    },
}

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static READS: RefCell<Vec<Read>> = const { RefCell::new(Vec::new()) };
}

/// Starts noting reads, with none noted yet.
pub fn start() {
    READS.with(|reads| reads.borrow_mut().clear());
    ON.with(|on| on.set(true));
}

/// Stops noting reads and gives those noted since [`start`], each once, in
/// order.
///
/// # Cost
///
/// A sort of the reads noted: `n log n` in their number.
pub fn finish() -> Vec<Read> {
    ON.with(|on| on.set(false));
    let mut reads = READS.with(|reads| std::mem::take(&mut *reads.borrow_mut()));
    reads.sort();
    reads.dedup();
    reads
}

/// Whether reads are being noted.
#[inline]
pub fn on() -> bool {
    ON.with(Cell::get)
}

/// Notes one read, when reads are being noted.
///
/// # Cost
///
/// One read of a flag; when reads are noted, `read` and a push.
#[inline]
pub fn note(read: impl FnOnce() -> Read) {
    if on() {
        let read = read();
        READS.with(|reads| reads.borrow_mut().push(read));
    }
}

/// Notes a read of the body of `id`.
#[inline]
pub fn body(id: GlobalId) {
    note(|| Read::Body(id));
}

/// Notes a read of whether `id` has a body, and gives `body` back.
#[inline]
pub fn has_body<T: Copy>(id: GlobalId, body: Option<T>) -> Option<T> {
    note(|| Read::HasBody(id, body.is_some()));
    body
}

/// Stops noting reads for a while, and gives back whether they were noted.
pub fn pause() -> bool {
    ON.with(|on| on.replace(false))
}

/// Notes reads again if `was`, as [`pause`] gave it.
pub fn resume(was: bool) {
    ON.with(|on| on.set(was));
}
