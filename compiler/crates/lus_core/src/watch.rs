//! What an elaboration read of some globals: whether each has a body and
//! what it is, and whether each is an action.
//!
//! A run that elaborates a definition ahead of the ones before it has those
//! as declarations only, with no body and the actions their types say. What
//! it made is the same as what the run in order makes only where it read
//! nothing of theirs that the run in order sees otherwise, so it notes every
//! such read here. A run in order watches nothing, and each note is then one
//! read of a flag.
//!
//! A global declared only stands for a definition whose body comes later.
//! It is evaluated as a definition is, glued to its unfolding, so that what
//! does not unfold it reads it as the run in order does; its unfolding is a
//! read, and is the global stuck.

use std::cell::{Cell, RefCell};

use crate::ids::GlobalId;

/// One read of a watched global.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Read {
    /// Whether it has a body, or the body itself, and where it was read.
    Body(GlobalId, &'static std::panic::Location<'static>),
    /// Whether it is an action, with the answer read.
    Action(GlobalId, bool),
    /// Whether it has a body, read of a declaration as yes: its definition
    /// is to give it one.
    Assumed(GlobalId),
}

/// What is known of a watched global.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Watched {
    /// Not watched.
    No,
    /// Watched, with the body it has.
    Whole,
    /// Watched, and declared only: its body comes later.
    Declared,
    /// The same, and its body is to be a function.
    DeclaredFunction,
}

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static WATCHED: RefCell<Vec<Watched>> = const { RefCell::new(Vec::new()) };
    static READS: RefCell<Vec<Read>> = const { RefCell::new(Vec::new()) };
}

/// Starts watching, with no global watched yet and no read noted.
pub fn start() {
    WATCHED.with(|watched| watched.borrow_mut().clear());
    READS.with(|reads| reads.borrow_mut().clear());
    ON.with(|on| on.set(true));
}

/// Watches a global: one declared only, or one whose body may differ from
/// the one the run in order gives it. `function` says of one declared only
/// that its value is written as a function, so its body is to be one.
///
/// # Cost
///
/// Constant, but where the table of globals grows: then linear in the
/// ids up to `id`.
pub fn watch(id: GlobalId, declared: bool, function: bool) {
    WATCHED.with(|watched| {
        let mut watched = watched.borrow_mut();
        let at = id.index() as usize;
        if watched.len() <= at {
            watched.resize(at + 1, Watched::No);
        }
        watched[at] = match (declared, function) {
            (true, true) => Watched::DeclaredFunction,
            (true, false) => Watched::Declared,
            (false, _) => Watched::Whole,
        };
    });
}

/// The reads noted since the last take, each once, in order.
///
/// # Cost
///
/// A sort of the reads noted: `n log n` in them.
pub fn take() -> Vec<Read> {
    let mut reads = READS.with(|reads| std::mem::take(&mut *reads.borrow_mut()));
    reads.sort_unstable_by_key(|read| match read {
        Read::Body(id, at) => (id.index(), at.line(), at.file()),
        Read::Action(id, answer) => (id.index(), u32::from(*answer), ""),
        Read::Assumed(id) => (id.index(), u32::MAX, ""),
    });
    reads.dedup();
    reads
}

/// Whether a body was read since the last take.
///
/// # Cost
///
/// Linear in the reads noted since the last take.
pub fn read_a_body() -> bool {
    READS.with(|reads| {
        reads
            .borrow()
            .iter()
            .any(|read| matches!(read, Read::Body(..)))
    })
}

/// Stops watching.
pub fn stop() {
    ON.with(|on| on.set(false));
}

/// Stops noting reads for a while, and keeps what is watched; gives
/// whether it was on.
pub fn pause() -> bool {
    ON.with(|on| on.replace(false))
}

/// Notes reads again, as [`pause`] gave.
pub fn resume(was: bool) {
    ON.with(|on| on.set(was));
}

/// Watches a global no more: it has the body the run in order gives it.
///
/// # Cost
///
/// Constant.
pub fn unwatch(id: GlobalId) {
    WATCHED.with(|watched| {
        if let Some(at) = watched.borrow_mut().get_mut(id.index() as usize) {
            *at = Watched::No;
        }
    });
}

fn watched(id: GlobalId) -> Watched {
    if !ON.with(Cell::get) {
        return Watched::No;
    }
    WATCHED.with(|watched| {
        watched
            .borrow()
            .get(id.index() as usize)
            .copied()
            .unwrap_or(Watched::No)
    })
}

/// Whether the global is watched and declared only: its body comes later.
#[inline]
pub fn declared_only(id: GlobalId) -> bool {
    matches!(watched(id), Watched::Declared | Watched::DeclaredFunction)
}

/// Whether the global is declared only and its body is to be a function:
/// whatever asks only whether the body is a function, or a name, reads
/// nothing more of it.
#[inline]
pub fn body_is_function(id: GlobalId) -> bool {
    watched(id) == Watched::DeclaredFunction
}

/// Whether a global with the body given has one. A global declared only
/// is to have one; that is noted, and holds where its definition gives it.
///
/// # Cost
///
/// Constant: one read of a flag when nothing is watched, and one look in
/// the table and one push of a read when the global is.
#[inline]
#[track_caller]
pub fn has_body(id: GlobalId, given: Option<crate::ids::TermId>) -> bool {
    match watched(id) {
        Watched::No => given.is_some(),
        Watched::Declared | Watched::DeclaredFunction => {
            READS.with(|reads| reads.borrow_mut().push(Read::Assumed(id)));
            true
        }
        Watched::Whole => {
            body(id);
            given.is_some()
        }
    }
}

/// Notes a read of the body of `id`, or of whether it has one.
///
/// # Cost
///
/// As [`has_body`].
#[inline]
#[track_caller]
pub fn body(id: GlobalId) {
    if watched(id) != Watched::No {
        let at = std::panic::Location::caller();
        READS.with(|reads| reads.borrow_mut().push(Read::Body(id, at)));
    }
}

/// Notes a read of whether `id` is an action.
#[inline]
pub fn action(id: GlobalId, answer: bool) {
    if watched(id) != Watched::No {
        READS.with(|reads| reads.borrow_mut().push(Read::Action(id, answer)));
    }
}

/// Notes a read of whether any global is an action: every watched global
/// is read.
///
/// # Cost
///
/// One read of a flag when nothing is watched; otherwise linear in the
/// table of globals watched.
pub fn any_action(actions: &[bool]) {
    if !ON.with(Cell::get) {
        return;
    }
    let ids: Vec<u32> = WATCHED.with(|watched| {
        watched
            .borrow()
            .iter()
            .enumerate()
            .filter(|(_, on)| **on != Watched::No)
            .filter_map(|(at, _)| u32::try_from(at).ok())
            .collect()
    });
    for at in ids {
        let answer = actions.get(at as usize).copied().unwrap_or(false);
        action(GlobalId::new(at), answer);
    }
}
