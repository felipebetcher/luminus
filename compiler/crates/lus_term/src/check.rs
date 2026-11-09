//! What the passes of the checker inferred about a run, which the kernel
//! checks and the backend reads. The passes are `lus_core::check`.

use crate::ids::{GlobalId, Mark, Origin};

/// What the passes inferred about a run. Each list is indexed by the id its
/// comment names, and a pass grows it to the ids it has seen.
///
/// # Invariants
///
/// Each list is indexed by an id of the program and may be shorter than the
/// number of ids until a pass grows it; a pass never shrinks a list.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct CheckInfo {
    /// The class of each `Let`, by `LetId`, as the mark it stands for: the
    /// class of its type, and `linear` for a binding of class `ghost` whose value may
    /// not end, which runs all the same (`lang.md` 2.8).
    pub let_marks: Vec<Mark>,
    /// The classes of the state of each loop, by `FixId`, as the marks they
    /// stand for. Empty for a function.
    pub loop_marks: Vec<Vec<Mark>>,
    /// The kind of each global, by `GlobalId`: whether it only works erased,
    /// is tracked, or runs (`lang.md` 1.2).
    pub erased: Vec<Kind>,
    /// Whether each global may not end, by `GlobalId`.
    pub may_not_end: Vec<bool>,
    /// Whether each global is a record that holds what may not end, by
    /// `GlobalId`: a constructor applied or a tuple, through the globals it
    /// is an alias of, with a field that names a definition that may not
    /// end or holds another such record (`lang.md` 2.8). Bit
    /// [`HOLDS_ALL`] counts every field; bit [`HOLDS_ENDING`] leaves out
    /// the fields only code that runs calls. A global the table does not
    /// reach holds nothing.
    pub holds_endless: Vec<u8>,
    /// For each constructor, by `CtorId`, whether each of its fields is
    /// declared of a function type that runs and takes or gives a value used
    /// once: only code that runs calls through it (rule 6 of `lang.md` 1.3),
    /// so a definition that may not end held there never runs where code
    /// has to end (`lang.md` 2.8). A constructor the table does not reach
    /// has no such field.
    pub code_only: Vec<Vec<bool>>,
    /// For each type former, by `TypeConId`, whether each of its parameters is
    /// only used strictly positively.
    pub positive_params: Vec<Vec<bool>>,
    /// For each definition that runs, by `GlobalId`, the sets of its `Type`
    /// binders that, all given types of class `ghost`, erase a value its body
    /// reads or matches on in the program, through the calls it makes too
    /// (`lang.md` 5, LUS6008). Each set is minimal. A call that gives every
    /// binder of one set such a type is refused. A definition the table does
    /// not reach has none.
    pub held: Vec<Vec<Held>>,
}

/// A set of `Type` binders of a definition that, all given types of class
/// `ghost` at an instance, erase what the body reads or matches on there
/// (`lang.md` 5).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Held {
    /// The places of the binders in the definition's signature, counted
    /// from zero, in order.
    pub binders: Vec<u32>,
    /// Where the read or the `match` stands, in this definition or in one
    /// it calls.
    pub origin: Origin,
    /// True for a `match` that reads a tag, false for a read.
    pub matched: bool,
}

/// The bit of [`CheckInfo::holds_endless`] that counts every field of a
/// record: what mentions the record may run any of them where code runs.
pub const HOLDS_ALL: u8 = 1;

/// The bit of [`CheckInfo::holds_endless`] that leaves out the fields only
/// code that runs calls: what an erased position or a `constant` reads.
pub const HOLDS_ENDING: u8 = 2;

impl CheckInfo {
    /// The hash of what the tables say of the global `id`: its kind,
    /// whether it may not end, what record of it holds what may not end,
    /// each with whether the table reaches it, and its sets of `held`. Two
    /// runs whose tables say the same of a global give it the same hash,
    /// whatever its id.
    ///
    /// # Cost
    ///
    /// Four lookups and one hash of a few bytes and of the sets of `held`.
    pub fn global_hash(&self, id: GlobalId) -> lus_image::hash::Hash {
        let at = id.index() as usize;
        let mut hasher = lus_image::hash::Hasher::new("luminus cache 1 info");
        match self.erased.get(at) {
            None => hasher.u8(0),
            Some(Kind::Runs) => hasher.u8(1),
            Some(Kind::Tracked) => hasher.u8(2),
            Some(Kind::Erased) => hasher.u8(3),
        };
        match self.may_not_end.get(at) {
            None => hasher.u8(0),
            Some(false) => hasher.u8(1),
            Some(true) => hasher.u8(2),
        };
        match self.holds_endless.get(at) {
            None => hasher.u8(0),
            Some(bits) => hasher.u8(bits.saturating_add(1)),
        };
        // What a caller is refused by: the sets, not where they stand.
        let held = self.held.get(at).map_or(&[][..], Vec::as_slice);
        hasher.u64(held.len() as u64);
        for set in held {
            hasher.u64(set.binders.len() as u64);
            for place in &set.binders {
                hasher.u64(u64::from(*place));
            }
            hasher.u8(u8::from(set.matched));
        }
        hasher.finish_hash()
    }
}

/// The three kinds of a definition (`lang.md` 1.2).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Kind {
    /// It runs: it has code, and its uses are counted.
    #[default]
    Runs,
    /// It is tracked: it emits no code and counts its tokens.
    Tracked,
    /// It is erased: it only works erased, and counts nothing.
    Erased,
}

lus_image::image_enum!(Kind { 0 = Runs, 1 = Tracked, 2 = Erased });
