//! What the passes of the checker inferred about a run, which the kernel
//! checks and the backend reads. The passes are `lus_core::check`.

use crate::ids::{CtorId, FixId, GlobalId, LetId, Mark, TypeConId};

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
}

/// The bit of [`CheckInfo::holds_endless`] that counts every field of a
/// record: what mentions the record may run any of them where code runs.
pub const HOLDS_ALL: u8 = 1;

/// The bit of [`CheckInfo::holds_endless`] that leaves out the fields only
/// code that runs calls: what an erased position or a `constant` reads.
pub const HOLDS_ENDING: u8 = 2;

impl CheckInfo {
    /// The hash of what the tables say of the global `id`: its kind,
    /// whether it may not end and what record of it holds what may not
    /// end, each with whether the table reaches it. Two
    /// runs whose tables say the same of a global give it the same hash,
    /// whatever its id.
    ///
    /// # Cost
    ///
    /// Three lookups and one hash of a few bytes.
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
        hasher.finish_hash()
    }
}

impl CheckInfo {
    /// The hash of what the tables say of the binding `id`: its mark, with
    /// whether the table reaches it. The kernel reads it where it checks the
    /// global whose body holds the binding (`crate::identity`).
    ///
    /// # Cost
    ///
    /// One lookup and one hash of a few bytes.
    pub fn let_hash(&self, id: LetId) -> lus_image::hash::Hash {
        let mut hasher = lus_image::hash::Hasher::new("luminus info let");
        hasher.of(&self.let_marks.get(id.index() as usize));
        hasher.finish_hash()
    }

    /// The hash of what the tables say of the local function or loop `id`:
    /// the marks of its state.
    ///
    /// # Cost
    ///
    /// One lookup and one hash of its marks.
    pub fn fix_hash(&self, id: FixId) -> lus_image::hash::Hash {
        let mut hasher = lus_image::hash::Hasher::new("luminus info fix");
        hasher.of(&self.loop_marks.get(id.index() as usize));
        hasher.finish_hash()
    }

    /// The hash of what the tables say of the constructor `id`: the fields
    /// only code that runs calls.
    ///
    /// # Cost
    ///
    /// One lookup and one hash of its list.
    pub fn ctor_hash(&self, id: CtorId) -> lus_image::hash::Hash {
        let mut hasher = lus_image::hash::Hasher::new("luminus info ctor");
        hasher.of(&self.code_only.get(id.index() as usize));
        hasher.finish_hash()
    }

    /// The hash of what the tables say of the type former `id`: its
    /// parameters used only strictly positively.
    ///
    /// # Cost
    ///
    /// One lookup and one hash of its list.
    pub fn type_con_hash(&self, id: TypeConId) -> lus_image::hash::Hash {
        let mut hasher = lus_image::hash::Hasher::new("luminus info type former");
        hasher.of(&self.positive_params.get(id.index() as usize));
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
