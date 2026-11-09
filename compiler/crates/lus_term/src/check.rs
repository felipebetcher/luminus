//! What the passes of the checker inferred about a run, which the kernel
//! checks and the backend reads, and the errors of a rule as the checker
//! and the kernel report them. The passes are `lus_core::check`.

use crate::ids::{CtorId, GlobalId, Mark, Name, Origin, TermId, TypeConId};

/// What the passes inferred about a run. Each list is indexed by the id its
/// comment names, and a pass grows it to the ids it has seen.
///
/// # Invariants
///
/// Each list is indexed by an id of the program and may be shorter than the
/// number of ids until a pass grows it; a pass never shrinks a list.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct CheckInfo {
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

// ---- the errors of a rule ----------------------------------------------------------

/// Which row of `lang.md` section 8 an error of a pass is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CheckCode {
    /// LUS2018: a mark that is missing or says nothing. A binder of a type of
    /// class `linear` or `tracked` in a `ghost function` writes its `ghost`, and a
    /// function that its result erases already is not written `ghost function`.
    MarkMissing,
    /// LUS2018: what is chosen at compile time stands on no definition. A
    /// key, a `Type` binder or a binder of a family of types of a lambda or
    /// a local function that runs, and a binder or a result in the program
    /// whose type holds a function type with one (`lang.md` 2.15).
    ChosenOnNoDefinition,
    /// LUS2038: an address of what is no place: a field that is erased or
    /// a token, a value of a type that is not in the program.
    NoPlace,
    /// LUS3002: a token does not hold the content that is asked of it.
    ContentDiffers,
    /// LUS4001: usage does not match the class of the type.
    Usage,
    /// LUS4002: an erased definition is used at runtime, or a `ghost function`
    /// is used as a value there.
    ErasedDefinitionAtRuntime,
    /// LUS4003: a runtime match on an erased value.
    RuntimeMatchOnErased,
    /// LUS4004: a lambda or a local function captures a runtime variable.
    CapturesARuntimeVariable,
    /// LUS4005: a read of a cell that is not full, a write over a full `linear`,
    /// or a write to a field of a record that is not full.
    CellNotFull,
    /// LUS4006: a cell dies, or is forgotten, holding a `linear` content.
    CellCannotDie,
    /// LUS4019: an access is not whole where part 1 is asked, or a content
    /// that holds a token with no part is cut below part 1.
    AccessNotWhole,
    /// LUS4021: a call that is no term stands where no code is: in a type,
    /// in an erased position, in an erased function.
    ActionNotInCode,
    /// LUS4022: the access to a record is cut or mended, or a fact read
    /// through its field, where its constructor is not visible.
    OpenedOutsideItsModule,
    /// LUS4024: something that runs, past one atomic instruction, while an
    /// `.Atomic` or a `.Sequential` invariant is open.
    MoreThanOneInstruction,
    /// LUS4026: an order that its atomic instruction does not admit.
    OrderNotAdmitted,
    /// LUS4028: a lambda captures a fact that is not objective.
    CapturesAFact,
    /// LUS4029: an instruction that the `.Sequential(cells)` invariant open
    /// around it does not admit.
    NotOfSequentialInvariant,
    /// LUS5001: recursion is not structural.
    NotStructural,
    /// LUS5002: the loop name is not in tail position.
    NotInTailPosition,
    /// LUS5003: something that may not end is in an erased position.
    MayNotEndInErasedPosition,
    /// LUS5004: a type mentions itself where it is not strictly positive.
    NotStrictlyPositive,
    /// LUS6001: a `ghost function` written to run handles a value with a size.
    HandlesAValueWithASize,
    /// LUS6004: a definition of a cycle gives an instance binder an argument
    /// that grows from a binder it reaches again (`lang.md` 2.15).
    GrowsAlongACycle,
    /// LUS6008: a call gives `Type` binders of its callee types of class
    /// `ghost` that erase what the generic body reads or matches on
    /// (`lang.md` 5).
    ErasedAtInstance,
}

impl CheckCode {
    /// The number of the code, as `lang.md` section 8 and `lus_diag` have it.
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the code.
    pub fn number(self) -> u16 {
        match self {
            CheckCode::MarkMissing | CheckCode::ChosenOnNoDefinition => 2018,
            CheckCode::NoPlace => 2038,
            CheckCode::ContentDiffers => 3002,
            CheckCode::Usage => 4001,
            CheckCode::ErasedDefinitionAtRuntime => 4002,
            CheckCode::RuntimeMatchOnErased => 4003,
            CheckCode::CapturesARuntimeVariable => 4004,
            CheckCode::CellNotFull => 4005,
            CheckCode::CellCannotDie => 4006,
            CheckCode::AccessNotWhole => 4019,
            CheckCode::ActionNotInCode => 4021,
            CheckCode::OpenedOutsideItsModule => 4022,
            CheckCode::MoreThanOneInstruction => 4024,
            CheckCode::OrderNotAdmitted => 4026,
            CheckCode::CapturesAFact => 4028,
            CheckCode::NotOfSequentialInvariant => 4029,
            CheckCode::NotStructural => 5001,
            CheckCode::NotInTailPosition => 5002,
            CheckCode::MayNotEndInErasedPosition => 5003,
            CheckCode::NotStrictlyPositive => 5004,
            CheckCode::HandlesAValueWithASize => 6001,
            CheckCode::GrowsAlongACycle => 6004,
            CheckCode::ErasedAtInstance => 6008,
        }
    }
}

/// One piece of what an error shows. The core cannot print a name or a term
/// for a reader, so it hands over the thing itself.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Datum {
    /// Words the pass chose: a rule that failed, a reason.
    Text(&'static str),
    /// A count: how many uses, which argument.
    Count(u64),
    /// A class, as the mark of the same digit.
    Mark(Mark),
    /// A name of a binder, a field or a definition.
    Name(Name),
    /// A path: the name of a variable and the fields after it.
    Path(Name, Vec<Name>),
    /// A definition.
    Global(GlobalId),
    /// A type former.
    TypeCon(TypeConId),
    /// A term, to be printed under the names of the place of the error.
    Term(TermId),
    /// A local of the scope a term stands in, by its level: shown by its
    /// name, read where that term stands (with [`CheckError::under`] binders
    /// around it).
    Local(TermId, u32),
    /// Why a type has a size (`lang.md` 3.3).
    Size(Box<SizeReason>),
}

/// An error of a pass. `data` is what `lang.md` section 8 says the code
/// shows, by key, in the order it is to be shown; `related` is other places
/// the message points at, each with what it is.
///
/// # Invariants
///
/// `data` is in the order the diagnostic shows it. An error built with
/// [`CheckError::new`] has no data, no related place, no note, and neither
/// `scope` nor `under`; the builders below add one each.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CheckError {
    /// Where the error stands.
    pub origin: Origin,
    /// Which error it is.
    pub code: CheckCode,
    /// What it shows.
    pub data: Vec<(&'static str, Datum)>,
    /// Other places it points at.
    pub related: Vec<(Origin, &'static str)>,
    /// Notes of the pass, in order.
    pub notes: Vec<&'static str>,
    /// The scope the error is met at the end of, when that is not where it
    /// stands: a value used no time stands where it is bound, and the pass
    /// meets that when it leaves the term the value is in scope over
    /// (`lang.md` section 8).
    pub scope: Option<TermId>,
    /// How many binders the terms it shows stand under, from the root of
    /// the definition, when the pass knows. One node may stand in two
    /// places, and this says which of them the error is about.
    pub under: Option<u32>,
}

impl CheckError {
    /// An error with nothing to show yet.
    ///
    /// # Cost
    ///
    /// Constant: it builds six empty vectors and options, and allocates
    /// nothing.
    pub fn new(origin: Origin, code: CheckCode) -> CheckError {
        CheckError {
            origin,
            code,
            data: Vec::new(),
            related: Vec::new(),
            notes: Vec::new(),
            scope: None,
            under: None,
        }
    }

    /// Says how many binders the terms it shows stand under.
    pub fn under(mut self, depth: u32) -> CheckError {
        self.under = Some(depth);
        self
    }

    /// Says which scope the error is met at the end of.
    pub fn met_after(mut self, scope: TermId) -> CheckError {
        self.scope = Some(scope);
        self
    }

    /// Adds one thing the error shows.
    pub fn with(mut self, key: &'static str, datum: Datum) -> CheckError {
        self.data.push((key, datum));
        self
    }

    /// Adds a place the error points at.
    pub fn at(mut self, origin: Origin, what: &'static str) -> CheckError {
        self.related.push((origin, what));
        self
    }

    /// Adds a note.
    pub fn note(mut self, note: &'static str) -> CheckError {
        self.notes.push(note);
        self
    }
}

/// One way a type has a size. It is what LUS3003 and LUS6001 show, so it
/// carries the field or the two constructors that the rows of `lang.md`
/// section 8 name.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SizeReason {
    /// A declared type in the backend's table, which gives it a layout.
    Extern(GlobalId),
    /// A function type.
    FunctionType,
    /// A runtime field whose type has a size.
    Field(Box<SizedField>),
    /// Two constructors whose result types unify or may unify, so a tag tells
    /// them apart.
    TwoCtors(Box<UnifyingCtors>),
    /// Nothing the rules of `lang.md` 3.3 read: a variable, a stuck term, a
    /// metavariable. A type that is not known to have no size has one.
    Unknown,
}

/// The runtime field that has a size, and why its own type has one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SizedField {
    /// The constructor it belongs to, or `None` for a field of a tuple type.
    pub ctor: Option<CtorId>,
    /// Its place among the fields, from zero.
    pub field: u32,
    /// Its name.
    pub name: Name,
    /// Why the type of the field has a size.
    pub why: SizeReason,
}

/// The two constructors that a value of the type would need a tag to tell
/// apart.
#[derive(Clone, Debug)]
pub struct UnifyingCtors {
    /// The one declared first.
    pub first: CtorId,
    /// The one declared after it.
    pub second: CtorId,
    /// The equation that was left open, when the answer was "may unify"
    /// (`lang.md` 3.3), its two sides as terms over the fields of both
    /// constructors, quoted where the question was asked: an error outlives
    /// the values of its definition. `None` when the two results unify
    /// outright.
    pub equation: Option<(TermId, TermId)>,
}

/// Two answers are the same when they name the same two constructors and
/// both left an equation open or neither did. A value has no equality of its
/// own: conversion is what compares two of them, and it needs a context.
impl PartialEq for UnifyingCtors {
    fn eq(&self, other: &UnifyingCtors) -> bool {
        self.first == other.first
            && self.second == other.second
            && self.equation.is_some() == other.equation.is_some()
    }
}

impl Eq for UnifyingCtors {}
