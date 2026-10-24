//! The passes over the core: typing of terms, positivity, recursion,
//! what may not end, actions, usage, erased definitions, the built-in forms
//! of memory, and what stands while an atomic invariant is open.
//!
//! A pass reads core terms and nothing else, and never changes one. What it
//! infers goes into [`CheckInfo`]. What it refuses is a [`CheckError`], which
//! is data: `lus_elab` knows spans and names and makes the diagnostic.

pub mod action;
pub mod alias;
pub mod atomic;
mod chosen;
pub mod closed;
pub mod count;
pub mod ends;
pub mod erased;
mod function_type;
pub mod nosize;
pub mod order;
pub mod positivity;
pub mod recursion;
pub mod tokens;
pub mod typing;
pub mod usage;

use crate::ids::{GlobalId, Mark, Name, Origin, TermId, TypeConId};
use nosize::SizeReason;

/// What the passes inferred about a run. Each list is indexed by the id its
/// comment names, and a pass grows it to the ids it has seen.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct CheckInfo {
    /// The class of each `Let`, by `LetId`, as the mark it stands for: the
    /// class of its type, and `1` for a binding of class `0` whose value may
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
    /// For each type former, by `TypeConId`, whether each of its parameters is
    /// only used strictly positively.
    pub positive_params: Vec<Vec<bool>>,
    /// What each function refuses of the orders it gives an atomic
    /// instruction, at each value of its keys it was called with
    /// (`lang.md` 4.10).
    pub orders: order::Orders,
}

/// The least table over one group of globals, a cycle of forward
/// declarations or one definition, for a fact that a member has when what
/// its body mentions has it: what may not end (`lang.md` 2.8), an action
/// (rule 6 of `lang.md` 1.3), an erased definition (`lang.md` 1.2), what
/// never reduces (`lang.md` 2.15). A mention of a member that gains the fact
/// may make another gain it, so each member that has not got it is read
/// again, with the table as it stands, until a round changes nothing.
///
/// `settled` says of a member, by its place in the group, that it has the
/// fact or never gets it, so it is not read again; `grows` reads one and
/// says whether its answer grew. An answer only grows, so a round that
/// changes something grows one answer at least, and the rounds end.
pub(crate) fn close_over_group<T, E>(
    table: &mut T,
    members: usize,
    settled: impl Fn(&T, usize) -> bool,
    mut grows: impl FnMut(&mut T, usize) -> Result<bool, E>,
) -> Result<(), E> {
    loop {
        let mut changed = false;
        for at in 0..members {
            if settled(table, at) {
                continue;
            }
            changed = grows(table, at)? || changed;
        }
        if !changed {
            return Ok(());
        }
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

/// Which row of `lang.md` section 8 an error of a pass is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CheckCode {
    /// LUS2018: a mark that is missing or says nothing. A binder of a type of
    /// class `1` or `tracked` in a `0 function` writes its `0`, and a
    /// function that its result erases already is not written `0 function`.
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
    /// LUS4002: an erased definition is used at runtime, or a `0 function`
    /// is used as a value there.
    ErasedDefinitionAtRuntime,
    /// LUS4003: a runtime match on an erased value.
    RuntimeMatchOnErased,
    /// LUS4004: a lambda or a local function captures a runtime variable.
    CapturesARuntimeVariable,
    /// LUS4005: a read of a cell that is not full, a write over a full `1`,
    /// or a write to a field of a record that is not full.
    CellNotFull,
    /// LUS4006: a cell dies, or is forgotten, holding a `1` content.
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
    /// LUS6001: a `0 function` written to run handles a value with a size.
    HandlesAValueWithASize,
}

impl CheckCode {
    /// The number of the code, as `lang.md` section 8 and `lus_diag` have it.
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
    /// Why a type has a size (`lang.md` 3.3).
    Size(Box<SizeReason>),
}

/// An error of a pass. `data` is what `lang.md` section 8 says the code
/// shows, by key, in the order it is to be shown; `related` is other places
/// the message points at, each with what it is.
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
}

impl CheckError {
    /// An error with nothing to show yet.
    pub fn new(origin: Origin, code: CheckCode) -> CheckError {
        CheckError {
            origin,
            code,
            data: Vec::new(),
            related: Vec::new(),
            notes: Vec::new(),
            scope: None,
        }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_code_has_the_number_of_its_row() {
        assert_eq!(CheckCode::MarkMissing.number(), 2018);
        assert_eq!(CheckCode::ChosenOnNoDefinition.number(), 2018);
        assert_eq!(CheckCode::Usage.number(), 4001);
        assert_eq!(CheckCode::CapturesARuntimeVariable.number(), 4004);
        assert_eq!(CheckCode::NoPlace.number(), 2038);
        assert_eq!(CheckCode::ContentDiffers.number(), 3002);
        assert_eq!(CheckCode::AccessNotWhole.number(), 4019);
        assert_eq!(CheckCode::ActionNotInCode.number(), 4021);
        assert_eq!(CheckCode::OrderNotAdmitted.number(), 4026);
        assert_eq!(CheckCode::NotStrictlyPositive.number(), 5004);
        assert_eq!(CheckCode::HandlesAValueWithASize.number(), 6001);
    }

    #[test]
    fn an_error_is_built_piece_by_piece() {
        let error = CheckError::new(Origin(3), CheckCode::NotStructural)
            .with("argument", Datum::Count(1))
            .at(Origin(4), "the call")
            .note("the name of a function is not a value inside it");
        assert_eq!(error.data.len(), 1);
        assert_eq!(error.related, vec![(Origin(4), "the call")]);
        assert_eq!(error.notes.len(), 1);
    }
}
