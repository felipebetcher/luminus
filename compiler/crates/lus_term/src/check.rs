//! What the passes of the checker inferred about a run, which the kernel
//! checks and the backend reads, and the errors of a rule as the checker
//! and the kernel report them. The passes are `lus_core::check`.

use crate::ids::{CtorId, FixId, GlobalId, LetId, Mark, Name, Origin, TermId, TypeConId};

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
    /// What the checker gives the kernel of each global, by `GlobalId`, so
    /// that the kernel checks its tables and searches nothing
    /// (`compiler.md` 3.4). A global the list does not reach has none.
    pub certificates: Vec<Certificates>,
    /// The same for each local function or loop, by `FixId`.
    pub fix_certificates: Vec<FixCertificates>,
    /// For each definition that runs, by `GlobalId`, the sets of its `Type`
    /// binders that, all given types of class `ghost`, erase a value its body
    /// reads or matches on in the program, through the calls it makes too
    /// (`lang.md` 5, LUS6008). Each set is minimal. A call that gives every
    /// binder of one set such a type is refused. A definition the table does
    /// not reach has none.
    pub held: Vec<Vec<Held>>,
    /// The rows of the `match`es of each global, by `GlobalId`, that are
    /// reached on two paths: the copies of one body, which the backend
    /// lowers as one block (`lang.md` 2.6). A global the table does not
    /// reach has none, and lowering each copy in place is correct too.
    pub joins: Vec<Vec<Join>>,
}

/// The copies of the body of one row of a `match` reached on two paths
/// (`lang.md` 2.6). Each copy is `Let`s of the names the row binds, in
/// order, around the body, whose variables of the scope outside the
/// `match` are moved past the locals of its leaf.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Join {
    /// The outermost `Let` of each copy, in the order of the tree: terms of
    /// the body of the global.
    pub copies: Vec<TermId>,
    /// How many `Let`s of each copy are the names of the row.
    pub params: u32,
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

/// What the checker gives the kernel of one global (`compiler.md` 3.4).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Certificates {
    /// The rank of each entry of the least tables that says yes.
    pub ranks: Ranks,
    /// The positions of the parameters the global recurses on, in
    /// lexicographic order (`lang.md` 2.8). Empty when it calls no member of
    /// its cycle, or is `unbounded`.
    pub decreasing: Vec<u32>,
    /// For a global that calls itself and gives a type, whether each of its
    /// parameters is used positively (`lang.md` 2.4). Empty reads as none.
    pub polarity: Vec<bool>,
    /// For a function, what is known of each of its binders for what the
    /// optimizer is told (`lang.md` 5), in order. Empty reads as nothing
    /// known of any.
    pub alias: Vec<Alias>,
}

lus_image::image_struct!(Certificates {
    ranks,
    decreasing,
    polarity,
    alias
});

/// What is known of one binder of a function for what the optimizer is told
/// (`lang.md` 5), and the rank of that answer among those of its cycle: an
/// answer rests only on answers of lower rank in its cycle (`compiler.md`
/// 3.4).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Alias {
    /// The binder's summary, when every use of the cells behind it goes
    /// through it; nothing otherwise.
    pub faithful: Option<Faithful>,
    /// Its rank.
    pub rank: u32,
}

lus_image::image_struct!(Alias { faithful, rank });

/// What the optimizer may be told of one binder of a function (`lang.md` 5).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Told {
    /// The function holds an access to a cell behind the address, and every
    /// use of those cells goes through the address.
    pub noalias: bool,
    /// And nothing writes through the address.
    pub readonly: bool,
    /// And one of the accesses is to the cell of the address itself, which
    /// is then there from entry to exit.
    pub held: bool,
}

impl Alias {
    /// What the optimizer may be told of the binder.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn told(&self) -> Told {
        let Some(faithful) = &self.faithful else {
            return Told::default();
        };
        let noalias = !faithful.tokens.is_empty();
        Told {
            noalias,
            readonly: noalias && !faithful.writes,
            held: noalias && faithful.exact,
        }
    }
}

/// What a binder of type `Pointer(T)` that every use of its cells goes
/// through gives its callers (`lang.md` 5).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Faithful {
    /// The places of the binders that are its tokens.
    pub tokens: Vec<u32>,
    /// One of them is an access at the binder itself.
    pub exact: bool,
    /// A token of it is written through.
    pub writes: bool,
    /// What the result is, with the binder as the address.
    pub result: Shape,
}

lus_image::image_struct!(Faithful {
    tokens,
    exact,
    writes,
    result
});

/// What a result is for one address.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum Shape {
    /// Nothing of the address is in it.
    #[default]
    Clean,
    /// An address made from it.
    Address,
    /// A token of it.
    Token,
    /// A tuple, field by field.
    Tuple(Vec<Shape>),
}

lus_image::image_enum!(Shape {
    0 = Clean,
    1 = Address,
    2 = Token,
    3 = Tuple(fields)
});

/// What the checker gives the kernel of one local function or loop.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct FixCertificates {
    /// As [`Certificates::decreasing`], over the binders of the `Fix`.
    pub decreasing: Vec<u32>,
    /// As [`Certificates::polarity`], over the binders of the `Fix`.
    pub polarity: Vec<bool>,
}

lus_image::image_struct!(FixCertificates {
    decreasing,
    polarity
});

/// The rank of a global in each least table whose entry for it says yes:
/// what the entry rests on in its own cycle has a lower rank
/// (`compiler.md` 3.4). Zero for an entry that says no.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Ranks {
    /// In the table of what may not end.
    pub may_not_end: u32,
    /// In the table of records that hold it, every field counted
    /// ([`HOLDS_ALL`]).
    pub holds_all: u32,
    /// In the same, the fields only code that runs calls left out
    /// ([`HOLDS_ENDING`]).
    pub holds_ending: u32,
    /// In the table of actions.
    pub action: u32,
}

lus_image::image_struct!(Ranks {
    may_not_end,
    holds_all,
    holds_ending,
    action
});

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
        if let Some(given) = self.certificates.get(at) {
            let ranks = given.ranks;
            hasher.u32(ranks.may_not_end).u32(ranks.holds_all);
            hasher.u32(ranks.holds_ending).u32(ranks.action);
            hasher.u32(given.decreasing.len() as u32);
            for place in &given.decreasing {
                hasher.u32(*place);
            }
            hasher.u32(given.polarity.len() as u32);
            for flag in &given.polarity {
                hasher.u8(u8::from(*flag));
            }
            let mut alias = lus_image::Writer::new();
            lus_image::Image::put(&given.alias, &mut alias);
            hasher.sized(&alias.finish().unwrap_or_default());
        }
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

    /// The certificates of the global `id`, none past the end of the list.
    ///
    /// # Cost
    ///
    /// One copy of the certificates of `id`, linear in their size.
    pub fn of_global(&self, id: GlobalId) -> Certificates {
        self.certificates
            .get(id.index() as usize)
            .cloned()
            .unwrap_or_default()
    }

    /// What the optimizer may be told of each binder of the function `id`,
    /// in order; nothing when the table says nothing of it.
    ///
    /// # Cost
    ///
    /// One [`Alias::told`] for each binder of `id`.
    pub fn told(&self, id: GlobalId) -> Vec<Told> {
        self.certificates
            .get(id.index() as usize)
            .map(|given| given.alias.iter().map(Alias::told).collect())
            .unwrap_or_default()
    }

    /// The certificates of the global `id`, the list grown to reach it.
    ///
    /// # Cost
    ///
    /// Constant time, but growing the list to reach `id` writes one empty entry
    /// for each global past its end.
    pub fn of_global_mut(&mut self, id: GlobalId) -> &mut Certificates {
        let at = id.index() as usize;
        if self.certificates.len() <= at {
            self.certificates
                .resize(at.saturating_add(1), Certificates::default());
        }
        &mut self.certificates[at]
    }

    /// The certificates of the local function or loop `id`, none past the
    /// end of the list.
    ///
    /// # Cost
    ///
    /// One copy of the certificates of `id`, linear in their size.
    pub fn of_fix(&self, id: FixId) -> FixCertificates {
        self.fix_certificates
            .get(id.index() as usize)
            .cloned()
            .unwrap_or_default()
    }

    /// The certificates of the local function or loop `id`, the list grown
    /// to reach it.
    ///
    /// # Cost
    ///
    /// Constant time, but growing the list to reach `id` writes one empty entry
    /// for each local function past its end.
    pub fn of_fix_mut(&mut self, id: FixId) -> &mut FixCertificates {
        let at = id.index() as usize;
        if self.fix_certificates.len() <= at {
            self.fix_certificates
                .resize(at.saturating_add(1), FixCertificates::default());
        }
        &mut self.fix_certificates[at]
    }
}

impl CheckInfo {
    /// The hash of what the tables say of the binding `id`: nothing, since
    /// its mark is in its term. The kernel reads it where it checks the
    /// global whose body holds the binding (`crate::identity`).
    ///
    /// # Cost
    ///
    /// One hash of a few bytes.
    pub fn let_hash(&self, id: LetId) -> lus_image::hash::Hash {
        let _ = id;
        lus_image::hash::Hasher::new("luminus info let").finish_hash()
    }

    /// The hash of what the tables say of the local function or loop `id`:
    /// its certificates.
    ///
    /// # Cost
    ///
    /// One lookup and one hash of its certificates.
    pub fn fix_hash(&self, id: FixId) -> lus_image::hash::Hash {
        let mut hasher = lus_image::hash::Hasher::new("luminus info fix");
        match self.fix_certificates.get(id.index() as usize) {
            Some(found) => {
                hasher.u8(1).u64(found.decreasing.len() as u64);
                for at in &found.decreasing {
                    hasher.u32(*at);
                }
                hasher.u64(found.polarity.len() as u64);
                for positive in &found.polarity {
                    hasher.u8(u8::from(*positive));
                }
            }
            None => {
                hasher.u8(0);
            }
        }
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
    /// LUS2006: the universe levels of a block go up a level around a
    /// cycle (`lang.md` 1.4).
    UniverseCycle,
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
            CheckCode::UniverseCycle => 2006,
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
