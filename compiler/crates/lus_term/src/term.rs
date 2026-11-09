//! The terms of the core. They live in a `TermStore` and refer to
//! each other by id, so a `Term` is small and cheap to copy.

use std::marker::PhantomData;

use crate::ids::{CertificateId, Class, CtorId, DecidedId, FixId, FormId, GlobalId, Ix, LetId};
use crate::ids::{LevelId, Mark, MatchId, MetaId, Name, NatId, Origin, StrId, TelescopeId};
use crate::ids::{TermId, TypeConId};
use crate::integer::IntegerType;

/// A run of neighbours in one side vector of the store. It is four bytes for
/// the first and four for the count, and the type says what it points at.
///
/// # Invariants
///
/// `start` and `count` index one side vector of the store, the one `T` names: a
/// reader gives the slice `start..start + count` of it, and an empty slice when
/// the run lies outside. A run stays valid until the store is rewound below
/// its end. It is `Copy` whatever `T` is.
pub struct Range<T> {
    /// The index of the first one.
    pub start: u32,
    /// How many there are.
    pub len: u32,
    _of: PhantomData<T>,
}

impl<T> Range<T> {
    /// The run of `count` neighbours that begins at `start`.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn new(start: u32, len: u32) -> Self {
        Range {
            start,
            len,
            _of: PhantomData,
        }
    }

    /// A run of nothing. It points nowhere and every reader gives an empty
    /// slice for it.
    pub fn empty() -> Self {
        Range::new(0, 0)
    }

    /// How many there are.
    pub fn len(self) -> u32 {
        self.len
    }

    /// True when the run holds nothing.
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

// `PhantomData<T>` would make every derived trait ask for it of `T` as well,
// so the impls are written out. A `Range` is a pair of numbers whatever it
// points at.
impl<T> Clone for Range<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Range<T> {}

impl<T> PartialEq for Range<T> {
    fn eq(&self, other: &Self) -> bool {
        self.start == other.start && self.len == other.len
    }
}

impl<T> Eq for Range<T> {}

impl<T> std::hash::Hash for Range<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.start.hash(state);
        self.len.hash(state);
    }
}

impl<T> std::fmt::Debug for Range<T> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "Range({}, {})", self.start, self.len)
    }
}

/// Whether a call of this thing may be unfolded when two terms are compared.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Unfold {
    /// The body may be looked at.
    Transparent,
    /// The body stays closed: what may not end, and an `unbounded` loop.
    Opaque,
}

/// One node of the core language. Functions and tuples are n-ary, so a
/// function type is a telescope and a call carries every argument, the
/// implicit ones too (`lang.md` 2.3).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    /// A local variable, by de Bruijn index.
    Var(Ix),
    /// A definition, an `external` or an `axiom`, at an instance of its
    /// levels: one sort for each own level of its scheme, in the order of
    /// the scheme, at the level the mention gives it (`lang.md` 1.4). An
    /// empty run is the global at its own levels.
    Global(GlobalId, Range<TermId>),
    /// An inductive type former at an instance of its levels, as a global
    /// is (`lang.md` 1.4). It is applied with `App`. An empty run is the
    /// former as the checker writes it: at levels of its own at each typing.
    TypeCon(TypeConId, Range<TermId>),
    /// A constructor, at an instance of the levels of its former. It is
    /// applied with `App`, and bare when it has no fields and its type has
    /// no parameters.
    Ctor(CtorId, Range<TermId>),
    /// An unknown the elaborator has not solved yet, applied to the
    /// variables of the scope it was made in. It stands where the levels of
    /// that scope are the variables of that scope (`lang.md` 2.3).
    Meta(MetaId),
    /// An unknown read in another scope than its own: the values of the
    /// levels of its scope a solution may name, the outermost first.
    MetaIn(MetaId, Range<TermId>),
    /// `Type` at a level, and the types it admits by their class
    /// (`lang.md` 1.4): `free Type` holds the types of class `free` only.
    Sort(LevelId, SortClass),
    /// A function type. The result is under all the binders. The class says
    /// whether the type decides its own class or one was written.
    Pi(TelescopeId, TermId, PiClass),
    /// A function. The binders carry their types.
    Lam(TelescopeId, TermId),
    /// A call with every argument.
    App(TermId, Range<TermId>),
    /// A transparent local binding. Its parts are in the store under the id.
    Let(LetId),
    /// A tuple type: a telescope, and the class written in front of it when
    /// one was (`lang.md` 2.13). With none, its class is the largest of its
    /// fields.
    TupleTy(TelescopeId, Option<Class>),
    /// A tuple value: its type, then every field, the erased ones too. The
    /// type is a term that evaluates to a `TupleTy`, so every core term has a
    /// type that can be found from the term alone, and the usage pass
    /// can read the marks of the fields. Conversion compares the fields only.
    Tuple(TermId, Range<TermId>),
    /// The field of a tuple or of a one-constructor value, by its number. The
    /// name rides along so that an error can write `vector.count`.
    Proj(TermId, u32, Name),
    /// A `match`, with everything it needs in the store.
    Match(MatchId),
    /// A local function that may call itself; a loop.
    Fix(FixId),
    /// A closed natural number, kept in binary.
    Nat(NatId),
    /// A literal of an integer type: the type, then its bits in the low
    /// bits of the word, with zeros above the width (`lang.md` 2.11).
    Integer(IntegerType, u64),
    /// A string literal, by the bytes the store holds.
    Str(StrId),
    /// A hole the checker decided (`lang.md` section 3). Its parts are in the
    /// store under the id.
    Decided(DecidedId),
    /// The array type `Array(T, n)`: the element type, then the length, a
    /// `Natural` (`lang.md` 2.10).
    Array(TermId, TermId),
    /// `[a, b]`: the element type, then the elements. It is the prelude's
    /// `List` of them.
    List(TermId, Range<TermId>),
    /// `[e; n]`: the element type, the element, then the count, a `Natural`. It is
    /// the prelude's `replicate`.
    Repeat(TermId, TermId, TermId),
    /// `constant e`, and the argument of a key: the term written, then its value
    /// form. Evaluation, conversion and the backend read the value form; the
    /// term is kept so that the kernel can compute it again.
    Const(TermId, TermId),
    /// A form of memory the checker has built in, where an address is a
    /// value and the right to use it a token (`lang.md` 0 and 2.10). Its
    /// parts are in the store under the id.
    Form(FormId),
    /// `cast(A, B, e, x)`, the primitive of `lang.md` 1.5: a value `x` of
    /// `A` given the type `B` along a proof `e` of `Equal(A, B)` at a sort. The
    /// run holds the four parts in that order, read by
    /// [`crate::store::TermStore::cast`]. It compiles to `x`: nothing runs.
    Cast(Range<TermId>),
    /// `ap(F, a, b, e)`: the proof that `F(a)` and `F(b)` are equal at the
    /// sort `F` gives, from a proof `e` of `Equal(a, b)` (`lang.md` 1.5). It
    /// is the proof a cast that the checker writes is along. It has no level
    /// of its own: its type is read off `F`. The run holds the four parts in
    /// that order, read by [`crate::store::TermStore::ap`]. It is erased.
    Ap(Range<TermId>),
}

/// The four parts of a [`Term::Ap`], in the order its run holds them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ApData {
    /// `F`, a function of one binder whose result is a sort.
    pub family: TermId,
    /// `a`, of the type of the binder of `F`.
    pub left: TermId,
    /// `b`, of the same type.
    pub right: TermId,
    /// A proof of `Equal(a, b)`. No rule reads it.
    pub eq: TermId,
}

/// The four parts of a [`Term::Cast`], in the order its run holds them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CastData {
    /// `A`, the type `value` has.
    pub from: TermId,
    /// `B`, the type the cast gives it.
    pub to: TermId,
    /// A proof of `Equal(A, B)` at the sort of the two. No rule reads it.
    pub eq: TermId,
    /// The value cast.
    pub value: TermId,
}

/// The forms of memory the checker has built in (`lang.md` 0, 2.10 and
/// 2.11). Everything else of memory is a declaration of the library, typed
/// as any call is.
///
/// `Cell`, `End`, `Cut`, `Begin` and `Mend` make or take a token: each stands in code
/// only, as a call that is no term does, and what it gives is a new value
/// (rule 6 of `lang.md` 1.3).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Form {
    /// The cell of a local with an address, of that type. It stands as the
    /// value of a `Let`, whose body is the scope of the cell, and gives the
    /// tuple of [`CELL_AT`], [`CELL_ACCESS`] and [`CELL_FRAME`]: the
    /// address, the whole access to the cell, empty, and the frame mark.
    Cell(TermId),
    /// The type of the frame mark of the cell at that address: the right to
    /// end the cell, which only the `Let` of a `Cell` gives and only an
    /// `End` takes.
    Frame(TermId),
    /// The end of the cell of a local: its frame mark, then the whole
    /// access to it, whose content may die.
    End(TermId, TermId),
    /// The address of a field of the record at that address, by its number.
    /// The name rides along, as on `Proj`.
    Field(TermId, u32, Name),
    /// The address of a field of one constructor of a type of several, in
    /// the cell at that address: the constructor, then the number of the
    /// field among its fields (`lang.md` 2.10). The cell holds that
    /// constructor where an access to it is cut so; the address names the
    /// field whatever the cell holds.
    Arm(TermId, CtorId, u32),
    /// The address of a cell of a some-type, viewed at the parameters the
    /// access to it states: the address, then that access, which says the
    /// cell holds `.Initialized(value)`. Its type is a `Pointer` of the full type at
    /// the parameters `value` packs (`lang.md` 2.10, 3.4). It is the address
    /// itself: the parameters are erased, and the layout is the same at every
    /// one (section 5). The access stands erased and is not used.
    View(TermId, TermId),
    /// The address of the record whose field is at an address, C's
    /// `container_of` (`lang.md` 2.10): that address, then the address of
    /// the field, a `Field` or an `Arm` of the record, then a proof that the
    /// two are equal. The two last stand erased. Its type is a `Pointer` of
    /// the record, and it is the record's address, by conversion: what runs
    /// is the first address less the offset of the field.
    Outer(TermId, TermId, TermId),
    /// The cut by field of that access to a record. It gives the shell of
    /// the record, then, for each field that is not erased, in order, the
    /// access to its cell or the token it is. Of the `Device` of a record
    /// it gives the `Device` of each field in the program, in order, and
    /// no shell (`lang.md` 4.6).
    Cut(TermId),
    /// The start of a constructor in an empty cell: the address of the
    /// cell, the whole access to it, empty, and the constructor (`lang.md`
    /// 2.10). It stores the tag of the constructor where the layout keeps
    /// one, and nothing else. It gives what the cut of the cell at that
    /// constructor gives: for each field that is not erased, in order, the
    /// access to its cell, empty, then the shell, which keeps the
    /// constructor.
    Begin(TermId, TermId, CtorId),
    /// The mend of an access to a record: the content it has then, and the
    /// shell followed by what the cut of that content gives for each field
    /// that is not erased, in order. The mend of the `Device` of a record
    /// is the address of the record, and the `Device` of each field in the
    /// program, in order.
    Mend(TermId, Range<TermId>),
    /// A cell of a some-type taken as a cell of its full type at some values
    /// of the parameters it leaves out, or back: the access, then the
    /// some-type and those values, in order. It gives the access at the
    /// other type, at the same address and part (`lang.md` 2.10). An empty
    /// cell stays `.Uninitialized`, at any values. A full cell is taken at the
    /// values its content packs and holds the value it packs, and taken back
    /// it packs them again. Nothing runs.
    Empty(TermId, Range<TermId>),
    /// The bytes of a string literal, a `Text`: what the literal is in an
    /// erased position (`lang.md` 2.11).
    Bytes(StrId),
    /// The fact `Frozen` that holds of a string literal: its bytes are read
    /// through it, and nobody writes or frees them.
    Frozen(StrId),
    /// `.pointer` of a constant: the address of the value of that top-level
    /// definition in read-only static data (`lang.md` 2.15). It is a value
    /// form, and two of one definition are one address.
    ConstantRef(GlobalId),
    /// The fact `Frozen` that holds of the address of a constant: its value
    /// is read through it, and nobody writes or frees it (`lang.md` 4.6).
    ConstantFrozen(GlobalId),
    /// `.pointer` of a key or of a local constant: the address of that closed
    /// value in read-only static data, which each copy of the body holds
    /// (`lang.md` 2.15). The type of the constant, then the value, which is
    /// checked against it: the value form of an array is a list. Two of one
    /// value are one address.
    ValueRef(TermId, TermId),
    /// The fact `Frozen` that holds of the address of such a value: the type
    /// and the value, as the address has them.
    ValueFrozen(TermId, TermId),
    /// A list given for an array, with the proof that it is as long as the
    /// array: the list, then a proof of `Equal(length(list), n)` (`lang.md`
    /// 2.10). It stands in an erased position only, and is the list: the
    /// proof is carried and nothing computes on it.
    Sized(TermId, TermId),
    /// The address of a cell of a some-type at the full type, at some values
    /// of the parameters it leaves out: the address, then those values, in
    /// order (`lang.md` 2.10). Its type is a `Pointer` of the type of the
    /// value at them. It is the address itself: the parameters are erased,
    /// and the layout is the same at every one (section 5). The checker
    /// writes the values it found, so whoever checks it finds none.
    At(TermId, Range<TermId>),
}

/// A mention with an empty instance stands at the levels of its own
/// statement (`lang.md` 1.4). The checker writes one only inside that
/// statement, before its scheme exists; every other mention it writes is
/// made by `lus_core::make`. Past the check, where levels are erased, any
/// mention may write none.
impl Term {
    /// The global `id` with an empty instance.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn own_global(id: GlobalId) -> Term {
        Term::Global(id, Range::empty())
    }

    /// The former `id` with an empty instance.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn own_type_con(id: TypeConId) -> Term {
        Term::TypeCon(id, Range::empty())
    }

    /// The constructor `id` with an empty instance.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn own_ctor(id: CtorId) -> Term {
        Term::Ctor(id, Range::empty())
    }
}

/// The name of the value among the fields of a some-type, the tuple type of
/// the parameters a type former leaves out and of the value (`lang.md` 2.3
/// and 2.13). It is a word of the language, so no field of the source has
/// it, and a path goes through the value without writing it.
pub const SOME_VALUE: &str = "self";

/// The number of the address among the fields of what a `Cell` gives.
pub const CELL_AT: u32 = 0;
/// The number of the access among the fields of what a `Cell` gives.
pub const CELL_ACCESS: u32 = 1;
/// The number of the frame mark among the fields of what a `Cell` gives.
pub const CELL_FRAME: u32 = 2;

impl Form {
    /// True for a form that makes or takes a token, and so gives a new
    /// value each time it stands (rule 6 of `lang.md` 1.3).
    ///
    /// # Cost
    ///
    /// Constant time: one match on the form.
    ///
    /// # Called by
    ///
    /// `lus_core::check::action::path_type`, `lus_core::check::action::runs`.
    pub fn acts(self) -> bool {
        matches!(
            self,
            Form::Cell(_)
                | Form::End(..)
                | Form::Cut(_)
                | Form::Begin(..)
                | Form::Mend(..)
                | Form::Empty(..)
        )
    }
}

/// A hole the checker decided: what it proves, and the evidence for it.
///
/// The goal is a closed type, so the term stands wherever it is put. A hole
/// that stood under locals is decided as a function of them: the goal is then
/// the `Pi` over those locals and the term is applied to them.
///
/// # Invariants
///
/// `goal` is closed, so the term stands under any context. `hypotheses` is empty
/// and `certificate` is `None` until the checker decides the hole; the
/// hypotheses are in the order the certificate numbers them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DecidedData {
    /// What the hole proves, closed.
    pub goal: TermId,
    /// The hypotheses the decision read, as terms of the goal's binders, in
    /// the order the certificate numbers them (`lang.md` 3.1). Empty until a
    /// certificate is built.
    pub hypotheses: Range<TermId>,
    /// The evidence, as `TermStore::evidence` holds it. `None` until the
    /// checker decides the hole, and until then it takes the goal on trust.
    pub certificate: Option<CertificateId>,
}

/// Which types a `Sort` admits (rule 2 of `lang.md` 1.3, and 1.4). A class
/// on `Type` selects types and restates nothing: `Option(u64)` has type `Type` and is a member
/// of `free Type`, which `class::fits` decides and conversion never does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SortClass {
    /// Bare `Type`: every type.
    Any,
    /// `ghost Type`: the types of class `ghost`.
    Zero,
    /// `linear Type`: the types of class `linear` or `free`, since a copyable value may be
    /// used once.
    One,
    /// `free Type`: the types of class `free`.
    Many,
    /// `tracked Type`: the types of class `tracked` or `ghost`, the types that
    /// are not in the program.
    Tracked,
    /// `proposition Type`: the claims, the types of class `proposition` (`lang.md` 1.1).
    /// A claim is held, counted and erased as a type of class `ghost` is, so
    /// as a class it is `ghost`, and the sort holds only the types that are
    /// claims (rule 4 of `lang.md` 1.3).
    Prop,
}

impl SortClass {
    /// How the class is written in front of `Type`. Bare `Type` writes
    /// nothing.
    ///
    /// # Cost
    ///
    /// Constant time: a match on the class.
    pub fn as_str(self) -> &'static str {
        match self {
            SortClass::Any => "",
            SortClass::Zero => "ghost",
            SortClass::One => "linear",
            SortClass::Many => "free",
            SortClass::Tracked => "tracked",
            SortClass::Prop => "proposition",
        }
    }
}

/// How a function type has its class, which is the kind of the function
/// (`lang.md` 1.2 and 2.5).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PiClass {
    /// From its binders and its result: `ghost` when the result is of class `ghost`
    /// or a sort and no binder is declared used once, `free` otherwise, since a
    /// function value that runs is a code address.
    Computed,
    /// Written `ghost function`: erased whatever its result.
    Zero,
    /// Written `tracked function`: it takes tokens and gives tokens, and
    /// emits no code. Its type is of class `ghost`.
    Tracked,
}

/// The mark written at the head of a binder's type, when one was.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Written {
    /// Nothing is written: the binder has the class of its type.
    None,
    /// `ghost T`: a ghost, which the checker reasons about and which has no bits.
    Ghost,
    /// `linear T`: a value of a copyable type used exactly once.
    Once,
    /// `tracked T`: the binder owns the value out of the program. The value
    /// is counted and has no bits (`lang.md` 1.2).
    Tracked,
}

impl Written {
    /// The written mark that stands for a mark inferred on a binder, which is
    /// what binders carry until marks live on types alone.
    ///
    /// # Cost
    ///
    /// Constant time: a match on the mark.
    pub fn from_mark(mark: Mark) -> Written {
        match mark {
            Mark::Erased => Written::Ghost,
            Mark::One => Written::Once,
            Mark::Many => Written::None,
            Mark::Tracked => Written::Tracked,
        }
    }

    /// The mark a binder with this written mark counts at, the inverse of
    /// `from_mark`.
    ///
    /// # Cost
    ///
    /// Constant time: a match on the written mark.
    pub fn to_mark(self) -> Mark {
        match self {
            Written::Ghost => Mark::Erased,
            Written::Once => Mark::One,
            Written::None => Mark::Many,
            Written::Tracked => Mark::Tracked,
        }
    }
}

/// How a call gives the argument of a binder (`lang.md` 2.3), decided once
/// where the telescope is declared.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Role {
    /// Given by its name: a binder of a counted callee that runs.
    Named,
    /// Given by its name, though it does not run: a type, a proof, a fact, a
    /// token or a key of a counted callee whose declaration writes no `= _`.
    /// A `_` in its place asks the checker for it at that call, and the search
    /// where `token` says it is a token, as its class read at the
    /// declaration says.
    Written {
        /// Whether the binder holds a token.
        token: bool,
    },
    /// Left out and inferred.
    Implicit,
    /// Left out and found among the tokens in scope, or given by its name:
    /// a binder declared `tracked` of a counted callee.
    Found,
    /// Given by its position.
    Positional,
    /// Left out, and then its default stands for it.
    Defaulted,
}

impl Role {
    /// Whether a call writes the binder by name though it does not run.
    pub fn is_written(self) -> bool {
        matches!(self, Role::Written { .. })
    }
}

/// What a declaration writes for an argument a call leaves out (`lang.md`
/// 2.3): nothing, `= _`, which the checker finds at each call, or `= e`,
/// whose value stands for it. `T` is what holds the `e`: a term in a
/// telescope, a value where the telescope is opened.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Default<T> {
    /// Nothing is written.
    None,
    /// `= _`: the checker finds the argument at each call.
    Found,
    /// `= e`: the value of `e` stands for the argument.
    Given(T),
}

impl<T: Copy> Default<T> {
    /// The `e` of `= e`, when that is what is written.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn given(&self) -> Option<T> {
        match self {
            Default::Given(term) => Some(*term),
            Default::None | Default::Found => None,
        }
    }

    /// Whether the declaration writes `= _`.
    pub fn is_found(&self) -> bool {
        matches!(self, Default::Found)
    }

    /// Whether the declaration writes a default, `= _` or `= e`.
    pub fn is_written(&self) -> bool {
        !matches!(self, Default::None)
    }

    /// The same default with its `e` made into another thing: a term
    /// evaluated, or a value quoted.
    ///
    /// # Cost
    ///
    /// One call of `made`, for a default given.
    pub fn map<U, E>(self, made: impl FnOnce(T) -> Result<U, E>) -> Result<Default<U>, E> {
        Ok(match self {
            Default::None => Default::None,
            Default::Found => Default::Found,
            Default::Given(term) => Default::Given(made(term)?),
        })
    }
}

/// One binder of a telescope. In a telescope the type of binder `i` is under
/// binders `0..i`.
///
/// # Invariants
///
/// In a telescope the `ty` of binder `i` stands under binders `0..i`, and
/// a `default` given stands under the same binders as `ty`. Conversion reads
/// `ty`, `written` and `key`, and ignores `role` and `default`: which
/// binders a call leaves out is read off the type it goes through
/// (`lang.md` 2.3).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Binder {
    /// The name, for printing only.
    pub name: Name,
    /// The type, under the binders before this one.
    pub ty: TermId,
    /// The mark written at the head of the type, when one was.
    pub written: Written,
    /// How a call gives its argument; [`Role::Implicit`] when a caller
    /// leaves it out and the checker infers it (`lang.md` 2.3). Conversion
    /// does not read it.
    pub role: Role,
    /// True for a `constant` binder, a key.
    pub key: bool,
    /// What the declaration writes for the argument a call leaves out,
    /// under the binders before this one. Conversion does not read it.
    pub default: Default<TermId>,
    /// Where the binder is declared in the source: the origin of its written
    /// type, or the checker's for a binder the checker made. A copy of the
    /// telescope keeps it, so that an error at a call can mend the
    /// declaration. Conversion does not read it.
    pub declared: Origin,
}

impl Binder {
    /// A binder with nothing written but its mark and whether it is implicit:
    /// no key and no default. Its role is `Implicit` where `implicit`, and `Positional` otherwise.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn new(name: Name, ty: TermId, written: Written, implicit: bool) -> Binder {
        Binder {
            name,
            ty,
            written,
            role: if implicit {
                Role::Implicit
            } else {
                Role::Positional
            },
            key: false,
            default: Default::None,
            declared: Origin::CHECKER,
        }
    }

    /// Whether a caller leaves the argument out and the checker infers it
    /// (`lang.md` 2.3).
    pub fn is_implicit(&self) -> bool {
        self.role == Role::Implicit
    }

    /// The same binder with another type, everything else kept: what a binder
    /// becomes when its type is written again in another scope.
    ///
    /// # Invariants
    ///
    /// Keeps `default` as it was: the caller writes the default again when the
    /// binder moves to another scope, as [`Binder::with_default`] does.
    pub fn with_ty(self, ty: TermId) -> Binder {
        Binder { ty, ..self }
    }

    /// The same binder with another default. The default stands under the
    /// same binders as the type, so a binder moved to another scope has both
    /// written again.
    pub fn with_default(self, default: Default<TermId>) -> Binder {
        Binder { default, ..self }
    }

    /// The mark the passes count this binder at, read off what is written.
    /// Every pass reads it here until each counts by the class of the type.
    ///
    /// # Called by
    ///
    /// `lus_core::eval::take_branch`, `lus_elab::lambda::binders`.
    pub fn mark_shim(&self) -> Mark {
        self.written.to_mark()
    }
}

/// The parts of a `Let`. They sit aside so that `Term` stays at sixteen bytes.
///
/// # Invariants
///
/// `value` stands in the context of the `Let`, and `body` under the binding.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LetData {
    /// The name, for printing only.
    pub name: Name,
    /// The declared type of the value.
    pub ty: TermId,
    /// The mark written at the head of the declared type, when one was.
    pub written: Written,
    /// The value. The binding is transparent, so the checker may unfold it.
    pub value: TermId,
    /// The rest, under the binding.
    pub body: TermId,
}

/// A `match`. It is one level deep and its motive is written out.
/// It is the match of Agda's internal syntax and not an eliminator, so the
/// motive has one binder only.
///
/// # Invariants
///
/// `branches` holds only the constructors that can fit, in declaration order.
/// `motive` stands under one binder, the scrutinee. When `type_con` is `None`
/// the scrutinee is a tuple and there is one branch.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct MatchData {
    /// What is taken apart.
    pub scrutinee: TermId,
    /// The type the scrutinee belongs to. `None` when the scrutinee is a
    /// tuple, and then there is one branch.
    pub type_con: Option<TypeConId>,
    /// The name of the scrutinee in the motive: the `as x` of the source, or
    /// the checker's own name.
    pub motive_name: Name,
    /// The type of the whole match, under one binder: the scrutinee.
    pub motive: TermId,
    /// Only the constructors that can fit, in declaration order.
    pub branches: Range<BranchData>,
    /// The body of a catch-all branch, under no binder. A constructor with no
    /// branch of its own takes this one.
    pub default: Option<TermId>,
    /// The constructors whose indices do not unify with the scrutinee's
    /// type, each as `Step::Omits` and then its trace, which ends in a
    /// `Clash` or a `Cycle` (`lang.md` 2.6). A constructor that is neither
    /// here nor a branch is under the catch-all.
    pub omitted: Range<Step>,
    /// Where the scrutinee lies, for a `match` on an address (`lang.md`
    /// 2.6): the scrutinee is the value in that cell, erased, and the tag
    /// is read from the cell. `None` for a `match` on a value.
    pub place: Option<InPlace>,
    /// The type the scrutinee was checked at, in the scope of the `match`,
    /// where one rule reads it: where that type is a claim, and where it has
    /// one constructor with no field. A `match` on a value of a type of one
    /// constructor, where the value is a proof or the constructor has no
    /// field, is that constructor's branch once the indices of this type
    /// convert with those the constructor gives, its fields read as the
    /// projections of the scrutinee (`lang.md` 1.5, 2.3): which proof, or
    /// which value of one value, stands is never read. Two `match`es stuck on
    /// proofs are compared by it, not by their scrutinees. `None` for any
    /// other type.
    pub of: Option<TermId>,
    /// For a `match` on a quotient, in the scope of the `match`: the proof
    /// that its branch gives one value for two related values, of
    /// `function (a: T, b: T, related: relation(a, b)) -> Equal(branch(a),
    /// branch(b))` (`lang.md` 2.6). `None` for any other `match`, and where
    /// the result is a claim, which asks for no proof.
    pub respects: Option<TermId>,
}

/// The cell a `match` on an address reads its tag from (`lang.md` 2.6).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct InPlace {
    /// The address of the cell, a term in the program.
    pub at: TermId,
    /// The access to the cell, which states `.Initialized` of the scrutinee. It
    /// stands erased and is not used: the tag is read through it.
    pub access: TermId,
}

/// One branch of a `match`.
///
/// # Invariants
///
/// `body` stands under every field of the constructor in order, then under every
/// hypothesis of `hypotheses`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BranchData {
    /// The constructor this branch takes. `None` for the tuple branch.
    pub ctor: Option<CtorId>,
    /// One name for each field, as the source pattern named them. A term the
    /// checker made may give fewer, and then the field's declared name stands
    /// in.
    pub names: Range<Name>,
    /// Erased binders in scope in the body after the fields: what the branch
    /// knows that index unification could not settle.
    pub hypotheses: TelescopeId,
    /// The body, under every field of the constructor, in order, and then
    /// under every hypothesis.
    pub body: TermId,
    /// The steps of the index unification of this branch's constructor
    /// against the scrutinee's type (`lang.md` 2.6), which the kernel
    /// replays. Empty for the tuple branch.
    pub trace: Range<Step>,
}

/// One side of an equation of index unification: the left one is the
/// scrutinee's side, the right one the constructor's.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Side {
    /// The scrutinee's side.
    Left,
    /// The constructor's side.
    Right,
}

/// One step of index unification (`lang.md` 2.6), on the equation of that
/// number. The equations of the indices are numbered 0 to k-1, left to
/// right, and an `Inject` gives the equations of its pairs of fields the
/// next numbers, in field order. A trace is a run of steps; one that ends
/// in a `Clash` or a `Cycle` omits the constructor. Each step is an
/// equivalence of the telescope of equations (Cockx and Devriese, JFP
/// 2018), so the trace is the unifier, and the kernel checks each step
/// where it stands.
///
/// In the run of a `match`'s omitted constructors, `Omits` begins the trace
/// of each.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Step {
    /// The equation's type has one value, so it says nothing and is dropped.
    Irrelevant(u32),
    /// The two sides convert, so the equation is dropped: the K rule.
    Delete(u32),
    /// The variable on this side is defined as the other side.
    Solve(u32, Side),
    /// The two sides are one constructor applied, or two tuples: one
    /// equation for each pair of fields.
    Inject(u32),
    /// The two sides are two different constructors of one type.
    Clash(u32),
    /// The variable on this side stands under constructors only in the
    /// other side.
    Cycle(u32, Side),
    /// The trace of this constructor follows, in a `match`'s run of the
    /// constructors it omits.
    Omits(CtorId),
}

impl Step {
    /// Whether the step ends a trace by omitting the constructor.
    pub fn omits(self) -> bool {
        matches!(self, Step::Clash(_) | Step::Cycle(..))
    }
}

/// Which statement made a `Fix`. Neither fact can be read off the term, and
/// the checks need both.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum FixKind {
    /// A local function.
    Function,
    /// A `loop`. The usage pass infers the marks of its binders and lets its
    /// name be called in tail position only (`lang.md` 2.14).
    Loop,
}

/// A local function that may call itself.
///
/// # Invariants
///
/// `body` stands under the binders of `telescope` and then under the function
/// itself, which is index 0.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FixData {
    /// The name it calls itself by, for printing only.
    pub name: Name,
    /// Whether a `function` or a `loop` made it.
    pub kind: FixKind,
    /// Its parameters.
    pub telescope: TelescopeId,
    /// Its result type, under the binders.
    pub result: TermId,
    /// Its body, under the binders and then the function itself: the
    /// function is index 0.
    pub body: TermId,
    /// `Opaque` for an `unbounded` loop, `Transparent` otherwise.
    pub unfold: Unfold,
}

lus_image::image_enum!(Term { 0 = Var(a0), 1 = Global(a0, a1), 2 = TypeCon(a0, a1), 3 = Ctor(a0, a1), 4 = Meta(a0), 5 = MetaIn(a0, a1), 6 = Sort(a0, a1), 7 = Pi(a0, a1, a2), 8 = Lam(a0, a1), 9 = App(a0, a1), 10 = Let(a0), 11 = TupleTy(a0, a1), 12 = Tuple(a0, a1), 13 = Proj(a0, a1, a2), 14 = Match(a0), 15 = Fix(a0), 16 = Nat(a0), 17 = Integer(a0, a1), 18 = Str(a0), 19 = Decided(a0), 20 = Array(a0, a1), 21 = List(a0, a1), 22 = Repeat(a0, a1, a2), 23 = Const(a0, a1), 24 = Form(a0), 25 = Cast(a0), 26 = Ap(a0) });
lus_image::image_struct!(Binder {
    name,
    ty,
    written,
    role,
    key,
    default,
    declared
});
impl<T: lus_image::Image> lus_image::Image for Default<T> {
    fn put(&self, w: &mut lus_image::Writer) {
        match self {
            Default::None => w.u8(0),
            Default::Found => w.u8(1),
            Default::Given(term) => {
                w.u8(2);
                term.put(w);
            }
        }
    }
    fn get(r: &mut lus_image::Reader) -> lus_image::Read<Self> {
        match r.u8()? {
            0 => Ok(Default::None),
            1 => Ok(Default::Found),
            2 => Ok(Default::Given(T::get(r)?)),
            _ => Err(lus_image::Bad),
        }
    }
}
lus_image::image_enum!(Form { 0 = Cell(a0), 1 = Frame(a0), 2 = End(a0, a1), 3 = Field(a0, a1, a2), 4 = Arm(a0, a1, a2), 5 = View(a0, a1), 6 = Cut(a0), 7 = Mend(a0, a1), 8 = Empty(a0, a1), 9 = Bytes(a0), 10 = Frozen(a0), 11 = ConstantRef(a0), 12 = ConstantFrozen(a0), 13 = ValueRef(a0, a1), 14 = ValueFrozen(a0, a1), 15 = Sized(a0, a1), 16 = Begin(a0, a1, a2), 17 = Outer(a0, a1, a2), 18 = At(a0, a1) });
lus_image::image_enum!(Unfold { 0 = Transparent, 1 = Opaque });
lus_image::image_enum!(Written { 0 = None, 1 = Ghost, 2 = Once, 3 = Tracked });
lus_image::image_enum!(PiClass { 0 = Computed, 1 = Zero, 2 = Tracked });
lus_image::image_enum!(SortClass { 0 = Any, 1 = Zero, 2 = One, 3 = Many, 4 = Tracked, 5 = Prop });
lus_image::image_enum!(FixKind { 0 = Function, 1 = Loop });
lus_image::image_struct!(Range<T> { start, len, _of });
lus_image::image_enum!(Role { 0 = Named, 1 = Implicit, 2 = Found, 3 = Positional, 4 = Defaulted, 5 = Written { token } });
lus_image::image_struct!(BranchData {
    ctor,
    names,
    hypotheses,
    body,
    trace
});
lus_image::image_enum!(Side { 0 = Left, 1 = Right });
lus_image::image_enum!(Step { 0 = Irrelevant(a0), 1 = Delete(a0), 2 = Solve(a0, a1), 3 = Inject(a0), 4 = Clash(a0), 5 = Cycle(a0, a1), 6 = Omits(a0) });
lus_image::image_struct!(DecidedData {
    goal,
    hypotheses,
    certificate
});
lus_image::image_struct!(FixData {
    name,
    kind,
    telescope,
    result,
    body,
    unfold
});
lus_image::image_struct!(LetData {
    name,
    ty,
    written,
    value,
    body
});
lus_image::image_struct!(MatchData {
    scrutinee,
    type_con,
    motive_name,
    motive,
    branches,
    default,
    omitted,
    place,
    of,
    respects
});
lus_image::image_struct!(InPlace { at, access });

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_term_is_no_wider_than_sixteen_bytes() {
        // The widest variants hold three numbers: `App`, `Tuple`, `Proj`,
        // and `Pi` with its class. `Let` would hold four, so its parts live
        // behind a `LetId`, as `Match` and `Fix` do.
        assert_eq!(size_of::<Term>(), 16);
    }

    #[test]
    fn a_form_fits_beside_a_term() {
        // The widest holds a term and a run of terms, as `App` does.
        assert!(size_of::<Form>() <= size_of::<Term>());
        assert!(Form::Cut(TermId::new(0)).acts());
        assert!(Form::Begin(TermId::new(0), TermId::new(1), CtorId::new(2)).acts());
        assert!(!Form::Field(TermId::new(0), 1, Name(2)).acts());
        assert!(!Form::Outer(TermId::new(0), TermId::new(1), TermId::new(2)).acts());
        assert!(!Form::Arm(TermId::new(0), CtorId::new(1), 2).acts());
    }

    #[test]
    fn a_range_is_two_numbers_whatever_it_points_at() {
        assert_eq!(size_of::<Range<TermId>>(), 8);
        assert_eq!(size_of::<Range<BranchData>>(), 8);
    }
}
