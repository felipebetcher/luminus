//! The terms of the core. They live in a `TermStore` and refer to
//! each other by id, so a `Term` is small and cheap to copy.

use std::marker::PhantomData;

use crate::ids::{CertificateId, Class, CtorId, DecidedId, FixId, FormId, GlobalId, Ix, LetId};
use crate::ids::{LevelId, Mark, MatchId, MetaId, Name, NatId, PlaceId, StrId, TelescopeId};
use crate::ids::{TermId, TypeConId};
use crate::integer::IntegerType;

/// A run of neighbours in one side vector of the store. It is four bytes for
/// the first and four for the count, and the type says what it points at.
pub struct Range<T> {
    /// The index of the first one.
    pub start: u32,
    /// How many there are.
    pub len: u32,
    _of: PhantomData<T>,
}

impl<T> Range<T> {
    /// The run of `len` neighbours that begins at `start`.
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

impl<T> Default for Range<T> {
    fn default() -> Self {
        Range::empty()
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
    /// A definition, an `extern` or an `axiom`.
    Global(GlobalId),
    /// An inductive type former. It is applied with `App`.
    TypeCon(TypeConId),
    /// A constructor. It is applied with `App`, and bare when it has no fields
    /// and its type has no parameters.
    Ctor(CtorId),
    /// An unknown the elaborator has not solved yet.
    Meta(MetaId),
    /// `Type` at a level, and the types it admits by their class
    /// (`lang.md` 1.4): `* Type` holds the types of class `*` only.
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
    /// name rides along so that an error can write `vector.len`.
    Proj(TermId, u32, Name),
    /// A `match`, with everything it needs in the store.
    Match(MatchId),
    /// A local function that may call itself; a loop.
    Fix(FixId),
    /// A closed natural number, kept in binary.
    Nat(NatId),
    /// A machine integer literal of type `u64`.
    U64(u64),
    /// A literal of an integer type that is not `u64`: the type, then its
    /// bits in the low bits of the word, with zeros above the width
    /// (`lang.md` 2.11). A literal of `u64` is a `U64`.
    Integer(IntegerType, u64),
    /// A string literal, by the bytes the store holds.
    Str(StrId),
    /// A hole the checker decided (`lang.md` section 3). Its parts are in the
    /// store under the id.
    Decided(DecidedId),
    /// A concrete place, as a term of the prelude's `Place`: it names a cell
    /// in scope, and stands where a `Place` is expected, as the cell a lend
    /// type names (`lang.md` 4.6).
    Place(PlaceId),
    /// The array type `Array(T, n)`: the element type, then the length, a
    /// `Nat` (`lang.md` 2.10).
    Array(TermId, TermId),
    /// The type `Ref e` of a reader of the cell at the place, or `Ref Const T`
    /// when the place is static data, the frozen reader (`lang.md` 4.6).
    Ref(TermId, PlaceId),
    /// The type `Mut e` of the owner for a while of the cell at the place. The
    /// type it leaves there lives in the out twin (`lang.md` 4.6).
    Mut(TermId, PlaceId),
    /// `ref place` or `mut place` as a value.
    Lend(LendKind, PlaceId),
    /// A read of the cell at the place, at runtime. It has the type the cell
    /// holds.
    Read(PlaceId),
    /// A write of the value into the cell at the place. It is the value of a
    /// `Let` of type `Unit`.
    Write(PlaceId, TermId),
    /// The erased content of the cell a pointer or a lend in this place points
    /// to: `p.deref` in an erased position, of type `Content(T)`, or
    /// `List(Content(T))` for an array.
    Val(PlaceId),
    /// `[a, b]`: the element type, then the elements. It is the prelude's
    /// `List` of them.
    List(TermId, Range<TermId>),
    /// `[e; n]`: the element type, the element, then the count, a `Nat`. It is
    /// the prelude's `replicate`.
    Repeat(TermId, TermId, TermId),
    /// `const e`, and the argument of a key: the term written, then its value
    /// form. Evaluation, conversion and the backend read the value form; the
    /// term is kept so that the kernel can compute it again.
    Const(TermId, TermId),
    /// A form of memory the checker has built in, where an address is a
    /// value and the right to use it a token (`lang.md` 0 and 2.10). Its
    /// parts are in the store under the id.
    Form(FormId),
}

/// The forms of memory the checker has built in (`lang.md` 0, 2.10 and
/// 2.11). Everything else of memory is a declaration of the library, typed
/// as any call is.
///
/// `Cell`, `End`, `Cut` and `Mend` make or take a token: each stands in code
/// only, as a call that is no term does, and what it gives is a new value
/// (rule 6 of `lang.md` 1.3).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Form {
    /// `m/n` where a `Part` is expected: the numerator and the denominator,
    /// neither of them zero. `1` is `1/1` (`lang.md` 2.11).
    Part(NatId, NatId),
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
    /// The cut by field of that access to a record. It gives the shell of
    /// the record, then, for each field that is not erased, in order, the
    /// access to its cell or the token it is.
    Cut(TermId),
    /// The mend of an access to a record: the content it has then, and the
    /// shell followed by what the cut of that content gives for each field
    /// that is not erased, in order.
    Mend(TermId, Range<TermId>),
    /// The bytes of a string literal, a `Str`: what the literal is in an
    /// erased position (`lang.md` 2.11).
    Bytes(StrId),
    /// The fact `Frozen` that holds of a string literal: its bytes are read
    /// through it, and nobody writes or frees them.
    Frozen(StrId),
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
    pub fn acts(self) -> bool {
        matches!(
            self,
            Form::Cell(_) | Form::End(..) | Form::Cut(_) | Form::Mend(..)
        )
    }
}

/// Which lend a `Lend` makes (`lang.md` 4.6).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LendKind {
    /// `ref`: a reader. Any number of them may stand at once.
    Ref,
    /// `mut`: the owner for a while. It stands alone.
    Mut,
}

impl LendKind {
    /// The word the lend is written with.
    pub fn as_str(self) -> &'static str {
        match self {
            LendKind::Ref => "ref",
            LendKind::Mut => "mut",
        }
    }
}

/// A hole the checker decided: what it proves, and the evidence for it.
///
/// The goal is a closed type, so the term stands wherever it is put. A hole
/// that stood under locals is decided as a function of them: the goal is then
/// the `Pi` over those locals and the term is applied to them.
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
/// of `* Type`, which `class::fits` decides and conversion never does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SortClass {
    /// Bare `Type`: every type.
    Any,
    /// `0 Type`: the types of class `0`.
    Zero,
    /// `1 Type`: the types of class `1` or `*`, since a copyable value may be
    /// used once.
    One,
    /// `* Type`: the types of class `*`.
    Many,
    /// `tracked Type`: the types of class `tracked` or `0`, the types that
    /// are not in the program.
    Tracked,
}

impl SortClass {
    /// How the class is written in front of `Type`. Bare `Type` writes
    /// nothing.
    pub fn as_str(self) -> &'static str {
        match self {
            SortClass::Any => "",
            SortClass::Zero => "0",
            SortClass::One => "1",
            SortClass::Many => "*",
            SortClass::Tracked => "tracked",
        }
    }
}

/// How a function type has its class, which is the kind of the function
/// (`lang.md` 1.2 and 2.5).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PiClass {
    /// From its binders and its result: `0` when the result is of class `0`
    /// or a sort and no binder is declared used once, `*` otherwise, since a
    /// function value that runs is a code address.
    Computed,
    /// Written `0 function`: erased whatever its result.
    Zero,
    /// A function type with a `mut` parameter: it writes, so it runs even
    /// when its result is a fact about what it wrote.
    Runs,
    /// Written `tracked function`: it takes tokens and gives tokens, and
    /// emits no code. Its type is of class `0`.
    Tracked,
}

/// The mark written at the head of a binder's type, when one was.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Written {
    /// Nothing is written: the binder has the class of its type.
    None,
    /// `0 T`: a ghost, which the checker reasons about and which has no bits.
    Ghost,
    /// `1 T`: a value of a copyable type used exactly once.
    Once,
    /// `tracked T`: the binder owns the value out of the program. The value
    /// is counted and has no bits (`lang.md` 1.2).
    Tracked,
}

impl Written {
    /// The written mark that stands for a mark inferred on a binder, which is
    /// what binders carry until marks live on types alone.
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
    /// Given by its name.
    Named,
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

/// A place: what names a cell. The parts of a place that hold another place
/// point at it in the store, so a place is small and cheap to copy, as a
/// term is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Place {
    /// A local or a parameter that is a cell.
    Cell(Ix),
    /// A variable of type `Place`: an identity nothing writes.
    Abstract(Ix),
    /// The cell a pointer in that place points to. For a place that holds a
    /// lend it is the place the lend names, and evaluation says so
    /// (`lang.md` 4.6).
    Val(PlaceId),
    /// A field of the record that place holds, by its number. The name rides
    /// along so that an error can write `p.len`, as it does on `Term::Proj`.
    Proj(PlaceId, u32, Name),
    /// A cell of the array that place holds, at that index.
    Index(PlaceId, TermId),
    /// A place given by a term of type `Place`: a `match` whose branches are
    /// places. It stays a term so that a stuck `match` can be quoted back
    /// (`lang.md` 4.6).
    Term(TermId),
    /// The place of static data. It names no cell and overlaps nothing, so
    /// the reader of it never dies (`lang.md` 4.6, "The frozen reader").
    Static,
}

/// One binder of a telescope. In a telescope the type of binder `i` is under
/// binders `0..i`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Binder {
    /// The name, for printing only.
    pub name: Name,
    /// The type, under the binders before this one.
    pub ty: TermId,
    /// The mark written at the head of the type, when one was.
    pub written: Written,
    /// True when a caller leaves this argument out and the checker infers it
    /// (`lang.md` 2.3).
    pub implicit: bool,
    /// How a call gives its argument. Conversion does not read it.
    pub role: Role,
    /// True for a `const` binder, a key.
    pub key: bool,
    /// What stands for the argument when a call leaves it out, under the
    /// binders before this one. Conversion does not read it.
    pub default: Option<TermId>,
    /// The place whose content this binder is, when it is a twin. Conversion
    /// does not read it.
    pub twin_of: Option<Place>,
}

impl Binder {
    /// A binder with nothing written but its mark and whether it is implicit:
    /// no key, no default, and no twin. Its role follows from `implicit`.
    pub fn new(name: Name, ty: TermId, written: Written, implicit: bool) -> Binder {
        Binder {
            name,
            ty,
            written,
            implicit,
            role: if implicit {
                Role::Implicit
            } else {
                Role::Positional
            },
            key: false,
            default: None,
            twin_of: None,
        }
    }

    /// The same binder with another type, everything else kept: what a binder
    /// becomes when its type is written again in another scope.
    pub fn with_ty(self, ty: TermId) -> Binder {
        Binder { ty, ..self }
    }

    /// The same binder with another name, everything else kept.
    pub fn with_name(self, name: Name) -> Binder {
        Binder { name, ..self }
    }

    /// The same binder with another default. The default stands under the
    /// same binders as the type, so a binder moved to another scope has both
    /// written again.
    pub fn with_default(self, default: Option<TermId>) -> Binder {
        Binder { default, ..self }
    }

    /// The mark the passes count this binder at, read off what is written.
    /// Every pass reads it here until each counts by the class of the type.
    pub fn mark_shim(&self) -> Mark {
        self.written.to_mark()
    }
}

/// The parts of a `Let`. They sit aside so that `Term` stays at sixteen bytes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LetData {
    /// The name, for printing only.
    pub name: Name,
    /// The declared type of the value.
    pub ty: TermId,
    /// The mark written at the head of the declared type, when one was.
    pub written: Written,
    /// The place whose content this binding is, when it is a twin.
    pub twin_of: Option<Place>,
    /// The value. The binding is transparent, so the checker may unfold it.
    pub value: TermId,
    /// The rest, under the binding.
    pub body: TermId,
}

/// A `match`. It is one level deep and its motive is written out.
/// It is the match of Agda's internal syntax and not an eliminator, so the
/// motive has one binder only.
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
}

/// One branch of a `match`.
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
    fn a_written_mark_and_an_inferred_one_stand_for_each_other() {
        for mark in [Mark::Erased, Mark::One, Mark::Many, Mark::Tracked] {
            assert_eq!(Written::from_mark(mark).to_mark(), mark);
        }
        assert_eq!(Written::from_mark(Mark::Tracked), Written::Tracked);
        assert_eq!(Written::from_mark(Mark::Erased), Written::Ghost);
        assert_eq!(Written::from_mark(Mark::One), Written::Once);
        assert_eq!(Written::from_mark(Mark::Many), Written::None);
    }

    #[test]
    fn a_new_binder_is_no_key_has_no_default_and_is_no_twin() {
        let ty = TermId::new(3);
        let plain = Binder::new(Name(1), ty, Written::Once, false);
        assert_eq!(plain.role, Role::Positional);
        assert!(!plain.key);
        assert_eq!(plain.default, None);
        assert_eq!(plain.twin_of, None);
        assert_eq!(plain.mark_shim(), Mark::One);
        let left_out = Binder::new(Name(1), ty, Written::Ghost, true);
        assert_eq!(left_out.role, Role::Implicit);
        assert_eq!(left_out.mark_shim(), Mark::Erased);
    }

    #[test]
    fn a_form_fits_beside_a_term() {
        // The widest holds a term and a run of terms, as `App` does.
        assert!(size_of::<Form>() <= size_of::<Term>());
        assert!(Form::Cut(TermId::new(0)).acts());
        assert!(!Form::Field(TermId::new(0), 1, Name(2)).acts());
    }

    #[test]
    fn a_place_is_as_small_as_a_term() {
        assert!(size_of::<Place>() <= size_of::<Term>());
    }

    #[test]
    fn only_bare_type_writes_no_class() {
        assert_eq!(SortClass::Any.as_str(), "");
        assert_eq!(SortClass::Zero.as_str(), "0");
        assert_eq!(SortClass::One.as_str(), "1");
        assert_eq!(SortClass::Many.as_str(), "*");
        assert_eq!(SortClass::Tracked.as_str(), "tracked");
    }

    #[test]
    fn a_range_is_two_numbers_whatever_it_points_at() {
        assert_eq!(size_of::<Range<TermId>>(), 8);
        assert_eq!(size_of::<Range<BranchData>>(), 8);
    }

    #[test]
    fn an_empty_range_holds_nothing() {
        let range: Range<TermId> = Range::empty();
        assert!(range.is_empty());
        assert_eq!(range.len(), 0);
        assert_eq!(range, Range::default());
    }

    #[test]
    fn a_range_keeps_its_start_and_its_count() {
        let range: Range<TermId> = Range::new(4, 3);
        assert_eq!(range.start, 4);
        assert_eq!(range.len(), 3);
        assert!(!range.is_empty());
    }

    #[test]
    fn two_ranges_over_the_same_run_are_equal() {
        let one: Range<TermId> = Range::new(2, 5);
        let other: Range<TermId> = Range::new(2, 5);
        assert_eq!(one, other);
        assert_ne!(one, Range::new(2, 4));
    }

    #[test]
    fn a_term_is_copied_and_compared_by_value() {
        let term = Term::Var(Ix(3));
        let same = term;
        assert_eq!(term, same);
        assert_ne!(term, Term::Var(Ix(4)));
    }
}
