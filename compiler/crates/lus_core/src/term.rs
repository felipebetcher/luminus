//! The terms of the core. They live in a `TermStore` and refer to
//! each other by id, so a `Term` is small and cheap to copy.

use std::marker::PhantomData;

use crate::ids::{CertificateId, CtorId, DecidedId, FixId, GlobalId, Ix, JoinId, LetId, LevelId};
use crate::ids::{Mark, MatchId, MetaId, Name, NatId, StrId, TelescopeId, TermId, TypeConId};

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
    /// `Type` at a level.
    Sort(LevelId),
    /// A function type. The result is under all the binders.
    Pi(TelescopeId, TermId),
    /// A function. The binders carry their types.
    Lam(TelescopeId, TermId),
    /// A call with every argument.
    App(TermId, Range<TermId>),
    /// A transparent local binding. Its parts are in the store under the id.
    Let(LetId),
    /// A tuple type: a telescope, and the self name when the source gave one
    /// (`lang.md` 2.13).
    TupleTy(TelescopeId, Option<Name>),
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
    /// A machine integer literal.
    U64(u64),
    /// A string literal, by the bytes the store holds.
    Str(StrId),
    /// A hole the checker decided (`lang.md` section 3). Its parts are in the
    /// store under the id.
    Decided(DecidedId),
    /// The permission over a record in a cell, from the permissions over its
    /// fields (`lang.md` 2.10). Its parts are in the store under the id.
    Join(JoinId),
}

/// The parts of a `Join`: a record in memory is its fields in memory
/// (`lang.md` 2.10), and this reads that fact the other way round.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct JoinData {
    /// The type of the record the cell holds.
    pub record: TermId,
    /// The address of the cell.
    pub ptr: TermId,
    /// The state the permission was in when its fields were taken apart.
    pub state: TermId,
    /// One permission for each field that occupies a cell, in field order.
    pub perms: Range<TermId>,
    /// The number of the field each of those permissions stands for. Which
    /// fields occupy a cell is read from the size judgment (`lang.md` 3.3),
    /// which evaluation cannot ask for, so the term carries the answer.
    pub cells: Range<u32>,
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

/// One binder of a telescope. In a telescope the type of binder `i` is under
/// binders `0..i`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Binder {
    /// How many times the name may be used at runtime.
    pub mark: Mark,
    /// The name, for printing only.
    pub name: Name,
    /// True when a caller leaves this argument out and the checker infers it
    /// (`lang.md` 2.3).
    pub implicit: bool,
    /// The type, under the binders before this one.
    pub ty: TermId,
}

/// The parts of a `Let`. They sit aside so that `Term` stays at sixteen bytes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LetData {
    /// The name, for printing only.
    pub name: Name,
    /// The declared type of the value.
    pub ty: TermId,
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
    /// The body, under every field of the constructor, in order.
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
        // The widest variants hold three numbers: `App`, `Tuple`,
        // `Proj` and `TupleTy`. `Let` would hold four, so its parts live
        // behind a `LetId`, as `Match` and `Fix` do.
        assert_eq!(size_of::<Term>(), 16);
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
