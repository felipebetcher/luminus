//! The identifiers of the core. Each one is a `NonZeroU32` over an
//! index into a vector, so an `Option` of one is still four bytes.

use std::hash::{BuildHasherDefault, Hasher};
use std::num::NonZeroU32;

/// Makes one `NonZeroU32` newtype for each name it is given. The number is the
/// index plus one, so zero is free for the niche.
macro_rules! define_id {
    ($($(#[$note:meta])* $name:ident),+ $(,)?) => {
        $(
            $(#[$note])*
            #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub struct $name(NonZeroU32);

            impl $name {
                /// The id of the thing that sits at `index` in its vector.
                ///
                /// # Cost
                ///
                /// Constant time: one add and one niche check.
                pub fn new(index: u32) -> Self {
                    // A run never makes `u32::MAX` nodes, so the saturation
                    // below is not reachable; it only keeps this total.
                    let number = index.saturating_add(1);
                    $name(NonZeroU32::new(number).unwrap_or(NonZeroU32::MAX))
                }

                /// The index of the thing in its vector.
                pub fn index(self) -> u32 {
                    self.0.get() - 1
                }
            }

            lus_image::image_tuple!($name(0: id));
        )+
    };
}

define_id! {
    /// A node of a `TermStore`.
    TermId,
    /// A list of binders in a `TermStore`.
    TelescopeId,
    /// The parts of a `Let`, kept aside so that a `Term` stays small.
    LetId,
    /// A `match` and everything it needs.
    MatchId,
    /// A local function that may call itself.
    FixId,
    /// The parts of a hole the checker decided (`lang.md` section 3).
    DecidedId,
    /// The evidence a decided hole rests on. It is filled in later; until
    /// then a decided hole carries none.
    CertificateId,
    /// A top-level definition, `external` or `axiom`.
    GlobalId,
    /// An inductive type former.
    TypeConId,
    /// One constructor of one type former.
    CtorId,
    /// An unknown the elaborator has to solve.
    MetaId,
    /// One universe level in the level graph.
    LevelId,
    /// The level context of one block (`lang.md` 1.4), which every global,
    /// former and constructor the block made shares.
    ContextId,
    /// A closed natural number, kept in binary.
    NatId,
    /// The bytes of a string literal.
    StrId,
    /// A form of memory the checker has built in (`lang.md` 2.10).
    FormId,
}

/// Where the ids of inner levels begin. A level at or past it is no level of
/// the graph: it is a level a definition's body names, read at the mention a
/// level marks (`lang.md` 1.4), named by `lus_core::eval::Cx::inner_level`.
/// A graph never makes this many levels, and no term the checker keeps names
/// one.
pub const INNER_BASE: u32 = 1 << 30;

/// Where the ids of the levels of the instances the checker writes begin
/// (`lang.md` 1.4), named by `lus_core::make` where no level graph is at
/// hand. Each is a level of the graph once the graph first reads it, with
/// the constraints of its scheme. A graph never makes this many levels, and
/// no term the checker keeps names one.
pub const WRITTEN_BASE: u32 = 1 << 29;

impl LevelId {
    /// The level of an instance the checker wrote at `index` among those
    /// named.
    pub fn written(index: u32) -> LevelId {
        LevelId::new(WRITTEN_BASE.saturating_add(index))
    }

    /// The place of a level of an instance the checker wrote among those
    /// named, for a level that is one.
    pub fn written_index(self) -> Option<u32> {
        (self.index() < INNER_BASE)
            .then(|| self.index().checked_sub(WRITTEN_BASE))
            .flatten()
    }

    /// True for a level the graph gives a level of its own once it reads
    /// it: an inner level, or a level of an instance the checker wrote.
    pub fn is_named(self) -> bool {
        self.index() >= WRITTEN_BASE
    }

    /// The inner level at `index` among those named.
    pub fn inner(index: u32) -> LevelId {
        LevelId::new(INNER_BASE.saturating_add(index))
    }

    /// The place of an inner level among those named, for a level that is
    /// one.
    pub fn inner_index(self) -> Option<u32> {
        self.index().checked_sub(INNER_BASE)
    }
}

/// A map of ids from one numbering to another: from the ids of a run to
/// those a kept record is written in, or back into another run. A record
/// that names an id the map does not reach cannot be moved, and `None`
/// says so; the record is then neither kept nor taken.
///
/// Each kind of id has its own numbering, and a map answers each kind on
/// its own.
pub trait Relocate {
    /// A global.
    fn global(&mut self, id: GlobalId) -> Option<GlobalId>;
    /// A type former.
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId>;
    /// A constructor.
    fn ctor(&mut self, id: CtorId) -> Option<CtorId>;
    /// A universe level.
    fn level(&mut self, id: LevelId) -> Option<LevelId>;
    /// A node of the store.
    fn term(&mut self, id: TermId) -> Option<TermId>;
    /// A telescope of the store.
    fn telescope(&mut self, id: TelescopeId) -> Option<TelescopeId>;
    /// A binding of the store.
    fn let_id(&mut self, id: LetId) -> Option<LetId>;
    /// A `match` of the store.
    fn match_id(&mut self, id: MatchId) -> Option<MatchId>;
    /// A local function of the store.
    fn fix(&mut self, id: FixId) -> Option<FixId>;
    /// A decided hole of the store.
    fn decided(&mut self, id: DecidedId) -> Option<DecidedId>;
}

/// The bytes of a kept record, written once a map moves its ids: `None`
/// when an id does not move. It is made on the thread that checked, and
/// called on the one that keeps.
pub type Relocated = Box<dyn FnOnce(&mut dyn Relocate) -> Option<Vec<u8>> + Send>;

/// A hasher for keys made of ids and addresses: small numbers, which one
/// multiply spreads well enough over a table. It is the hash of rustc's
/// tables: each word is added and multiplied, and the end is rotated, since
/// the table takes the place of a key from the low bits and the multiply
/// leaves them the weakest. The default hasher withstands keys chosen to
/// collide, at a cost a walk that hashes every node it reads feels.
///
/// # Invariants
///
/// It is for keys the compiler makes itself, ids and addresses. It does not
/// withstand keys chosen to collide, and nothing that reads a source file may
/// choose a key it hashes.
#[derive(Clone, Copy, Default)]
pub struct IdHasher(u64);

impl IdHasher {
    /// Mixes one word into the hash.
    fn add(&mut self, word: u64) {
        self.0 = self
            .0
            .wrapping_add(word)
            .wrapping_mul(0xf135_7aea_2e62_a9c5);
    }
}

impl Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0.rotate_left(26)
    }

    /// A key the standard library hashes as bytes, such as a slice or an
    /// array of numbers, is read eight bytes to a word, as rustc's
    /// `FxHasher` reads it.
    fn write(&mut self, bytes: &[u8]) {
        let mut words = bytes.chunks_exact(8);
        for word in &mut words {
            let mut eight = [0u8; 8];
            eight.copy_from_slice(word);
            self.add(u64::from_le_bytes(eight));
        }
        for &byte in words.remainder() {
            self.add(u64::from(byte));
        }
    }

    /// A flag or a small number is one word, not a run of bytes.
    fn write_u8(&mut self, byte: u8) {
        self.add(u64::from(byte));
    }

    fn write_u32(&mut self, word: u32) {
        self.add(u64::from(word));
    }

    fn write_u64(&mut self, word: u64) {
        self.add(word);
    }

    fn write_usize(&mut self, word: usize) {
        self.add(word as u64);
    }
}

/// What makes an [`IdHasher`] for a `HashMap` or a `HashSet`.
pub type IdHash = BuildHasherDefault<IdHasher>;

/// A hash map keyed by what the compiler makes, hashed by [`IdHasher`].
/// The lints refuse the standard map, whose default hasher costs several
/// times as much on such keys; a table keyed by text or numbers of the
/// source allows it where it is declared.
#[allow(clippy::disallowed_types)]
pub type IdMap<K, V> = std::collections::HashMap<K, V, IdHash>;

/// A hash set over keys the compiler makes, as [`IdMap`] is a map.
#[allow(clippy::disallowed_types)]
pub type IdSet<T> = std::collections::HashSet<T, IdHash>;

/// A name, given by the caller. The core never reads one: it carries it for
/// printing, and the printer takes a function from `Name` to text.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Name(pub u32);

/// Where a term came from. The elaborator gives the number and maps it back to
/// a span, so the core needs to know nothing about files.
///
/// # Invariants
///
/// Zero is [`Origin::CHECKER`] and no place in the source has it; the
/// elaborator numbers places from one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Origin(pub u32);

impl Origin {
    /// What a term the checker made carries: it stands at no place in the
    /// source.
    pub const CHECKER: Origin = Origin(0);

    /// True when no place in the source made this term.
    pub fn is_checker(self) -> bool {
        self.0 == 0
    }
}

impl Default for Origin {
    fn default() -> Self {
        Origin::CHECKER
    }
}

/// A de Bruijn index: how many binders lie between a use and the binder it
/// means. Indices are what terms carry.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Ix(pub u32);

/// A de Bruijn level: how many binders lie between the top of the context and
/// the binder. Levels are what values carry.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Lvl(pub u32);

impl Lvl {
    /// The level of the binder that the index `ix` means, in a context of
    /// `depth` binders. An index that reaches past the context gives `None`.
    pub fn of_index(depth: Lvl, ix: Ix) -> Option<Lvl> {
        depth.0.checked_sub(ix.0)?.checked_sub(1).map(Lvl)
    }

    /// The index that means this level, seen from a context of `depth`
    /// binders. A level that is not in the context gives `None`.
    pub fn to_index(self, depth: Lvl) -> Option<Ix> {
        depth.0.checked_sub(self.0)?.checked_sub(1).map(Ix)
    }
}

/// The multiplicity of a binder (`lang.md` 1.1): erased, owned, copyable, or
/// a token.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mark {
    /// `ghost`: exists only for the checker, never at runtime.
    Erased,
    /// `linear`: used exactly once at runtime.
    One,
    /// `free`: used any number of times.
    Many,
    /// `tracked`: used exactly once, and never present at runtime.
    Tracked,
}

/// The class of a type (`lang.md` 1.1). Every type has one, and a variable
/// is held at the class of its type. A class is two answers: whether a value
/// of the type is in the program, and whether it is used once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class {
    /// `ghost`: a value of it exists only for the checker.
    Zero,
    /// `linear`: a value of it is moved, used exactly once.
    One,
    /// `free`: a value of it is copied, used any number of times.
    Many,
    /// `tracked`: a value of it is a token, used exactly once and never
    /// present at runtime.
    Tracked,
}

impl Class {
    /// The class of the two answers.
    ///
    /// # Cost
    ///
    /// Constant time: a match on two booleans.
    pub fn of(in_program: bool, used_once: bool) -> Class {
        match (in_program, used_once) {
            (true, true) => Class::One,
            (true, false) => Class::Many,
            (false, true) => Class::Tracked,
            (false, false) => Class::Zero,
        }
    }

    /// Whether a value of the class has bytes or code when the program runs.
    pub fn in_program(self) -> bool {
        matches!(self, Class::One | Class::Many)
    }

    /// Whether a value of the class is counted, with a count that has to
    /// be 1.
    pub fn used_once(self) -> bool {
        matches!(self, Class::One | Class::Tracked)
    }

    /// The class of a whole that holds both, answer by answer: it is in the
    /// program when a part is, and used once when a part is (`lang.md` 2.4).
    /// So `linear` is above every class, `ghost` is below every class, and `free` with
    /// `tracked` gives `linear`.
    ///
    /// # Cost
    ///
    /// Constant time: two [`Class::in_program`] and two [`Class::used_once`], then
    /// one [`Class::of`].
    pub fn join(self, other: Class) -> Class {
        Class::of(
            self.in_program() || other.in_program(),
            self.used_once() || other.used_once(),
        )
    }

    /// How the class is written in front of a type.
    ///
    /// # Cost
    ///
    /// Constant time: a match on the four classes.
    pub fn as_str(self) -> &'static str {
        match self {
            Class::Zero => "ghost",
            Class::One => "linear",
            Class::Many => "free",
            Class::Tracked => "tracked",
        }
    }
}

lus_image::image_tuple!(Name(0: name));
lus_image::image_tuple!(Origin(0: origin));
lus_image::image_tuple!(Ix(0: ix));
lus_image::image_tuple!(Lvl(0: lvl));
lus_image::image_enum!(Class { 0 = Zero, 1 = One, 2 = Many, 3 = Tracked });
lus_image::image_enum!(Mark { 0 = Erased, 1 = One, 2 = Many, 3 = Tracked });

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_id_is_four_bytes_and_an_option_of_one_too() {
        assert_eq!(size_of::<TermId>(), 4);
        assert_eq!(size_of::<Option<TermId>>(), 4);
        assert_eq!(size_of::<Option<CtorId>>(), 4);
    }

    #[test]
    fn the_last_index_saturates_instead_of_wrapping() {
        // `u32::MAX` nodes never happen; what matters is that it does not panic.
        assert_eq!(TermId::new(u32::MAX).index(), u32::MAX - 1);
    }

    #[test]
    fn an_index_and_a_level_point_at_the_same_binder() {
        // Three binders, so index 0 is level 2 and index 2 is level 0.
        let depth = Lvl(3);
        assert_eq!(Lvl::of_index(depth, Ix(0)), Some(Lvl(2)));
        assert_eq!(Lvl::of_index(depth, Ix(2)), Some(Lvl(0)));
        assert_eq!(Lvl(2).to_index(depth), Some(Ix(0)));
        assert_eq!(Lvl(0).to_index(depth), Some(Ix(2)));
    }

    #[test]
    fn an_index_past_the_context_has_no_level() {
        assert_eq!(Lvl::of_index(Lvl(0), Ix(0)), None);
        assert_eq!(Lvl::of_index(Lvl(2), Ix(2)), None);
        assert_eq!(Lvl(2).to_index(Lvl(2)), None);
    }

    #[test]
    fn one_is_the_largest_class_and_zero_the_smallest() {
        use Class::{Many, One, Tracked, Zero};
        let all = [Zero, One, Many, Tracked];
        for class in all {
            assert_eq!(class.join(class), class);
            assert_eq!(class.join(Zero), class);
            assert_eq!(class.join(One), One);
            for other in all {
                assert_eq!(class.join(other), other.join(class));
            }
        }
        assert_eq!(Many.join(Zero), Many);
        assert_eq!(Tracked.join(Zero), Tracked);
        // Bytes beside a token: in the program, and used once.
        assert_eq!(Many.join(Tracked), One);
    }

    /// The table of `lang.md` 1.1, row by row.
    #[test]
    fn a_class_is_two_answers() {
        let table = [
            (Class::Many, true, false),
            (Class::One, true, true),
            (Class::Tracked, false, true),
            (Class::Zero, false, false),
        ];
        for (class, in_program, used_once) in table {
            assert_eq!(class.in_program(), in_program, "{class:?}");
            assert_eq!(class.used_once(), used_once, "{class:?}");
            assert_eq!(Class::of(in_program, used_once), class);
        }
    }

    #[test]
    fn every_class_is_written_as_its_mark() {
        assert_eq!(Class::Zero.as_str(), "ghost");
        assert_eq!(Class::One.as_str(), "linear");
        assert_eq!(Class::Many.as_str(), "free");
        assert_eq!(Class::Tracked.as_str(), "tracked");
    }
}
