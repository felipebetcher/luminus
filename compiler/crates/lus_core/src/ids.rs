//! The identifiers of the core. Each one is a `NonZeroU32` over an
//! index into a vector, so an `Option` of one is still four bytes.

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
    /// The parts of a permission over a record in a cell, put together again
    /// from the permissions over its fields (`lang.md` 2.10).
    JoinId,
    /// The parts of a hole the checker decided (`lang.md` section 3).
    DecidedId,
    /// The evidence a decided hole rests on. It is filled in later; until
    /// then a decided hole carries none.
    CertificateId,
    /// A top-level definition, `extern` or `axiom`.
    GlobalId,
    /// An inductive type former.
    TypeConId,
    /// One constructor of one type former.
    CtorId,
    /// An unknown the elaborator has to solve.
    MetaId,
    /// One universe level in the level graph.
    LevelId,
    /// A closed natural number, kept in binary.
    NatId,
    /// The bytes of a string literal.
    StrId,
    /// A place that is not a variable alone: the cell a pointer points to, a
    /// field of a content, a cell of an array.
    PlaceId,
}

/// A name, given by the caller. The core never reads one: it carries it for
/// printing, and the printer takes a function from `Name` to text.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Name(pub u32);

/// Where a term came from. The elaborator gives the number and maps it back to
/// a span, so the core needs to know nothing about files.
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

/// The multiplicity of a binder (`lang.md` 1.1): erased, owned, or copyable.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mark {
    /// `0`: exists only for the checker, never at runtime.
    Erased,
    /// `1`: used exactly once at runtime.
    One,
    /// `*`: used any number of times.
    Many,
}

impl Mark {
    /// How the mark is written in front of a binder. The erased mark is never
    /// written, so it gives the empty text.
    pub fn as_str(self) -> &'static str {
        match self {
            Mark::Erased => "",
            Mark::One => "1",
            Mark::Many => "*",
        }
    }
}

/// The class of a type: its multiplicity (`lang.md` 1.1). Every type has
/// one, and a variable has the class of its type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Class {
    /// `0`: a value of it never exists at runtime.
    Zero,
    /// `1`: a value of it is moved, used exactly once.
    One,
    /// `*`: a value of it is copied, used any number of times.
    Many,
}

impl Class {
    /// The larger of two classes, where `1` is larger than `*` and `*` is
    /// larger than `0`: a whole holds what the largest of its parts asks.
    pub fn join(self, other: Class) -> Class {
        match (self, other) {
            (Class::One, _) | (_, Class::One) => Class::One,
            (Class::Many, _) | (_, Class::Many) => Class::Many,
            (Class::Zero, Class::Zero) => Class::Zero,
        }
    }

    /// How the class is written in front of a type.
    pub fn as_str(self) -> &'static str {
        match self {
            Class::Zero => "0",
            Class::One => "1",
            Class::Many => "*",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_id_keeps_its_index() {
        for index in [0u32, 1, 7, 1000, u32::MAX - 1] {
            assert_eq!(TermId::new(index).index(), index);
        }
    }

    #[test]
    fn an_id_is_four_bytes_and_an_option_of_one_too() {
        assert_eq!(size_of::<TermId>(), 4);
        assert_eq!(size_of::<Option<TermId>>(), 4);
        assert_eq!(size_of::<Option<CtorId>>(), 4);
    }

    #[test]
    fn ids_order_by_their_index() {
        let mut ids = [TermId::new(9), TermId::new(0), TermId::new(4)];
        ids.sort();
        assert_eq!(ids, [TermId::new(0), TermId::new(4), TermId::new(9)]);
    }

    #[test]
    fn the_last_index_saturates_instead_of_wrapping() {
        // `u32::MAX` nodes never happen; what matters is that it does not panic.
        assert_eq!(TermId::new(u32::MAX).index(), u32::MAX - 1);
    }

    #[test]
    fn two_kinds_of_id_are_two_types() {
        // They hold the same number and still cannot be mixed up.
        assert_eq!(TermId::new(3).index(), CtorId::new(3).index());
    }

    #[test]
    fn the_checker_origin_is_zero() {
        assert!(Origin::CHECKER.is_checker());
        assert!(Origin::default().is_checker());
        assert!(!Origin(1).is_checker());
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
        use Class::{Many, One, Zero};
        let all = [Zero, One, Many];
        for class in all {
            assert_eq!(class.join(class), class);
            assert_eq!(class.join(Zero), class);
            assert_eq!(class.join(One), One);
            for other in all {
                assert_eq!(class.join(other), other.join(class));
            }
        }
        assert_eq!(Many.join(Zero), Many);
    }

    #[test]
    fn every_class_is_written_as_its_mark() {
        assert_eq!(Class::Zero.as_str(), "0");
        assert_eq!(Class::One.as_str(), "1");
        assert_eq!(Class::Many.as_str(), "*");
    }

    #[test]
    fn only_the_erased_mark_is_left_unwritten() {
        assert_eq!(Mark::Erased.as_str(), "");
        assert_eq!(Mark::One.as_str(), "1");
        assert_eq!(Mark::Many.as_str(), "*");
    }
}
