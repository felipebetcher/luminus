//! What the tree of uses does with a path that is nested past the depth limit.
//! The tables and the shape itself are tested next to the code;
//! this one needs a stack of its own, because reaching the limit is ten
//! thousand frames.
//!
//! The three positions of `lang.md` 1.1 are read here through the tree, as
//! a pass reads them: a use counts 0 in an erased position and 1 in one that
//! runs or is tracked.

use lus_core::check::count::{Count, Limit, Tree, Uses, class_times, held_in};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::ids::{Class, Origin};

/// The four classes, in the order of the table of `lang.md` 1.1.
const CLASSES: [Class; 4] = [Class::Many, Class::One, Class::Tracked, Class::Zero];

/// One use in a position of each class, counted in a tree and read back.
#[test]
fn a_use_counts_zero_where_it_is_erased_and_one_where_it_runs_or_is_tracked() {
    let expected = [Count::Many, Count::One, Count::One, Count::Zero];
    for (position, expected) in CLASSES.iter().zip(expected) {
        let mut tree = Tree::new();
        let uses = Uses::once(Count::of(*position), Origin(1), &[]);
        assert_eq!(tree.add_at(&[], &uses, 0), Ok(()));
        assert_eq!(tree.total_at(&[]), expected, "{position:?}");
    }
}

/// A variable held at `1` or `tracked` reaches exactly 1, one held at `0`
/// stays at 0, and one held at `*` satisfies any count (`lang.md` 1.1).
#[test]
fn a_variable_takes_the_counts_its_class_allows() {
    let counts = [Count::Zero, Count::One, Count::Many];
    let fitting = [
        [true, true, true],
        [false, true, false],
        [false, true, false],
        [true, false, false],
    ];
    for (class, row) in CLASSES.iter().zip(fitting) {
        for (count, fits) in counts.iter().zip(row) {
            assert_eq!(
                count.fits(Limit::from(*class)),
                fits,
                "{count:?} for a variable held {class:?}"
            );
        }
    }
}

/// Two uses of a token in tracked positions are one use too many, and the
/// same uses inside an erased position are none.
#[test]
fn a_token_used_twice_is_counted_more_than_once() {
    let mut tree = Tree::new();
    for at in [1, 2] {
        let uses = Uses::once(Count::of(Class::Tracked), Origin(at), &[]);
        assert_eq!(tree.add_at(&[], &uses, 0), Ok(()));
    }
    assert_eq!(tree.total_at(&[]), Count::Many);
    assert!(!tree.total_at(&[]).fits(Limit::from(Class::Tracked)));
    let erased = tree
        .times(Class::Zero, &[], 0)
        .map(|tree| tree.total_at(&[]));
    assert_eq!(erased, Ok(Count::Zero));
    // A tracked position leaves the count as it is.
    let mut once = Tree::new();
    let uses = Uses::once(Count::One, Origin(1), &[]);
    assert_eq!(once.add_at(&[], &uses, 0), Ok(()));
    let tracked = once
        .times(Class::Tracked, &[], 0)
        .map(|tree| tree.total_at(&[]));
    assert_eq!(tracked, Ok(Count::One));
}

/// The table of `lang.md` 2.4, row by row, as a path reads it: the class a
/// variable is held at, then the class of each field on the way.
#[test]
fn a_path_is_held_as_the_table_says_at_every_field() {
    use Class::{Many, One, Tracked, Zero};
    // A token inside bytes inside a resource is a token.
    assert_eq!(held_in(held_in(One, Many), Tracked), Tracked);
    // Nothing of a value held `tracked` is in the program, at any depth.
    assert_eq!(held_in(held_in(Tracked, One), Many), Zero);
    assert_eq!(held_in(held_in(Tracked, One), One), Tracked);
    // A value in the program holds each field at the field's own class: a
    // `1` field of a `*` value is held at `1`, as the table of 2.4 says.
    assert_eq!(held_in(Many, One), One);
    // Every field of an erased value is erased.
    for field in CLASSES {
        assert_eq!(held_in(Zero, field), Zero);
        assert_eq!(held_in(held_in(Tracked, Many), field), Zero);
    }
    // A position inside another is not that table: a tracked position
    // inside one that is copied is counted `*`.
    assert_eq!(class_times(Many, Tracked), Many);
    assert_eq!(class_times(One, Tracked), Tracked);
}

#[test]
fn a_path_nested_past_the_limit_is_too_deep_and_not_a_crash() {
    let answer = lus_testkit::with_big_stack(|| {
        let mut tree = Tree::new();
        let path: Vec<u32> = (0..MAX_DEPTH.saturating_add(20)).collect();
        let uses = Uses::once(Count::One, Origin(1), &[]);
        tree.add_at(&path, &uses, 0).err()
    });
    assert_eq!(answer, Some(CoreError::TooDeep));
}

#[test]
fn a_tree_that_is_deep_but_inside_the_limit_is_read_leaf_by_leaf() {
    let (total, other) = lus_testkit::with_big_stack(|| {
        let mut tree = Tree::new();
        let path: Vec<u32> = (0..1_000).collect();
        let uses = Uses::once(Count::One, Origin(1), &[]);
        assert_eq!(tree.add_at(&path, &uses, 0), Ok(()));
        (tree.total_at(&path), tree.total_at(&[1]))
    });
    assert_eq!(total, Count::One);
    assert_eq!(other, Count::Zero);
}
