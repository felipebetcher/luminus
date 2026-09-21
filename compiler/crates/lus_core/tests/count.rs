//! What the tree of uses does with a path that is nested past the depth limit
//! (m3.md 6.1). The tables and the shape itself are tested next to the code;
//! this one needs a stack of its own, because reaching the limit is ten
//! thousand frames.

use lus_core::check::count::{Count, Tree, Uses};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::ids::Origin;

#[test]
fn a_path_nested_past_the_limit_is_too_deep_and_not_a_crash() {
    let answer = lus_testkit::with_big_stack(|| {
        let mut tree = Tree::new();
        let path: Vec<u32> = (0..MAX_DEPTH.saturating_add(20)).collect();
        let uses = Uses::once(Count::One, Origin(1), None);
        tree.add_at(&path, &uses, 0).err()
    });
    assert_eq!(answer, Some(CoreError::TooDeep));
}

#[test]
fn a_tree_that_is_deep_but_inside_the_limit_is_read_leaf_by_leaf() {
    let (total, other) = lus_testkit::with_big_stack(|| {
        let mut tree = Tree::new();
        let path: Vec<u32> = (0..1_000).collect();
        let uses = Uses::once(Count::One, Origin(1), None);
        assert_eq!(tree.add_at(&path, &uses, 0), Ok(()));
        (tree.total_at(&path), tree.total_at(&[1]))
    });
    assert_eq!(total, Count::One);
    assert_eq!(other, Count::Zero);
}
