//! The order of the locals a closed goal is made over (`lang.md` 3.1): the
//! scope's own where each type mentions only earlier ones, and otherwise one
//! where it does.

use std::collections::BTreeMap;

use lus_elab::holes::binder_order;
use lus_term::ids::Lvl;

fn order(mentions: &[(u32, &[u32])]) -> Option<Vec<u32>> {
    let map: BTreeMap<Lvl, Vec<Lvl>> = mentions
        .iter()
        .map(|(level, needs)| (Lvl(*level), needs.iter().map(|need| Lvl(*need)).collect()))
        .collect();
    binder_order(&map).map(|placed| placed.iter().map(|level| level.0).collect())
}

#[test]
fn the_order_of_the_scope_stands_when_it_holds() {
    assert_eq!(
        order(&[(0, &[]), (1, &[0]), (2, &[0, 1])]),
        Some(vec![0, 1, 2])
    );
    assert_eq!(order(&[(1, &[]), (4, &[1]), (7, &[])]), Some(vec![1, 4, 7]));
}

#[test]
fn a_type_that_mentions_a_later_local_moves_it_after_that_one() {
    // The first local's type mentions the second, as `v: Vect(n)` does once
    // `n` is `.Successor(k)` with `k` bound after `v`.
    assert_eq!(
        order(&[(1, &[2]), (2, &[]), (3, &[1])]),
        Some(vec![2, 1, 3])
    );
}

#[test]
fn a_ring_of_mentions_has_no_order() {
    assert_eq!(order(&[(1, &[2]), (2, &[1])]), None);
}

#[test]
fn nothing_needed_needs_no_order() {
    assert_eq!(order(&[]), Some(Vec::new()));
}
