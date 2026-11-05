//! The edit distance, and the near names an error offers when a name is not
//! found.

/// The largest distance a name may be from the one that was written and still
/// be offered.
pub const NEAR: usize = 2;
/// How many near names an error offers at most.
pub const MOST: usize = 3;

/// The number of inserts, deletes and replaces that turn one name into the
/// other, each of them counting one.
pub fn distance(from: &str, to: &str) -> usize {
    // Characters and not bytes, so that a name the lexer accepts can never
    // make the distance count one letter twice.
    let left: Vec<char> = from.chars().collect();
    let right: Vec<char> = to.chars().collect();
    // Two rows of the table are enough: a cell reads the row above it and the
    // cell to its left.
    let mut above: Vec<usize> = (0..=right.len()).collect();
    let mut row: Vec<usize> = vec![0; right.len().saturating_add(1)];
    for (down, one) in left.iter().enumerate() {
        if let Some(first) = row.first_mut() {
            *first = down.saturating_add(1);
        }
        for (across, other) in right.iter().enumerate() {
            let replace = above.get(across).copied().unwrap_or(0) + usize::from(one != other);
            let delete = above.get(across + 1).copied().unwrap_or(0) + 1;
            let insert = row.get(across).copied().unwrap_or(0) + 1;
            if let Some(cell) = row.get_mut(across + 1) {
                *cell = replace.min(delete).min(insert);
            }
        }
        std::mem::swap(&mut above, &mut row);
    }
    above.last().copied().unwrap_or(0)
}

/// The names of `candidates` that are worth offering for `name`: at most
/// [`MOST`], within [`NEAR`], by distance and then by bytes. The name itself is
/// never offered.
pub fn closest(name: &str, candidates: &[&str]) -> Vec<String> {
    let mut found: Vec<(usize, &str)> = candidates
        .iter()
        .filter(|candidate| **candidate != name)
        .filter_map(|candidate| {
            let far = distance(name, candidate);
            (far <= NEAR).then_some((far, *candidate))
        })
        .collect();
    found.sort_by(|(one, left), (other, right)| {
        (one, left.as_bytes()).cmp(&(other, right.as_bytes()))
    });
    found
        .into_iter()
        .take(MOST)
        .map(|(_, candidate)| candidate.to_string())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_distance_of_a_name_to_itself_is_nothing() {
        assert_eq!(distance("array_list", "array_list"), 0);
        assert_eq!(distance("", ""), 0);
    }

    #[test]
    fn an_empty_name_is_as_far_as_the_other_is_long() {
        assert_eq!(distance("", "new"), 3);
        assert_eq!(distance("new", ""), 3);
    }

    #[test]
    fn one_edit_counts_one() {
        // Insert, delete, replace.
        assert_eq!(distance("nw", "new"), 1);
        assert_eq!(distance("new", "nw"), 1);
        assert_eq!(distance("net", "new"), 1);
    }

    #[test]
    fn two_letters_that_swap_places_are_two_edits() {
        assert_eq!(distance("new", "nwe"), 2);
        assert_eq!(distance("get", "gte"), 2);
    }

    #[test]
    fn the_distance_reads_the_same_both_ways() {
        assert_eq!(distance("shrink", "new"), distance("new", "shrink"));
        assert_eq!(
            distance("alloc_array", "alloc_cell"),
            distance("alloc_cell", "alloc_array")
        );
        assert_eq!(distance("alloc_array", "alloc_cell"), 5);
    }

    #[test]
    fn a_name_of_letters_of_more_than_one_byte_counts_letters() {
        assert_eq!(distance("é", "e"), 1);
        assert_eq!(distance("ééé", ""), 3);
    }

    #[test]
    fn only_the_near_names_are_offered() {
        assert_eq!(closest("nw", &["new", "get"]), vec!["new".to_string()]);
        assert!(closest("shrink", &["new", "get"]).is_empty());
    }

    #[test]
    fn the_name_itself_is_never_offered() {
        assert!(closest("new", &["new"]).is_empty());
        assert_eq!(closest("new", &["new", "nw"]), vec!["nw".to_string()]);
    }

    #[test]
    fn the_nearest_name_comes_first() {
        // `get` is one edit away, `set` and `got` two.
        assert_eq!(
            closest("gat", &["got", "get", "set"]),
            vec!["get".to_string(), "got".to_string(), "set".to_string()]
        );
    }

    #[test]
    fn names_of_one_distance_come_out_by_bytes() {
        // All three are one edit from `at`, so the order is the one of bytes,
        // in which the capital comes first.
        assert_eq!(
            closest("at", &["cat", "bat", "Bat"]),
            vec!["Bat".to_string(), "bat".to_string(), "cat".to_string()]
        );
    }

    #[test]
    fn at_most_three_names_are_offered() {
        let found = closest("at", &["bat", "cat", "eat", "fat", "hat"]);
        assert_eq!(
            found,
            vec!["bat".to_string(), "cat".to_string(), "eat".to_string()]
        );
    }

    #[test]
    fn nothing_is_offered_for_no_candidate() {
        assert!(closest("new", &[]).is_empty());
    }
}
