// binary_search.rs
// Source: Rosetta Code, task "Binary search", section Rust, copied unchanged.
// https://rosettacode.org/wiki/Binary_search#Rust
// License: GNU Free Documentation License 1.2, as all Rosetta Code content.

fn binary_search<T:PartialOrd>(searchvalue: T, v: &[T] ) -> Option<usize> {
    let mut lower = 0 as usize;
    let mut upper = v.len();
    while upper > lower {
        let mid = lower + (upper - lower) / 2;
        if v[mid] == searchvalue {
            return Some(mid);
        } else if searchvalue < v[mid] {
            upper = mid;
        } else {
            lower = mid + 1;
        }
    }
    None
}
