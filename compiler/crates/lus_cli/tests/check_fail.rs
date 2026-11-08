//! The failing files of the passes over the core: every case of
//! `compiler/tests/check/fail/`, run as
//! `lus check --root case=CASE --root std=std CASE/main.lus`.
//!
//! A case is a folder with a `main.lus` and what else it needs. The real
//! `std/` is the second root, so a case writes `Natural` and `Heap` and gets
//! the library every program gets.
//!
//! The checks of each case are the ones of `support::failing`.

mod support;

use lus_testkit::repo_root;

/// Every code of usage and of recursion (`lang.md` section 8, phases 4
/// and 5), and the instances of a cycle that grow (LUS6004). Each one has a
/// case here.
const CODES: &[&str] = &[
    "LUS4001", "LUS4002", "LUS4003", "LUS4004", "LUS5001", "LUS5002", "LUS5003", "LUS5004",
    "LUS5005", "LUS6004",
];

fn main() {
    support::failing::main(
        repo_root().join("compiler/tests/check/fail"),
        CODES,
        "an_owned_name_that_is_not_used",
    )
}
