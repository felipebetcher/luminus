//! The failing files: every case of `compiler/tests/elab/fail/`, run as
//! `lus check --root case=CASE --root std=std CASE/main.lus`.
//!
//! A case is a folder with a `main.lus` and what else it needs. The real
//! `std/` is the second root, so a case writes `Natural` and `Unit` and gets
//! the prelude every program gets.
//!
//! The checks of each case are the ones of `support::failing`.

mod support;

use lus_testkit::repo_root;

/// Every code the checker can raise has a case, except LUS9003, a defect of
/// the compiler, which no program can ask for, and LUS2016, an operator of
/// the machine in a position that runs where nothing binds it in front,
/// which every form of the grammar that runs stands under a statement for
/// (`lang.md` 2.12). LUS3001, LUS3002 and LUS3003, the codes of a hole the
/// checker decides (`lang.md` section 3), are covered by
/// `compiler/tests/holes/fail/`, where each of them has a case with its
/// counterexample.
const CODES: &[&str] = &[
    "LUS1004", "LUS1005", "LUS2001", "LUS2002", "LUS2003", "LUS2006", "LUS2008", "LUS2009",
    "LUS2010", "LUS2011", "LUS2012", "LUS2013", "LUS2014", "LUS2015", "LUS2020", "LUS2024",
    "LUS2025", "LUS2046", "LUS2052", "LUS2053", "LUS2054", "LUS5005", "LUS9002",
];

fn main() {
    support::failing::main(
        repo_root().join("compiler/tests/elab/fail"),
        CODES,
        "a_hole_that_nothing_fixes",
    )
}
