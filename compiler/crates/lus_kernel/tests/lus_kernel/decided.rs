//! Certificates the decision procedure finds, read by the kernel's own
//! checker (`lang.md` 3.1). The procedure only proposes: each certificate it
//! gives for a problem over rationals is given to the kernel with that
//! problem, and has to refute it there too.
//!
//! The problems are small and random, from a fixed seed, so a run is the
//! same every time. A problem the procedure solves has no certificate and is
//! only counted.

use lus_decide::omega::{Decision, decide};
use lus_kernel::certificate::check;
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::Problem;

/// How many certificates the test reads.
const CERTIFICATES: usize = 400;

/// How many problems are tried at most to find them.
const PROBLEMS: usize = 20_000;

/// A generator of numbers that is the same on every run: xorshift, 64 bits.
struct Numbers(u64);

impl Numbers {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    /// A number from `low` to `high`, both included.
    fn between(&mut self, low: i64, high: i64) -> i64 {
        let span = u64::try_from(high - low + 1).unwrap_or(1);
        low + i64::try_from(self.next() % span).unwrap_or(0)
    }

    /// True once in `of` times.
    fn once_in(&mut self, of: i64) -> bool {
        self.between(1, of) == 1
    }
}

/// A term over the first `unknowns` unknowns: a small constant, and a small
/// coefficient for each unknown it names.
fn term(numbers: &mut Numbers, unknowns: u32) -> Linear {
    Linear {
        constant: BigInt::from(numbers.between(-4, 4)),
        terms: (0..unknowns)
            .map(|unknown| (unknown, numbers.between(-3, 3)))
            .filter(|&(_, coefficient)| coefficient != 0)
            .map(|(unknown, coefficient)| (Unknown(unknown), BigInt::from(coefficient)))
            .collect(),
    }
}

/// A problem over rationals: one to three unknowns, two to seven facts, each
/// strict once in three times, and a difference once in four.
fn problem(numbers: &mut Numbers) -> Problem {
    let unknowns = u32::try_from(numbers.between(1, 3)).unwrap_or(1);
    let count = u32::try_from(numbers.between(2, 7)).unwrap_or(2);
    let facts: Vec<Linear> = (0..count).map(|_| term(numbers, unknowns)).collect();
    let strict = (0..count).filter(|_| numbers.once_in(3)).collect();
    let differ = if numbers.once_in(4) {
        vec![term(numbers, unknowns)]
    } else {
        Vec::new()
    };
    Problem {
        unknowns,
        rational: (0..unknowns).map(Unknown).collect(),
        facts,
        strict,
        differ,
        ..Problem::new()
    }
}

#[test]
fn every_certificate_the_procedure_finds_over_rationals_is_one_the_kernel_accepts() {
    let mut numbers = Numbers(0x9E37_79B9_7F4A_7C15);
    let mut proved = 0usize;
    let mut solved = 0usize;
    for _ in 0..PROBLEMS {
        if proved == CERTIFICATES {
            break;
        }
        let problem = problem(&mut numbers);
        match decide(&problem, &[]) {
            Decision::Proved(certificate) => {
                assert_eq!(
                    check(&problem, &certificate),
                    Ok(()),
                    "the kernel refuses a certificate the procedure found:\n\
                     {problem:?}\n{certificate:?}"
                );
                proved += 1;
            }
            Decision::Counterexample(_) => solved += 1,
            Decision::Undecided(values) => panic!("not decided: {values:?}"),
            Decision::Fault(why) => panic!("the procedure failed on {problem:?}: {why}"),
        }
    }
    println!("{proved} certificates accepted, {solved} problems solved");
    assert_eq!(proved, CERTIFICATES, "with {solved} problems solved");
    // The problems are not all of one kind: some have a solution.
    assert!(solved > 0);
}
