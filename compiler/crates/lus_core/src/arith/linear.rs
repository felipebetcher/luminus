//! Linear terms over unknown numbers (`lang.md` 3.1).
//!
//! A goal and its hypotheses are read as inequalities between unknowns. An
//! unknown of the integer sort stands for a natural number, so its `x >= 0`
//! never has to be written down; one of the rational sort stands for a
//! rational and carries no bound. A term is a constant plus a sum of
//! coefficients times unknowns. The coefficients are signed, because a
//! hypothesis `a <= b` is read as `b - a >= 0`. They are whole numbers in both
//! sorts: a fact over rationals times a common denominator is the same fact.
//!
//! A term is kept sorted by unknown and with no zero coefficient, so that two
//! terms that mean the same thing are the same value. Every constructor here
//! keeps that shape, and the fields are public only to be read.

use num_bigint::Sign;

pub use num_bigint::BigInt;

use crate::arith::rational::Rational;
use crate::nat::BigUint;

/// One unknown of a problem, numbered from zero.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Unknown(pub u32);

/// A constant plus a sum of coefficients times unknowns.
///
/// The terms are sorted by unknown and no coefficient is zero. As a fact it
/// means `constant + sum of terms >= 0`.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Linear {
    /// The part with no unknown.
    pub constant: BigInt,
    /// The coefficient of each unknown it mentions, sorted by unknown.
    pub terms: Vec<(Unknown, BigInt)>,
}

impl Linear {
    /// The term `constant + sum of terms`, sorted and with the zeroes and the
    /// repeated unknowns folded away.
    pub fn new(constant: BigInt, terms: Vec<(Unknown, BigInt)>) -> Linear {
        let mut terms = terms;
        terms.sort_by_key(|(unknown, _)| *unknown);
        let mut kept: Vec<(Unknown, BigInt)> = Vec::with_capacity(terms.len());
        for (unknown, coefficient) in terms {
            match kept.last_mut() {
                Some((last, sum)) if *last == unknown => *sum += coefficient,
                _ => kept.push((unknown, coefficient)),
            }
        }
        kept.retain(|(_, coefficient)| *coefficient != BigInt::ZERO);
        Linear {
            constant,
            terms: kept,
        }
    }

    /// The term `0`.
    pub fn zero() -> Linear {
        Linear::default()
    }

    /// A term with no unknown.
    pub fn constant(constant: BigInt) -> Linear {
        Linear {
            constant,
            terms: Vec::new(),
        }
    }

    /// The term `unknown`, with coefficient one. As a fact it is the `x >= 0`
    /// that every unknown of the integer sort carries (`lang.md` 3.1).
    pub fn unknown(unknown: Unknown) -> Linear {
        Linear {
            constant: BigInt::ZERO,
            terms: vec![(unknown, BigInt::from(1u32))],
        }
    }

    /// True when the term mentions no unknown.
    pub fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    /// True when the term has the shape every constructor here gives: sorted
    /// by unknown, each unknown once, no zero coefficient.
    ///
    /// The fields are public, so a term can be written by hand; what the
    /// trusted checker reads is put through this first, so that two terms
    /// that mean the same thing compare equal.
    pub fn is_normal(&self) -> bool {
        let mut last: Option<Unknown> = None;
        for (unknown, coefficient) in &self.terms {
            if *coefficient == BigInt::ZERO || last.is_some_and(|last| last >= *unknown) {
                return false;
            }
            last = Some(*unknown);
        }
        true
    }

    /// The coefficient of `unknown`, zero when the term does not mention it.
    pub fn coefficient(&self, unknown: Unknown) -> BigInt {
        match self.terms.binary_search_by_key(&unknown, |(at, _)| *at) {
            Ok(index) => match self.terms.get(index) {
                Some((_, coefficient)) => coefficient.clone(),
                None => BigInt::ZERO,
            },
            Err(_) => BigInt::ZERO,
        }
    }

    /// The largest unknown the term mentions, or `None` for a constant. It
    /// says which problems the term fits in.
    ///
    /// It is the largest and not a count, so that a term over the very last
    /// unknown a `u32` can name is still compared and not counted past the
    /// end of the type.
    pub fn last_unknown(&self) -> Option<Unknown> {
        self.terms.last().map(|(unknown, _)| *unknown)
    }

    /// `self + other`.
    pub fn add(&self, other: &Linear) -> Linear {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        terms.extend(self.terms.iter().cloned());
        terms.extend(other.terms.iter().cloned());
        Linear::new(&self.constant + &other.constant, terms)
    }

    /// `-self`. A fact `t >= 0` and a fact `-t >= 0` together say `t = 0`.
    pub fn negate(&self) -> Linear {
        Linear {
            constant: -self.constant.clone(),
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, -coefficient.clone()))
                .collect(),
        }
    }

    /// `self * by`. The multiplier is a natural number, so a fact stays a
    /// fact: multiplying `t >= 0` by a negative number would turn it around.
    pub fn scale(&self, by: &BigUint) -> Linear {
        if *by == BigUint::ZERO {
            return Linear::zero();
        }
        let by = BigInt::from(by.clone());
        Linear {
            constant: &self.constant * &by,
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, coefficient * &by))
                .collect(),
        }
    }

    /// The value of the term under an assignment, or `None` when the
    /// assignment gives no value to one of its unknowns.
    pub fn evaluate(&self, values: &[BigUint]) -> Option<BigInt> {
        let mut total = self.constant.clone();
        for (Unknown(unknown), coefficient) in &self.terms {
            let value = values.get(*unknown as usize)?;
            total += coefficient * BigInt::from(value.clone());
        }
        Some(total)
    }

    /// The value of the term under an assignment of rationals, or `None`
    /// when the assignment gives no value to one of its unknowns.
    pub fn evaluate_at(&self, values: &[Rational]) -> Option<Rational> {
        let mut total = Rational::from(self.constant.clone());
        for (Unknown(unknown), coefficient) in &self.terms {
            let value = values.get(*unknown as usize)?;
            total = total.add(&value.times(&Rational::from(coefficient.clone())));
        }
        Some(total)
    }

    /// The greatest common divisor of the coefficients, the constant left
    /// out. It is zero for a term with no unknown.
    pub fn gcd(&self) -> BigUint {
        let mut factor = BigUint::ZERO;
        for (_, coefficient) in &self.terms {
            factor = gcd(&factor, coefficient.magnitude());
        }
        factor
    }

    /// The term with every coefficient and the constant divided by `by`, the
    /// constant rounded down.
    ///
    /// `None` when `by` is zero or does not divide every coefficient. For a
    /// fact `t >= 0` this is sound: the sum of the divided terms is a whole
    /// number, so it is at least the smallest whole number above
    /// `-constant / by`.
    pub fn divide(&self, by: &BigUint) -> Option<Linear> {
        if *by == BigUint::ZERO {
            return None;
        }
        let divisor = BigInt::from(by.clone());
        let mut terms = Vec::with_capacity(self.terms.len());
        for (unknown, coefficient) in &self.terms {
            if coefficient % &divisor != BigInt::ZERO {
                return None;
            }
            terms.push((*unknown, coefficient / &divisor));
        }
        Some(Linear {
            constant: divide_rounding_down(&self.constant, &divisor),
            terms,
        })
    }
}

/// The greatest common divisor of two natural numbers. It is `a` when `b` is
/// zero, and zero when both are.
pub fn gcd(a: &BigUint, b: &BigUint) -> BigUint {
    let mut a = a.clone();
    let mut b = b.clone();
    while b != BigUint::ZERO {
        let rest = &a % &b;
        a = b;
        b = rest;
    }
    a
}

/// `value / by` rounded towards minus infinity. `by` is above zero.
///
/// The division of `num-bigint` rounds towards zero, so for a negative
/// constant it stops one short of the floor: `2x - 3 >= 0` would give
/// `x - 1 >= 0` where the floor gives `x - 2 >= 0`. That is still true, but it
/// is weaker, and the weaker fact proves less: `2x = 2y + 1` is refuted only
/// because the floor is taken on both halves. Rounding further down than the
/// floor is the direction that would be false, and nothing here does it.
fn divide_rounding_down(value: &BigInt, by: &BigInt) -> BigInt {
    let quotient = value / by;
    let rest = value - &quotient * by;
    if rest.sign() == Sign::Minus {
        quotient - 1u32
    } else {
        quotient
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(value: i64) -> BigInt {
        BigInt::from(value)
    }

    fn nat(value: u64) -> BigUint {
        BigUint::from(value)
    }

    #[test]
    fn a_term_is_sorted_and_has_no_zero_coefficient() {
        let term = Linear::new(
            int(3),
            vec![
                (Unknown(2), int(1)),
                (Unknown(0), int(4)),
                (Unknown(1), int(0)),
            ],
        );
        assert_eq!(term.terms, vec![(Unknown(0), int(4)), (Unknown(2), int(1))]);
        assert_eq!(term.constant, int(3));
    }

    #[test]
    fn repeated_unknowns_are_added_up_and_may_cancel() {
        let term = Linear::new(
            int(0),
            vec![
                (Unknown(1), int(2)),
                (Unknown(1), int(-2)),
                (Unknown(0), int(1)),
                (Unknown(0), int(1)),
            ],
        );
        assert_eq!(term.terms, vec![(Unknown(0), int(2))]);
    }

    #[test]
    fn a_term_says_which_unknowns_it_mentions() {
        let term = Linear::new(int(0), vec![(Unknown(5), int(1))]);
        assert_eq!(term.last_unknown(), Some(Unknown(5)));
        assert_eq!(term.coefficient(Unknown(5)), int(1));
        assert_eq!(term.coefficient(Unknown(4)), int(0));
        assert_eq!(Linear::constant(int(7)).last_unknown(), None);
        assert!(Linear::constant(int(7)).is_constant());
    }

    #[test]
    fn the_constant_is_rounded_down_and_not_towards_zero() {
        assert_eq!(divide_rounding_down(&int(-1), &int(2)), int(-1));
        assert_eq!(divide_rounding_down(&int(-4), &int(2)), int(-2));
        assert_eq!(divide_rounding_down(&int(5), &int(2)), int(2));
        assert_eq!(divide_rounding_down(&int(0), &int(3)), int(0));
    }

    #[test]
    fn the_gcd_of_the_coefficients_of_a_constant_is_zero() {
        assert_eq!(Linear::constant(int(6)).gcd(), nat(0));
        assert_eq!(gcd(&nat(0), &nat(0)), nat(0));
        assert_eq!(gcd(&nat(0), &nat(5)), nat(5));
    }
}
