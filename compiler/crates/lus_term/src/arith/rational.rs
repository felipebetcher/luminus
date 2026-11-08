//! Exact rationals, the numbers of the second sort (`lang.md` 3.1).
//!
//! An unknown of the second sort is a rational, and a part is one that is
//! above zero. A fact over such unknowns is multiplied by a rational in a
//! certificate, and a counterexample gives each of them a rational value.
//!
//! A rational is a whole number over a natural number that is not zero, in
//! lowest terms, so that two rationals that mean the same thing are the same
//! value. The fields are private: every rational is made here, and none is
//! out of that shape. Nothing rounds, and nothing is a floating point number.

use std::cmp::Ordering;
use std::fmt;

use num_bigint::Sign;

use crate::arith::linear::{BigInt, gcd};
use num_bigint::BigUint;

/// A whole number over a natural number that is not zero, in lowest terms.
///
/// # Invariants
///
/// A whole number over a natural number that is not zero, in lowest terms: the
/// fields are private, and every rational is made by [`Rational::new`],
/// [`lowest`] or a conversion that keeps the shape. Two rationals that mean the
/// same thing are the same value.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Rational {
    numerator: BigInt,
    denominator: BigUint,
}

impl Rational {
    /// `numerator / denominator` in lowest terms, or `None` when the
    /// denominator is zero. The sign of the denominator goes to the
    /// numerator.
    ///
    /// # Cost
    ///
    /// One [`lowest`]: a gcd of the numerator and the denominator, a remainder
    /// per step, each allocating, then two divisions when the factor is above
    /// one.
    pub fn new(numerator: BigInt, denominator: BigInt) -> Option<Rational> {
        let numerator = match denominator.sign() {
            Sign::NoSign => return None,
            Sign::Plus => numerator,
            Sign::Minus => -numerator,
        };
        Some(lowest(numerator, denominator.magnitude().clone()))
    }

    /// The number zero.
    pub fn zero() -> Rational {
        Rational::from(BigInt::ZERO)
    }

    /// The number one, which is the whole of a cell as a part
    /// (`lang.md` 2.10).
    pub fn one() -> Rational {
        Rational::from(BigInt::from(1u32))
    }

    /// The whole number on top, which carries the sign.
    pub fn numerator(&self) -> &BigInt {
        &self.numerator
    }

    /// The number below, which is above zero.
    pub fn denominator(&self) -> &BigUint {
        &self.denominator
    }

    /// True for zero.
    pub fn is_zero(&self) -> bool {
        self.numerator == BigInt::ZERO
    }

    /// True for a number above zero.
    pub fn is_positive(&self) -> bool {
        self.numerator > BigInt::ZERO
    }

    /// True for a number below zero.
    pub fn is_negative(&self) -> bool {
        self.numerator < BigInt::ZERO
    }

    /// The number as a natural number, or `None` when it is a fraction or is
    /// below zero. It is what an unknown of the integer sort may be given.
    ///
    /// # Cost
    ///
    /// Copies the numerator: linear in its digits.
    pub fn natural(&self) -> Option<BigUint> {
        if self.denominator == BigUint::from(1u32) {
            BigUint::try_from(self.numerator.clone()).ok()
        } else {
            None
        }
    }

    /// `self + other`.
    ///
    /// # Cost
    ///
    /// Two multiplications, one addition and one [`lowest`], so one gcd for
    /// each call.
    ///
    /// # Called by
    ///
    /// [`crate::arith::linear::Linear::evaluate_at`],
    /// `lus_core::arith::translate::Reading::at`,
    /// `lus_core::arith::certificate::check`.
    pub fn add(&self, other: &Rational) -> Rational {
        let left = &self.numerator * BigInt::from(other.denominator.clone());
        let right = &other.numerator * BigInt::from(self.denominator.clone());
        lowest(left + right, &self.denominator * &other.denominator)
    }

    /// `self * other`.
    ///
    /// # Cost
    ///
    /// Two multiplications and one [`lowest`], so one gcd for each call.
    ///
    /// # Called by
    ///
    /// [`crate::arith::linear::Linear::evaluate_at`],
    /// `lus_core::arith::translate::Reading::at`,
    /// `lus_core::arith::certificate::check`.
    pub fn times(&self, other: &Rational) -> Rational {
        lowest(
            &self.numerator * &other.numerator,
            &self.denominator * &other.denominator,
        )
    }

    /// `-self`.
    ///
    /// # Cost
    ///
    /// Copies the number: linear in its digits.
    pub fn negate(&self) -> Rational {
        Rational {
            numerator: -self.numerator.clone(),
            denominator: self.denominator.clone(),
        }
    }
}

/// `numerator / denominator` with the common factor taken out. The
/// denominator is above zero.
fn lowest(numerator: BigInt, denominator: BigUint) -> Rational {
    // The greatest common divisor of zero and a number is that number, so
    // zero comes out as `0/1`.
    let factor = gcd(numerator.magnitude(), &denominator);
    if factor <= BigUint::from(1u32) {
        return Rational {
            numerator,
            denominator,
        };
    }
    Rational {
        numerator: numerator / BigInt::from(factor.clone()),
        denominator: denominator / factor,
    }
}

impl From<BigInt> for Rational {
    fn from(whole: BigInt) -> Rational {
        Rational {
            numerator: whole,
            denominator: BigUint::from(1u32),
        }
    }
}

impl From<BigUint> for Rational {
    fn from(natural: BigUint) -> Rational {
        Rational::from(BigInt::from(natural))
    }
}

impl Ord for Rational {
    /// Both denominators are above zero, so multiplying across keeps the
    /// order.
    fn cmp(&self, other: &Rational) -> Ordering {
        let left = &self.numerator * BigInt::from(other.denominator.clone());
        let right = &other.numerator * BigInt::from(self.denominator.clone());
        left.cmp(&right)
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Rational) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rational {
    /// `m/n` in lowest terms, and `m` alone when `n` is one.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.denominator == BigUint::from(1u32) {
            write!(out, "{}", self.numerator)
        } else {
            write!(out, "{}/{}", self.numerator, self.denominator)
        }
    }
}

lus_image::image_struct!(Rational {
    numerator,
    denominator
});

#[cfg(test)]
mod tests {
    use super::*;

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        Rational::new(BigInt::from(numerator), BigInt::from(denominator))
            .unwrap_or_else(Rational::zero)
    }

    #[test]
    fn a_rational_is_kept_in_lowest_terms() {
        assert_eq!(ratio(2, 4), ratio(1, 2));
        assert_eq!(ratio(6, 3), Rational::from(BigInt::from(2)));
        assert_eq!(ratio(0, 5), Rational::zero());
        assert_eq!(ratio(0, 5).denominator(), &BigUint::from(1u32));
    }

    #[test]
    fn the_sign_of_the_denominator_goes_to_the_numerator() {
        assert_eq!(ratio(1, -2), ratio(-1, 2));
        assert_eq!(ratio(-3, -6), ratio(1, 2));
        assert!(ratio(1, -2).is_negative());
    }

    #[test]
    fn a_denominator_of_zero_is_no_rational() {
        assert_eq!(Rational::new(BigInt::from(1), BigInt::ZERO), None);
    }

    #[test]
    fn rationals_add_and_multiply_exactly() {
        assert_eq!(ratio(1, 2).add(&ratio(1, 2)), Rational::one());
        assert_eq!(ratio(1, 3).add(&ratio(1, 6)), ratio(1, 2));
        assert_eq!(ratio(2, 3).times(&ratio(3, 4)), ratio(1, 2));
        assert_eq!(ratio(1, 3).add(&ratio(1, 3).negate()), Rational::zero());
    }

    #[test]
    fn rationals_are_ordered_by_their_value() {
        assert!(ratio(1, 3) < ratio(1, 2));
        assert!(ratio(-1, 2) < ratio(-1, 3));
        assert!(ratio(2, 4) <= ratio(1, 2));
    }

    #[test]
    fn a_rational_is_printed_in_lowest_terms_and_whole_when_it_is() {
        assert_eq!(ratio(2, 4).to_string(), "1/2");
        assert_eq!(ratio(-3, 6).to_string(), "-1/2");
        assert_eq!(ratio(4, 2).to_string(), "2");
        assert_eq!(Rational::zero().to_string(), "0");
    }

    #[test]
    fn only_a_whole_number_at_least_zero_is_a_natural_number() {
        assert_eq!(ratio(4, 2).natural(), Some(BigUint::from(2u32)));
        assert_eq!(ratio(1, 2).natural(), None);
        assert_eq!(ratio(-1, 1).natural(), None);
    }
}
