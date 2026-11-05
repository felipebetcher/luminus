//! Whole numbers that are machine words while they fit.
//!
//! The coefficients a search over linear arithmetic (`lang.md` 3.1) meets are
//! bounds of machine integers, lengths and indices. A `BigInt` allocates for
//! every value, so an `Integer` keeps an `i128` and moves to a `BigInt` only when
//! a result leaves its range. The numbers are unbounded either way: a result
//! that overflows is the same number in the other form.
//!
//! The word is an `i128` and not an `i64` because the bound of a `u64` is
//! past `i64::MAX`, and a fact over a `u64` times a small coefficient is
//! still well inside an `i128`.
//!
//! A number that fits in an `i128` is always held as one, so that one number
//! has one form and the derived equality and hash are the number's.

use std::cmp::Ordering;
use std::ops::{Add, Mul, Neg, Sub};

use num_bigint::{BigInt, Sign};

use crate::arith::linear;
use crate::nat::BigUint;

/// A whole number of any size.
///
/// # Invariants
///
/// A number that fits in an `i128` is always held as one: the big form never
/// holds one. So one number has one form, and the derived equality, hash and
/// order are the number's. Every constructor goes through [`Integer::of_big`] or
/// builds the small form directly.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Int(Repr);

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Repr {
    Small(i128),
    /// Never a value that fits in an `i128`.
    Big(BigInt),
}

impl Int {
    /// The number zero.
    pub const ZERO: Int = Int(Repr::Small(0));
    /// The number one.
    pub const ONE: Int = Int(Repr::Small(1));

    fn of_big(value: BigInt) -> Int {
        match i128::try_from(&value) {
            Ok(small) => Int(Repr::Small(small)),
            Err(_) => Int(Repr::Big(value)),
        }
    }

    /// The number as a `BigInt`.
    ///
    /// # Cost
    ///
    /// Copies the number: constant for a word, linear in its digits for a big
    /// one.
    pub fn to_bigint(&self) -> BigInt {
        match &self.0 {
            Repr::Small(small) => BigInt::from(*small),
            Repr::Big(big) => big.clone(),
        }
    }

    /// The absolute value as a natural number.
    ///
    /// # Cost
    ///
    /// Copies the magnitude: constant for a word, linear in its digits for a
    /// big one.
    pub fn to_magnitude(&self) -> BigUint {
        match &self.0 {
            Repr::Small(small) => BigUint::from(small.unsigned_abs()),
            Repr::Big(big) => big.magnitude().clone(),
        }
    }

    /// True for zero.
    pub fn is_zero(&self) -> bool {
        matches!(self.0, Repr::Small(0))
    }

    /// True for a number above zero.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn is_positive(&self) -> bool {
        match &self.0 {
            Repr::Small(small) => *small > 0,
            Repr::Big(big) => big.sign() == Sign::Plus,
        }
    }

    /// True for a number below zero.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn is_negative(&self) -> bool {
        match &self.0 {
            Repr::Small(small) => *small < 0,
            Repr::Big(big) => big.sign() == Sign::Minus,
        }
    }

    /// True for one and minus one.
    pub fn is_unit(&self) -> bool {
        matches!(self.0, Repr::Small(1 | -1))
    }

    /// The absolute value.
    ///
    /// # Cost
    ///
    /// Constant for a word. A big number is negated by a copy, linear in its
    /// digits.
    pub fn abs(&self) -> Int {
        if self.is_negative() {
            -self
        } else {
            self.clone()
        }
    }

    /// How the number sorts against `-other`, without making `-other`.
    ///
    /// # Cost
    ///
    /// Constant for two words. Otherwise it makes `-other` and compares, which
    /// copies `other`: linear in its digits.
    pub fn cmp_negated(&self, other: &Int) -> Ordering {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            return match b.checked_neg() {
                Some(negated) => a.cmp(&negated),
                // `-i128::MIN` is past every small number.
                None => Ordering::Less,
            };
        }
        self.cmp(&-other)
    }

    /// `self / by` rounded towards minus infinity, or `None` when `by` is
    /// zero.
    ///
    /// # Cost
    ///
    /// Constant for two words that do not overflow. Otherwise one division, one
    /// multiplication and one subtraction on `BigInt`s, each at most quadratic
    /// in the digits.
    pub fn div_floor(&self, by: &Int) -> Option<Int> {
        if by.is_zero() {
            return None;
        }
        if let (Repr::Small(value), Repr::Small(by)) = (&self.0, &by.0)
            && let (Some(quotient), Some(rest)) = (value.checked_div(*by), value.checked_rem(*by))
        {
            // The quotient rounds towards zero, which is one above the floor
            // when the division is not exact and the signs differ.
            let below = rest != 0 && (rest < 0) != (*by < 0);
            return Some(Int(Repr::Small(quotient - i128::from(below))));
        }
        let (value, by) = (self.to_bigint(), by.to_bigint());
        let quotient = &value / &by;
        let rest = &value - &quotient * &by;
        let below = rest.sign() != Sign::NoSign
            && (rest.sign() == Sign::Minus) != (by.sign() == Sign::Minus);
        Some(Int::of_big(if below { quotient - 1u32 } else { quotient }))
    }

    /// True when `by` divides the number. Zero divides only zero.
    ///
    /// # Cost
    ///
    /// Constant for two words. Otherwise one remainder on `BigInt`s, which
    /// copies both numbers.
    pub fn is_multiple_of(&self, by: &Int) -> bool {
        if by.is_zero() {
            return self.is_zero();
        }
        match (&self.0, &by.0) {
            (Repr::Small(value), Repr::Small(by)) => value.unsigned_abs() % by.unsigned_abs() == 0,
            _ => (self.to_bigint() % by.to_bigint()).sign() == Sign::NoSign,
        }
    }

    /// The greatest common divisor of the two absolute values. It is the
    /// absolute value of `a` when `b` is zero, and zero when both are.
    ///
    /// # Cost
    ///
    /// Euclid's algorithm, one remainder per step and a number of steps
    /// logarithmic in the smaller number. Two numbers that fit a `u64` run on
    /// machine words, two that fit a `u128` on double words. Any other pair
    /// goes through [`linear::gcd`], where each step allocates.
    pub fn gcd(a: &Int, b: &Int) -> Int {
        if let (Repr::Small(a), Repr::Small(b)) = (&a.0, &b.0) {
            let (mut a, mut b) = (a.unsigned_abs(), b.unsigned_abs());
            // A remainder of words is far cheaper than one of double words,
            // and the numbers here are nearly always words.
            if let (Ok(mut x), Ok(mut y)) = (u64::try_from(a), u64::try_from(b)) {
                while y != 0 {
                    (x, y) = (y, x % y);
                }
                return Int(Repr::Small(i128::from(x)));
            }
            while b != 0 {
                (a, b) = (b, a % b);
            }
            return match i128::try_from(a) {
                Ok(small) => Int(Repr::Small(small)),
                Err(_) => Int(Repr::Big(BigInt::from(a))),
            };
        }
        Int::from(linear::gcd(&a.to_magnitude(), &b.to_magnitude()))
    }
}

impl Default for Int {
    fn default() -> Int {
        Int::ZERO
    }
}

impl From<i64> for Int {
    fn from(value: i64) -> Int {
        Int(Repr::Small(i128::from(value)))
    }
}

impl From<u32> for Int {
    fn from(value: u32) -> Int {
        Int(Repr::Small(i128::from(value)))
    }
}

impl From<BigInt> for Int {
    fn from(value: BigInt) -> Int {
        Int::of_big(value)
    }
}

impl From<&BigInt> for Int {
    fn from(value: &BigInt) -> Int {
        match i128::try_from(value) {
            Ok(small) => Int(Repr::Small(small)),
            Err(_) => Int(Repr::Big(value.clone())),
        }
    }
}

impl From<BigUint> for Int {
    fn from(value: BigUint) -> Int {
        Int::of_big(BigInt::from(value))
    }
}

impl From<&BigUint> for Int {
    fn from(value: &BigUint) -> Int {
        match i128::try_from(value) {
            Ok(small) => Int(Repr::Small(small)),
            Err(_) => Int(Repr::Big(BigInt::from(value.clone()))),
        }
    }
}

impl Ord for Int {
    fn cmp(&self, other: &Int) -> Ordering {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => a.cmp(b),
            (Repr::Big(a), Repr::Big(b)) => a.cmp(b),
            // A big number lies outside the range of every small one, so its
            // sign says which side.
            (Repr::Small(_), Repr::Big(big)) => match big.sign() {
                Sign::Minus => Ordering::Greater,
                _ => Ordering::Less,
            },
            (Repr::Big(big), Repr::Small(_)) => match big.sign() {
                Sign::Minus => Ordering::Less,
                _ => Ordering::Greater,
            },
        }
    }
}

impl PartialOrd for Int {
    fn partial_cmp(&self, other: &Int) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Add<&Int> for &Int {
    type Output = Int;

    fn add(self, other: &Int) -> Int {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => match a.checked_add(*b) {
                Some(small) => Int(Repr::Small(small)),
                None => Int::of_big(BigInt::from(*a) + BigInt::from(*b)),
            },
            _ => Int::of_big(self.to_bigint() + other.to_bigint()),
        }
    }
}

impl Sub<&Int> for &Int {
    type Output = Int;

    fn sub(self, other: &Int) -> Int {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => match a.checked_sub(*b) {
                Some(small) => Int(Repr::Small(small)),
                None => Int::of_big(BigInt::from(*a) - BigInt::from(*b)),
            },
            _ => Int::of_big(self.to_bigint() - other.to_bigint()),
        }
    }
}

impl Mul<&Int> for &Int {
    type Output = Int;

    fn mul(self, other: &Int) -> Int {
        match (&self.0, &other.0) {
            (Repr::Small(a), Repr::Small(b)) => match a.checked_mul(*b) {
                Some(small) => Int(Repr::Small(small)),
                None => Int::of_big(BigInt::from(*a) * BigInt::from(*b)),
            },
            _ => Int::of_big(self.to_bigint() * other.to_bigint()),
        }
    }
}

impl Neg for &Int {
    type Output = Int;

    fn neg(self) -> Int {
        match &self.0 {
            Repr::Small(small) => match small.checked_neg() {
                Some(negated) => Int(Repr::Small(negated)),
                None => Int::of_big(-BigInt::from(*small)),
            },
            Repr::Big(big) => Int::of_big(-big.clone()),
        }
    }
}

impl Neg for Int {
    type Output = Int;

    fn neg(self) -> Int {
        match self.0 {
            Repr::Small(small) => match small.checked_neg() {
                Some(negated) => Int(Repr::Small(negated)),
                None => Int::of_big(-BigInt::from(small)),
            },
            Repr::Big(big) => Int::of_big(-big),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(value: i128) -> Int {
        Int(Repr::Small(value))
    }

    fn big(value: i128) -> BigInt {
        BigInt::from(value)
    }

    #[test]
    fn a_result_past_the_word_is_the_same_number() {
        let max = int(i128::MAX);
        let min = int(i128::MIN);
        let past = &max + &Int::ONE;
        assert_eq!(past.to_bigint(), big(i128::MAX) + 1u32);
        assert_eq!(&past - &Int::ONE, max);
        assert_eq!((&max * &max).to_bigint(), big(i128::MAX) * i128::MAX);
        assert_eq!((-&min).to_bigint(), -big(i128::MIN));
        assert_eq!(-(-&min), min);
        assert_eq!(&min - &Int::ONE, Int::from(big(i128::MIN) - 1u32));
        assert_eq!(
            min.abs().to_magnitude(),
            BigUint::from(i128::MIN.unsigned_abs())
        );
    }

    #[test]
    fn a_number_back_in_the_word_is_held_as_a_word() {
        let past = &int(i128::MAX) + &Int::ONE;
        assert_eq!(&past - &int(2), int(i128::MAX - 1));
        assert_eq!(Int::from(big(7)), int(7));
        assert_eq!(
            Int::from(&BigUint::from(u64::MAX)),
            int(i128::from(u64::MAX))
        );
    }

    #[test]
    fn the_order_holds_across_the_two_forms() {
        let above = &int(i128::MAX) + &Int::ONE;
        let below = &int(i128::MIN) - &Int::ONE;
        assert!(below < int(i128::MIN));
        assert!(int(i128::MAX) < above);
        assert!(below < above);
        assert!(below.is_negative() && above.is_positive());
    }

    #[test]
    fn a_number_sorts_against_a_negation_as_against_the_negated_number() {
        let past = &int(i128::MAX) + &int(2);
        let numbers = [
            int(0),
            int(3),
            int(-3),
            int(i128::MIN),
            int(i128::MAX),
            past.clone(),
            -&past,
        ];
        for a in &numbers {
            for b in &numbers {
                assert_eq!(a.cmp_negated(b), a.cmp(&-b));
            }
        }
    }

    #[test]
    fn the_division_rounds_down() {
        let floor = |a: i128, b: i128| int(a).div_floor(&int(b));
        assert_eq!(floor(-1, 2), Some(int(-1)));
        assert_eq!(floor(-4, 2), Some(int(-2)));
        assert_eq!(floor(5, 2), Some(int(2)));
        assert_eq!(floor(5, -2), Some(int(-3)));
        assert_eq!(floor(-5, -2), Some(int(2)));
        assert_eq!(floor(1, 0), None);
        assert_eq!(floor(i128::MIN, -1), Some(-int(i128::MIN)));
        let wide = &int(i128::MAX) * &int(4);
        assert_eq!(
            wide.div_floor(&int(-3)),
            Some(Int::from(big(i128::MAX) * -4 / 3 - 1))
        );
        assert_eq!((-&wide).div_floor(&int(4)), Some(-int(i128::MAX)));
    }

    #[test]
    fn the_gcd_reads_the_absolute_values() {
        assert_eq!(Int::gcd(&int(-6), &int(4)), int(2));
        assert_eq!(Int::gcd(&int(0), &int(-5)), int(5));
        assert_eq!(Int::gcd(&int(0), &int(0)), int(0));
        assert_eq!(Int::gcd(&int(1 << 100), &int(3 << 90)), int(1 << 90));
        assert_eq!(Int::gcd(&int(i128::MIN), &int(0)), -int(i128::MIN));
        let wide = &int(i128::MAX) * &int(6);
        assert_eq!(Int::gcd(&wide, &int(4)), int(2));
        assert!(wide.is_multiple_of(&int(3)) && !wide.is_multiple_of(&int(4)));
        assert!(int(i128::MIN).is_multiple_of(&int(-1)));
    }
}
