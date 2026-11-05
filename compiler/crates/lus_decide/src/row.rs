//! The term a fact of the integer search holds: a `Linear` whose numbers are
//! `Integer`s and so stay machine words while they fit.
//!
//! It keeps the shape of `Linear` (`lang.md` 3.1), sorted by unknown and with
//! no zero coefficient, so that a term read in and written back is the same
//! term, and the order of two rows is the order of the two `Linear`s.

use std::cmp::Ordering;

use lus_core::arith::int::Int;
use lus_core::arith::linear::{BigInt, Linear, Unknown};
use lus_core::nat::BigUint;

/// A constant plus a sum of coefficients times unknowns. As a fact it means
/// `constant + sum of terms >= 0`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Row {
    /// The part with no unknown.
    pub constant: Int,
    /// The coefficient of each unknown it mentions, sorted by unknown.
    pub terms: Vec<(Unknown, Int)>,
}

impl Row {
    /// The row of a term.
    pub fn of(term: &Linear) -> Row {
        Row {
            constant: Int::from(&term.constant),
            terms: term
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, Int::from(coefficient)))
                .collect(),
        }
    }

    /// The term of the row.
    pub fn linear(&self) -> Linear {
        Linear {
            constant: self.constant.to_bigint(),
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, coefficient.to_bigint()))
                .collect(),
        }
    }

    /// The row `constant + sum of terms`, sorted and with the zeroes and the
    /// repeated unknowns folded away.
    pub fn new(constant: Int, terms: Vec<(Unknown, Int)>) -> Row {
        let mut terms = terms;
        terms.sort_by_key(|(unknown, _)| *unknown);
        let mut kept: Vec<(Unknown, Int)> = Vec::with_capacity(terms.len());
        for (unknown, coefficient) in terms {
            match kept.last_mut() {
                Some((last, sum)) if *last == unknown => *sum = &*sum + &coefficient,
                _ => kept.push((unknown, coefficient)),
            }
        }
        kept.retain(|(_, coefficient)| !coefficient.is_zero());
        Row {
            constant,
            terms: kept,
        }
    }

    /// A row with no unknown.
    pub fn constant(constant: Int) -> Row {
        Row {
            constant,
            terms: Vec::new(),
        }
    }

    /// True when the row mentions no unknown.
    pub fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    /// The coefficient of `unknown`, zero when the row does not mention it.
    ///
    /// A row names a run of unknowns, so one look at its two ends settles
    /// most questions without a search. The facts of a long chain of
    /// truncated `truncated_difference`s name three unknowns each out of hundreds, and this is
    /// what keeps a round of the elimination from reading all of them.
    pub fn coefficient(&self, unknown: Unknown) -> &Int {
        match (self.terms.first(), self.terms.last()) {
            (Some((low, _)), Some((high, _))) if *low <= unknown && unknown <= *high => {
                match self.terms.binary_search_by_key(&unknown, |(at, _)| *at) {
                    Ok(index) => self.terms.get(index).map_or(&Int::ZERO, |(_, c)| c),
                    Err(_) => &Int::ZERO,
                }
            }
            _ => &Int::ZERO,
        }
    }

    /// `self * a + other * b`, in one walk over the two rows.
    pub fn combine(&self, a: &Int, other: &Row, b: &Int) -> Row {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let mut left = self.terms.iter().peekable();
        let mut right = other.terms.iter().peekable();
        loop {
            let (unknown, coefficient) = match (left.peek(), right.peek()) {
                (Some((x, c)), Some((y, d))) if x == y => {
                    let sum = &(c * a) + &(d * b);
                    left.next();
                    right.next();
                    (*x, sum)
                }
                (Some((x, c)), Some((y, _))) if x < y => {
                    left.next();
                    (*x, c * a)
                }
                (Some(_), Some((y, d))) => {
                    right.next();
                    (*y, d * b)
                }
                (Some((x, c)), None) => {
                    left.next();
                    (*x, c * a)
                }
                (None, Some((y, d))) => {
                    right.next();
                    (*y, d * b)
                }
                (None, None) => break,
            };
            if !coefficient.is_zero() {
                terms.push((unknown, coefficient));
            }
        }
        Row {
            constant: &(&self.constant * a) + &(&other.constant * b),
            terms,
        }
    }

    /// `self + other`.
    pub fn add(&self, other: &Row) -> Row {
        self.combine(&Int::ONE, other, &Int::ONE)
    }

    /// `-self`.
    pub fn negate(&self) -> Row {
        Row {
            constant: -&self.constant,
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, -coefficient))
                .collect(),
        }
    }

    /// How the row sorts against `-other`, by the coefficients and then by
    /// the constant.
    pub fn cmp_negated(&self, other: &Row) -> Ordering {
        for ((mine, by), (theirs, other_by)) in self.terms.iter().zip(&other.terms) {
            let order = mine.cmp(theirs).then_with(|| by.cmp_negated(other_by));
            if order != Ordering::Equal {
                return order;
            }
        }
        self.terms
            .len()
            .cmp(&other.terms.len())
            .then_with(|| self.constant.cmp_negated(&other.constant))
    }

    /// `self * by`, where `by` may be negative.
    pub fn times(&self, by: &Int) -> Row {
        if by.is_zero() {
            return Row::default();
        }
        Row {
            constant: &self.constant * by,
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, coefficient * by))
                .collect(),
        }
    }

    /// The row with the unknown dropped.
    pub fn without(&self, unknown: Unknown) -> Row {
        Row {
            constant: self.constant.clone(),
            terms: self
                .terms
                .iter()
                .filter(|(at, _)| *at != unknown)
                .cloned()
                .collect(),
        }
    }

    /// The greatest common divisor of the coefficients, the constant left
    /// out. It is zero for a row with no unknown.
    pub fn gcd(&self) -> Int {
        let mut factor = Int::ZERO;
        for (_, coefficient) in &self.terms {
            factor = Int::gcd(&factor, coefficient);
            if factor == Int::ONE {
                break;
            }
        }
        factor
    }

    /// The row with every coefficient and the constant divided by `by`, the
    /// constant rounded down; `None` when `by` is not above zero or does not
    /// divide every coefficient. It is `Linear::divide`, which says why the
    /// rounding is sound.
    pub fn divide(&self, by: &Int) -> Option<Row> {
        if !by.is_positive() {
            return None;
        }
        let mut terms = Vec::with_capacity(self.terms.len());
        for (unknown, coefficient) in &self.terms {
            if !coefficient.is_multiple_of(by) {
                return None;
            }
            terms.push((*unknown, coefficient.div_floor(by)?));
        }
        Some(Row {
            constant: self.constant.div_floor(by)?,
            terms,
        })
    }

    /// True when the row is at least zero under the assignment.
    pub fn holds_at(&self, values: &[BigUint]) -> bool {
        self.evaluate(values)
            .is_some_and(|value| value >= BigInt::ZERO)
    }

    /// The value of the row under an assignment, or `None` when the
    /// assignment gives no value to one of its unknowns.
    fn evaluate(&self, values: &[BigUint]) -> Option<BigInt> {
        let mut total = self.constant.to_bigint();
        for (Unknown(unknown), coefficient) in &self.terms {
            let value = values.get(*unknown as usize)?;
            total += coefficient.to_bigint() * BigInt::from(value.clone());
        }
        Some(total)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(constant: i64, terms: &[(u32, i64)]) -> Row {
        Row::of(&Linear::new(
            BigInt::from(constant),
            terms
                .iter()
                .map(|(unknown, coefficient)| (Unknown(*unknown), BigInt::from(*coefficient)))
                .collect(),
        ))
    }

    #[test]
    fn a_combination_is_the_sum_of_the_scaled_terms() {
        let a = row(1, &[(0, 2), (2, -1)]);
        let b = row(-3, &[(1, 5), (2, 2)]);
        let by = (Int::from(2u32), Int::from(1u32));
        let made = a.combine(&by.0, &b, &by.1);
        let expected = a.linear().scale(&BigUint::from(2u32)).add(&b.linear());
        assert_eq!(made.linear(), expected);
        assert_eq!(made, row(-1, &[(0, 4), (1, 5)]));
    }

    #[test]
    fn a_row_sorts_against_a_negation_as_against_the_negated_row() {
        let rows = [
            row(0, &[]),
            row(1, &[]),
            row(-1, &[(0, 1)]),
            row(1, &[(0, -1)]),
            row(2, &[(0, -1), (1, 3)]),
            row(-2, &[(0, 1), (1, -3)]),
            row(0, &[(1, 2)]),
            row(0, &[(0, 1), (1, -2)]),
        ];
        for a in &rows {
            for b in &rows {
                let by_terms = |x: &Row, y: &Row| {
                    x.terms
                        .cmp(&y.terms)
                        .then_with(|| x.constant.cmp(&y.constant))
                };
                assert_eq!(a.cmp_negated(b), by_terms(a, &b.negate()));
            }
        }
    }

    #[test]
    fn a_division_rounds_the_constant_down() {
        assert_eq!(
            row(-3, &[(0, 2)]).divide(&Int::from(2u32)),
            Some(row(-2, &[(0, 1)]))
        );
        assert_eq!(row(-3, &[(0, 3)]).divide(&Int::from(2u32)), None);
        assert_eq!(row(-3, &[(0, 4), (1, 6)]).gcd(), Int::from(2u32));
    }
}
