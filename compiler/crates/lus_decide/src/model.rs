//! A counterexample: one number for each unknown, checked against the
//! problem (`lang.md` 3.1).
//!
//! The search takes the unknowns out of a problem one at a time, and writes
//! down for each one every fact that mentioned it. Reading that list backwards
//! gives a value for each unknown: a fact that named an unknown names, besides
//! it, only unknowns taken out after it, so their values are already in hand
//! when its turn comes.
//!
//! Not every unknown here is one of the problem's. Taking an equality out
//! makes one of its own, which stands for an integer combination of the
//! problem's unknowns and may be negative; only the problem's unknowns are
//! natural numbers (`lang.md` 3.1).
//!
//! The smallest value in range is taken first, so the same problem always
//! gives the same numbers. When no value fits, the walk goes back and moves
//! the unknown before it: an unknown that a fact ties to a fraction of another
//! has a value for some of the values the one before it can take and none for
//! the rest.
//!
//! An unknown of the rational sort needs none of that. Taking one out loses
//! no solution, so the walk never goes back: whatever the unknowns after it
//! were given, the facts that named it leave it a value, and it is a
//! rational, exact, with no rounding anywhere.

use lus_core::arith::linear::{BigInt, Linear, Unknown};
use lus_core::arith::rational::Rational;

/// How many values of one unknown the walk back tries before it gives up on
/// it and moves the unknown before it.
const WIDTH: u32 = 8;

/// How many unknowns the walk back gives a value to in all, counting the ones
/// it takes back. It ends, whatever it is given.
const STEPS: u32 = 4096;

/// One unknown taken out of a problem, with every fact that mentioned it.
///
/// A fact is kept as it stood before the unknown went: the coefficient the
/// unknown had, and the rest of the term.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Elimination {
    /// The unknown that was taken out.
    pub unknown: Unknown,
    /// True for an unknown of the problem, which is a natural number; false
    /// for one the search made, which has no sign.
    pub natural: bool,
    /// Each fact that mentioned it, as its coefficient there and the rest.
    pub bounds: Vec<(BigInt, Linear)>,
}

/// A value for each of `slots` unknowns, taking the eliminations backwards, or
/// `None` when no assignment comes out of them.
///
/// The answer is not a solution of any problem by itself: what calls this
/// checks it against the facts it started from.
pub fn reconstruct(slots: u32, eliminations: &[Elimination]) -> Option<Vec<BigInt>> {
    let mut values = vec![BigInt::ZERO; slots as usize];
    let mut frames: Vec<Frame> = Vec::new();
    let mut spent: u32 = 0;
    loop {
        let left = eliminations.len().checked_sub(frames.len())?;
        if left == 0 {
            return Some(values);
        }
        spent = spent.saturating_add(1);
        if spent > STEPS {
            return None;
        }
        let elimination = eliminations.get(left - 1)?;
        match start(elimination, &values) {
            Some(frame) => {
                set(&mut values, frame.unknown, &frame.value)?;
                frames.push(frame);
            }
            None => {
                if !back(&mut frames, &mut values) {
                    return None;
                }
            }
        }
    }
}

/// One unknown the walk has given a value to, and what else it could take.
struct Frame {
    unknown: Unknown,
    value: BigInt,
    low: Option<BigInt>,
    high: Option<BigInt>,
    /// True when the next value to try is one above, false when one below.
    up: bool,
    tried: u32,
}

/// The first value of an unknown: the smallest its facts leave it, or the
/// largest when nothing bounds it from below, or zero when nothing bounds it
/// at all.
fn start(elimination: &Elimination, values: &[BigInt]) -> Option<Frame> {
    let (low, high) = range(elimination, values)?;
    let (value, up) = match (&low, &high) {
        (Some(at), _) => (at.clone(), true),
        (None, Some(at)) => (at.clone(), false),
        (None, None) => (BigInt::ZERO, true),
    };
    Some(Frame {
        unknown: elimination.unknown,
        value,
        low,
        high,
        up,
        tried: 1,
    })
}

/// Moves the last unknown that has another value left and forgets the ones
/// after it. False when there is none, so the walk has no assignment.
fn back(frames: &mut Vec<Frame>, values: &mut [BigInt]) -> bool {
    while let Some(mut frame) = frames.pop() {
        let next = if frame.up {
            &frame.value + 1u32
        } else {
            &frame.value - 1u32
        };
        let room = if frame.up {
            frame.high.as_ref().is_none_or(|at| next <= *at)
        } else {
            frame.low.as_ref().is_none_or(|at| next >= *at)
        };
        if frame.tried < WIDTH && room {
            frame.tried = frame.tried.saturating_add(1);
            frame.value = next;
            if set(values, frame.unknown, &frame.value).is_none() {
                return false;
            }
            frames.push(frame);
            return true;
        }
        if let Some(slot) = values.get_mut(frame.unknown.0 as usize) {
            *slot = BigInt::ZERO;
        }
    }
    false
}

/// The smallest and the largest value the unknown may take under its facts at
/// `values`, either of them open, or `None` when none fits.
#[allow(clippy::type_complexity)]
fn range(elimination: &Elimination, values: &[BigInt]) -> Option<(Option<BigInt>, Option<BigInt>)> {
    // An unknown of the problem is a natural number, so zero bounds it from
    // below even where no fact does (`lang.md` 3.1). One the search made
    // stands for a combination of those and has no sign.
    let mut low: Option<BigInt> = elimination.natural.then_some(BigInt::ZERO);
    let mut high: Option<BigInt> = None;
    for (coefficient, rest) in &elimination.bounds {
        let value = at(rest, values)?;
        if *coefficient > BigInt::ZERO {
            // `coefficient * x + value >= 0`.
            let bound = ceil_div(&-value, coefficient);
            if low.as_ref().is_none_or(|had| bound > *had) {
                low = Some(bound);
            }
        } else if *coefficient < BigInt::ZERO {
            let bound = floor_div(&value, &-coefficient);
            if high.as_ref().is_none_or(|had| bound < *had) {
                high = Some(bound);
            }
        }
    }
    match (&low, &high) {
        (Some(bottom), Some(top)) if top < bottom => None,
        _ => Some((low, high)),
    }
}

/// One unknown of the rational sort taken out of a problem, with every fact
/// that mentioned it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RationalElimination {
    /// The unknown that was taken out.
    pub unknown: Unknown,
    /// Each fact that mentioned it, as it stood before the unknown went.
    pub bounds: Vec<RationalBound>,
}

/// One fact that mentioned a rational unknown: `coefficient * x + rest >= 0`,
/// or `> 0` when it is strict.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RationalBound {
    /// The coefficient the unknown had, which is not zero.
    pub coefficient: BigInt,
    /// The rest of the term.
    pub rest: Linear,
    /// True for `> 0`.
    pub strict: bool,
}

/// A rational for each of `slots` unknowns, taking the eliminations
/// backwards, or `None` when the facts of one of them leave it no value.
///
/// An unknown that no elimination names is zero. Like `reconstruct`, the
/// answer is checked against the facts by what calls this.
pub fn reconstruct_rational(
    slots: u32,
    eliminations: &[RationalElimination],
) -> Option<Vec<Rational>> {
    let mut values = vec![Rational::zero(); slots as usize];
    for elimination in eliminations.iter().rev() {
        let value = between(elimination, &values)?;
        let slot = values.get_mut(elimination.unknown.0 as usize)?;
        *slot = value;
    }
    Some(values)
}

/// One end of the range of a rational unknown: the bound, and whether the
/// bound itself is left out.
type End = Option<(Rational, bool)>;

/// A value the facts of one rational unknown leave it at `values`.
///
/// The closed end of the range is taken when it has one, the lower first, so
/// the same problem always gives the same numbers and a part that may be one
/// is one. Between two open ends it is the middle, and past one open end
/// alone it is one away from it.
fn between(elimination: &RationalElimination, values: &[Rational]) -> Option<Rational> {
    let mut low: End = None;
    let mut high: End = None;
    for bound in &elimination.bounds {
        let rest = bound.rest.evaluate_at(values)?;
        // `coefficient * x + rest >= 0` is `x >= -rest / coefficient` when
        // the coefficient is above zero, and `x <=` that when it is below.
        let inverse = Rational::new(BigInt::from(-1), bound.coefficient.clone())?;
        let at = rest.times(&inverse);
        if bound.coefficient > BigInt::ZERO {
            let tighter = low
                .as_ref()
                .is_none_or(|(had, strict)| at > *had || (at == *had && bound.strict && !*strict));
            if tighter {
                low = Some((at, bound.strict));
            }
        } else {
            let tighter = high
                .as_ref()
                .is_none_or(|(had, strict)| at < *had || (at == *had && bound.strict && !*strict));
            if tighter {
                high = Some((at, bound.strict));
            }
        }
    }
    let one = Rational::one();
    match (low, high) {
        (None, None) => Some(Rational::zero()),
        (Some((low, false)), None) => Some(low),
        (Some((low, true)), None) => Some(low.add(&one)),
        (None, Some((high, false))) => Some(high),
        (None, Some((high, true))) => Some(high.add(&one.negate())),
        (Some((low, open_low)), Some((high, open_high))) => {
            if low > high || (low == high && (open_low || open_high)) {
                None
            } else if !open_low {
                Some(low)
            } else if !open_high {
                Some(high)
            } else {
                let half = Rational::new(BigInt::from(1), BigInt::from(2))?;
                Some(low.add(&high).times(&half))
            }
        }
    }
}

/// The value of a term under an assignment that may hold negative numbers, or
/// `None` when the assignment gives no value to one of its unknowns.
pub fn at(term: &Linear, values: &[BigInt]) -> Option<BigInt> {
    let mut total = term.constant.clone();
    for (unknown, coefficient) in &term.terms {
        total += coefficient * values.get(unknown.0 as usize)?;
    }
    Some(total)
}

/// Writes the value of an unknown, or `None` when the assignment has no room
/// for it.
fn set(values: &mut [BigInt], unknown: Unknown, value: &BigInt) -> Option<()> {
    let slot = values.get_mut(unknown.0 as usize)?;
    *slot = value.clone();
    Some(())
}

/// `value / by` rounded towards minus infinity. `by` is above zero.
pub fn floor_div(value: &BigInt, by: &BigInt) -> BigInt {
    let quotient = value / by;
    let rest = value - &quotient * by;
    if rest < BigInt::ZERO {
        quotient - 1u32
    } else {
        quotient
    }
}

/// `value / by` rounded towards plus infinity. `by` is above zero.
pub fn ceil_div(value: &BigInt, by: &BigInt) -> BigInt {
    -floor_div(&-value, by)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(value: i64) -> BigInt {
        BigInt::from(value)
    }

    #[test]
    fn division_rounds_the_two_ways_around() {
        assert_eq!(floor_div(&int(-1), &int(2)), int(-1));
        assert_eq!(floor_div(&int(5), &int(2)), int(2));
        assert_eq!(ceil_div(&int(-1), &int(2)), int(0));
        assert_eq!(ceil_div(&int(5), &int(2)), int(3));
        assert_eq!(ceil_div(&int(4), &int(2)), int(2));
    }

    #[test]
    fn an_unknown_takes_the_smallest_value_its_facts_leave_it() {
        // `x >= 3`, read as `x - 3 >= 0`.
        let eliminations = vec![Elimination {
            unknown: Unknown(0),
            natural: true,
            bounds: vec![(int(1), Linear::constant(int(-3)))],
        }];
        assert_eq!(reconstruct(1, &eliminations), Some(vec![int(3)]));
    }

    #[test]
    fn an_unknown_the_search_made_may_be_negative() {
        // `x <= -2` for an unknown that is no natural number.
        let eliminations = vec![Elimination {
            unknown: Unknown(0),
            natural: false,
            bounds: vec![(int(-1), Linear::constant(int(-2)))],
        }];
        assert_eq!(reconstruct(1, &eliminations), Some(vec![int(-2)]));
    }

    #[test]
    fn the_walk_goes_back_when_an_unknown_has_no_whole_value() {
        // `3 x = 2 y + 1`, with `x` taken out before `y`: `y = 0` leaves `x`
        // no whole value, so `y` moves to one and `x` is one.
        let rest = Linear::new(int(-1), vec![(Unknown(1), int(-2))]);
        let eliminations = vec![
            Elimination {
                unknown: Unknown(0),
                natural: true,
                bounds: vec![(int(3), rest.clone()), (int(-3), rest.negate())],
            },
            Elimination {
                unknown: Unknown(1),
                natural: true,
                bounds: Vec::new(),
            },
        ];
        assert_eq!(reconstruct(2, &eliminations), Some(vec![int(1), int(1)]));
    }

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        Rational::new(int(numerator), int(denominator)).unwrap_or_else(Rational::zero)
    }

    /// `coefficient * x + constant`, strict or not, as a bound of `x`.
    fn bound(coefficient: i64, constant: i64, strict: bool) -> RationalBound {
        RationalBound {
            coefficient: int(coefficient),
            rest: Linear::constant(int(constant)),
            strict,
        }
    }

    fn value_of(bounds: Vec<RationalBound>) -> Option<Rational> {
        let eliminations = vec![RationalElimination {
            unknown: Unknown(0),
            bounds,
        }];
        reconstruct_rational(1, &eliminations).and_then(|values| values.first().cloned())
    }

    #[test]
    fn a_rational_between_two_open_ends_is_the_middle() {
        // `0 < x` and `x < 1`.
        let bounds = vec![bound(1, 0, true), bound(-1, 1, true)];
        assert_eq!(value_of(bounds), Some(ratio(1, 2)));
    }

    #[test]
    fn a_rational_takes_the_closed_end_of_its_range() {
        // `0 < x` and `x <= 1`, then `1/3 <= x` and `x < 1`.
        let bounds = vec![bound(1, 0, true), bound(-1, 1, false)];
        assert_eq!(value_of(bounds), Some(ratio(1, 1)));
        let bounds = vec![bound(3, -1, false), bound(-1, 1, true)];
        assert_eq!(value_of(bounds), Some(ratio(1, 3)));
    }

    #[test]
    fn a_rational_past_one_open_end_is_one_away_from_it() {
        assert_eq!(value_of(vec![bound(1, 0, true)]), Some(ratio(1, 1)));
        assert_eq!(value_of(vec![bound(-2, 1, true)]), Some(ratio(-1, 2)));
        assert_eq!(value_of(Vec::new()), Some(ratio(0, 1)));
    }

    #[test]
    fn a_range_that_is_one_point_needs_both_ends_closed() {
        // `2 x = 1`, which a rational meets and a whole number does not.
        let bounds = vec![bound(2, -1, false), bound(-2, 1, false)];
        assert_eq!(value_of(bounds), Some(ratio(1, 2)));
        let bounds = vec![bound(2, -1, true), bound(-2, 1, false)];
        assert_eq!(value_of(bounds), None);
    }

    #[test]
    fn a_rational_is_read_from_the_ones_taken_out_after_it() {
        // `x = y / 2` with `y = 3`.
        let eliminations = vec![
            RationalElimination {
                unknown: Unknown(0),
                bounds: vec![
                    RationalBound {
                        coefficient: int(2),
                        rest: Linear::new(int(0), vec![(Unknown(1), int(-1))]),
                        strict: false,
                    },
                    RationalBound {
                        coefficient: int(-2),
                        rest: Linear::unknown(Unknown(1)),
                        strict: false,
                    },
                ],
            },
            RationalElimination {
                unknown: Unknown(1),
                bounds: vec![bound(1, -3, false), bound(-1, 3, false)],
            },
        ];
        assert_eq!(
            reconstruct_rational(2, &eliminations),
            Some(vec![ratio(3, 2), ratio(3, 1)])
        );
    }

    #[test]
    fn an_unknown_with_no_value_at_all_gives_nothing() {
        // `2 x = 1`.
        let eliminations = vec![Elimination {
            unknown: Unknown(0),
            natural: true,
            bounds: vec![
                (int(2), Linear::constant(int(-1))),
                (int(-2), Linear::constant(int(1))),
            ],
        }];
        assert_eq!(reconstruct(1, &eliminations), None);
    }
}
