//! Binary arithmetic on closed `Nat` values.

/// The big integer a closed `Nat` is kept in. It is re-exported so that the
/// rest of the compiler needs no direct dependency on `num-bigint`.
pub use num_bigint::BigUint;

/// `a + b`.
pub fn add(a: &BigUint, b: &BigUint) -> BigUint {
    a + b
}

/// `a - b`, and zero when `b` is the larger: `sub` of the prelude truncates.
pub fn sub(a: &BigUint, b: &BigUint) -> BigUint {
    if a >= b { a - b } else { BigUint::ZERO }
}

/// `a / 2`, rounded down.
pub fn half(a: &BigUint) -> BigUint {
    a >> 1u32
}

/// `a / b`, rounded down, and zero when `b` is zero: `div` of the prelude is
/// total.
pub fn div(a: &BigUint, b: &BigUint) -> BigUint {
    if *b == BigUint::ZERO {
        BigUint::ZERO
    } else {
        a / b
    }
}

/// What is left of `a` after `div(a, b)`, and `a` when `b` is zero: `rem` of
/// the prelude is total.
pub fn rem(a: &BigUint, b: &BigUint) -> BigUint {
    if *b == BigUint::ZERO {
        a.clone()
    } else {
        a % b
    }
}

/// The widest `w` that `pow2(w)` is computed at: a number of more bits than
/// this stays the call it was written as.
pub const MAX_POW2_WIDTH: u32 = 65_536;

/// `2` to the power `w`, or `None` for a `w` past [`MAX_POW2_WIDTH`].
pub fn pow2(w: &BigUint) -> Option<BigUint> {
    let width = u32::try_from(w).ok()?;
    (width <= MAX_POW2_WIDTH).then(|| BigUint::from(1u32) << width)
}

/// The number before `a`, or `None` for zero. It is how a `match` on a closed
/// number finds what `succ` holds.
pub fn pred(a: &BigUint) -> Option<BigUint> {
    if *a == BigUint::ZERO {
        None
    } else {
        Some(a - 1u32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(value: u64) -> BigUint {
        BigUint::from(value)
    }

    #[test]
    fn sub_truncates_at_zero() {
        assert_eq!(sub(&n(7), &n(3)), n(4));
        assert_eq!(sub(&n(3), &n(7)), n(0));
        assert_eq!(sub(&n(3), &n(3)), n(0));
    }

    #[test]
    fn half_rounds_down() {
        assert_eq!(half(&n(0)), n(0));
        assert_eq!(half(&n(1)), n(0));
        assert_eq!(half(&n(7)), n(3));
    }

    #[test]
    fn a_power_of_two_is_one_shifted() {
        assert_eq!(pow2(&n(0)), Some(n(1)));
        assert_eq!(pow2(&n(10)), Some(n(1024)));
        assert_eq!(pow2(&n(64)), Some(BigUint::from(1u128 << 64)));
        assert_eq!(pow2(&n(u64::from(MAX_POW2_WIDTH) + 1)), None);
    }

    #[test]
    fn division_is_total() {
        assert_eq!(div(&n(7), &n(2)), n(3));
        assert_eq!(rem(&n(7), &n(2)), n(1));
        assert_eq!(div(&n(7), &n(0)), n(0));
        assert_eq!(rem(&n(7), &n(0)), n(7));
    }

    #[test]
    fn zero_has_no_number_before_it() {
        assert_eq!(pred(&n(0)), None);
        assert_eq!(pred(&n(1)), Some(n(0)));
    }

    #[test]
    fn numbers_past_the_machine_word_add_up() {
        let big = BigUint::from(u64::MAX);
        assert_eq!(add(&big, &n(1)), BigUint::from(1u128 << 64));
        assert_eq!(pred(&add(&big, &n(1))), Some(big));
    }
}
