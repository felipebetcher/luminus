//! What the instructions on vectors compute, on the bits of their lanes.
//!
//! A vector of the runtime IR is its lanes, each the bits of an integer of
//! the lane type, lane 0 first (`lang.md` 5). Each instruction on a vector is
//! the instruction on one integer, on every lane at once, so the interpreter
//! computes each lane with the functions of [`super::int`]: what a lane gives
//! is said once, for an integer and for a vector alike.

use super::int::{self, NoResult, mask};
use super::{Compare, IntOp, ReduceOp, UnaryOp, VectorTy};

/// What an [`IntOp`] gives of each pair of lanes, or why one lane has no
/// result: a shift by the width or more.
pub fn int_op(op: IntOp, ty: VectorTy, a: &[u64], b: &[u64]) -> Result<Vec<u64>, NoResult> {
    a.iter()
        .zip(b)
        .map(|(x, y)| int::int_op(op, ty.lane(), *x, *y))
        .collect()
}

/// What a [`UnaryOp`] gives of each lane.
pub fn unary(op: UnaryOp, ty: VectorTy, a: &[u64]) -> Vec<u64> {
    a.iter().map(|x| int::unary(op, ty.lane(), *x)).collect()
}

/// The mask of a [`Compare`] of each pair of lanes: all ones where it holds
/// and zero where it does not.
pub fn compare(op: Compare, ty: VectorTy, a: &[u64], b: &[u64]) -> Vec<u64> {
    let ones = mask(ty.lane());
    a.iter()
        .zip(b)
        .map(|(x, y)| match int::compare(op, ty.lane(), *x, *y) {
            true => ones,
            false => 0,
        })
        .collect()
}

/// The lane of `a` where the top bit of the lane of `mask` is set, and of
/// `b` where it is clear.
pub fn select(ty: VectorTy, mask: &[u64], a: &[u64], b: &[u64]) -> Vec<u64> {
    let top = 1u64 << (ty.lane_bits() - 1);
    mask.iter()
        .zip(a.iter().zip(b))
        .map(|(m, (x, y))| if m & top != 0 { *x } else { *y })
        .collect()
}

/// The lanes `mask` picks from `a` and `b` joined, `a` first, or `None`
/// where an index is past both.
pub fn shuffle(mask: &[u32], a: &[u64], b: &[u64]) -> Option<Vec<u64>> {
    mask.iter()
        .map(|index| a.iter().chain(b).nth(*index as usize).copied())
        .collect()
}

/// The lanes folded by a [`ReduceOp`], from lane 0. Every fold is the
/// operation on two integers it names, which never fails.
pub fn reduce(op: ReduceOp, ty: VectorTy, a: &[u64]) -> u64 {
    let lane = ty.lane();
    let mut lanes = a.iter();
    let first = lanes.next().copied().unwrap_or(0) & mask(lane);
    lanes.fold(first, |held, x| {
        int::int_op(op.int_op(), lane, held, *x).unwrap_or(held)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rir::{Ty, Wrap};

    fn of(lane: Ty, count: u32) -> VectorTy {
        VectorTy::new(lane, count).unwrap_or_else(|| panic!("{lane:?} x {count} is a vector"))
    }

    #[test]
    fn a_shuffle_numbers_the_lanes_of_b_after_those_of_a() {
        let picked = shuffle(&[0, 4, 1, 5, 7, 7], &[10, 11, 12, 13], &[20, 21, 22, 23]);
        assert_eq!(picked, Some(vec![10, 20, 11, 21, 23, 23]));
        assert_eq!(shuffle(&[8], &[10, 11, 12, 13], &[20, 21, 22, 23]), None);
    }

    #[test]
    fn each_lane_wraps_at_its_width() {
        let ty = of(Ty::I8, 2);
        let sum = int_op(IntOp::Add(Wrap::May), ty, &[0xff, 1], &[1, 2]);
        assert_eq!(sum, Ok(vec![0, 3]));
    }

    #[test]
    fn a_shift_past_the_width_in_one_lane_has_no_result() {
        let ty = of(Ty::I16, 2);
        let shifted = int_op(IntOp::ShiftLeft, ty, &[1, 1], &[15, 16]);
        assert_eq!(shifted, Err(NoResult::ShiftPastTheWidth));
    }

    #[test]
    fn a_mask_is_all_ones_or_zero_and_select_reads_its_top_bit() {
        let ty = of(Ty::I32, 4);
        let mask = compare(
            Compare::LessSigned,
            ty,
            &[0xffff_ffff, 1, 2, 3],
            &[0, 1, 3, 0],
        );
        assert_eq!(mask, vec![0xffff_ffff, 0, 0xffff_ffff, 0]);
        let picked = select(
            ty,
            &[0x8000_0000, 0x7fff_ffff, 0xffff_ffff, 0],
            &[1; 4],
            &[2; 4],
        );
        assert_eq!(picked, vec![1, 2, 1, 2]);
    }

    #[test]
    fn a_fold_reads_the_sign_its_name_says() {
        let ty = of(Ty::I8, 4);
        let lanes = [0x80, 0x7f, 0x01, 0xff];
        assert_eq!(reduce(ReduceOp::MinSigned, ty, &lanes), 0x80);
        assert_eq!(reduce(ReduceOp::MinUnsigned, ty, &lanes), 0x01);
        assert_eq!(reduce(ReduceOp::MaxSigned, ty, &lanes), 0x7f);
        assert_eq!(reduce(ReduceOp::MaxUnsigned, ty, &lanes), 0xff);
        assert_eq!(reduce(ReduceOp::Add, ty, &lanes), 0xff);
        assert_eq!(reduce(ReduceOp::Xor, ty, &lanes), 0x80 ^ 0x7f ^ 0x01 ^ 0xff);
    }
}
