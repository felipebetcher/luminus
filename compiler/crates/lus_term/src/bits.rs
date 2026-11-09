//! A set of small numbers, one bit each, with no bound on the numbers: the
//! first 64 are held in place and the rest on the heap. The checks of
//! recursion use it for the parameters an argument is, or is a piece of
//! (`lang.md` 2.8).

/// A set of numbers.
///
/// # Invariants
///
/// `high` holds the bits from 64 on, 64 to a word, and is `None` when they
/// are all zero.
#[derive(Clone, PartialEq, Eq, Debug, Default, Hash)]
pub struct Bits {
    low: u64,
    high: Option<Box<[u64]>>,
}

impl Bits {
    /// The empty set.
    pub const EMPTY: Bits = Bits { low: 0, high: None };

    /// The set of `bit` alone.
    pub fn one(bit: u32) -> Bits {
        let mut bits = Bits::EMPTY;
        bits.insert(bit);
        bits
    }

    /// True when the set holds nothing.
    pub fn is_empty(&self) -> bool {
        self.low == 0 && self.high.is_none()
    }

    /// True when the set holds `bit`.
    ///
    /// # Cost
    ///
    /// Constant time: one division and one read of a word.
    pub fn contains(&self, bit: u32) -> bool {
        let (word, shift) = (bit / 64, bit % 64);
        let at = match word {
            0 => self.low,
            _ => self
                .high
                .as_deref()
                .and_then(|high| high.get(word as usize - 1))
                .copied()
                .unwrap_or(0),
        };
        at >> shift & 1 == 1
    }

    /// Adds `bit` to the set.
    ///
    /// # Cost
    ///
    /// Constant time for a bit below 64. Above, the words past the first are
    /// copied into a vector and back, linear in the highest word set.
    pub fn insert(&mut self, bit: u32) {
        let (word, shift) = (bit / 64, bit % 64);
        if word == 0 {
            self.low |= 1 << shift;
            return;
        }
        let at = word as usize - 1;
        let mut high = self.high.take().map(Vec::from).unwrap_or_default();
        if high.len() <= at {
            high.resize(at + 1, 0);
        }
        if let Some(slot) = high.get_mut(at) {
            *slot |= 1 << shift;
        }
        self.high = Some(high.into_boxed_slice());
    }

    /// The union of two sets.
    pub fn or(&self, other: &Bits) -> Bits {
        self.zip(other, |a, b| a | b)
    }

    /// The numbers of `self` that `other` does not hold.
    pub fn minus(&self, other: &Bits) -> Bits {
        self.zip(other, |a, b| a & !b)
    }

    /// The numbers both sets hold.
    pub fn and(&self, other: &Bits) -> Bits {
        self.zip(other, |a, b| a & b)
    }

    /// Each word of the two sets, the missing ones zero, through `op`, with
    /// the zero words at the end dropped.
    fn zip(&self, other: &Bits, op: impl Fn(u64, u64) -> u64) -> Bits {
        let low = op(self.low, other.low);
        let mine = self.high.as_deref().unwrap_or(&[]);
        let theirs = other.high.as_deref().unwrap_or(&[]);
        if mine.is_empty() && theirs.is_empty() {
            return Bits { low, high: None };
        }
        let len = mine.len().max(theirs.len());
        let mut high: Vec<u64> = (0..len)
            .map(|at| {
                op(
                    mine.get(at).copied().unwrap_or(0),
                    theirs.get(at).copied().unwrap_or(0),
                )
            })
            .collect();
        while high.last() == Some(&0) {
            high.pop();
        }
        Bits {
            low,
            high: (!high.is_empty()).then(|| high.into_boxed_slice()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Bits;

    #[test]
    fn a_set_holds_numbers_past_the_first_word() {
        let mut bits = Bits::one(3);
        bits.insert(200);
        assert!(bits.contains(3) && bits.contains(200) && !bits.contains(64));
        let other = Bits::one(200);
        assert_eq!(bits.minus(&other), Bits::one(3));
        assert_eq!(bits.and(&other), other);
        assert!(Bits::one(70).minus(&Bits::one(70)).is_empty());
        assert!(Bits::one(1).or(&Bits::one(130)).contains(130));
    }
}
