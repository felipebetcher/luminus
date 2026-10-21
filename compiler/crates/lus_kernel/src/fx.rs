//! Hash sets and maps for the kernel's own keys: indices into the store and
//! addresses of values. Such keys are small integers chosen by no input, so
//! the hash needs no defence against collisions made on purpose. The hasher
//! is the one rustc and Firefox use for theirs: one rotate, one xor and one
//! multiply per word.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

/// A set keyed by the kernel's own small integers.
pub type FxSet<T> = HashSet<T, BuildHasherDefault<FxHasher>>;

/// A map keyed by the kernel's own small integers.
pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// The multiplier of rustc's `FxHasher`: odd, with its bits spread evenly,
/// so consecutive keys land far apart in the high bits the table reads.
const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

/// The hasher of `FxSet` and `FxMap`.
#[derive(Default, Clone, Copy)]
pub struct FxHasher {
    hash: u64,
}

impl FxHasher {
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(SEED);
    }
}

impl Hasher for FxHasher {
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for chunk in &mut chunks {
            let mut word = [0u8; 8];
            word.copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
        for &byte in chunks.remainder() {
            self.add(u64::from(byte));
        }
    }

    fn write_u8(&mut self, n: u8) {
        self.add(u64::from(n));
    }

    fn write_u16(&mut self, n: u16) {
        self.add(u64::from(n));
    }

    fn write_u32(&mut self, n: u32) {
        self.add(u64::from(n));
    }

    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }

    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }

    fn finish(&self) -> u64 {
        self.hash
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_set_holds_what_was_put_in_it_and_nothing_else() {
        let mut set: FxSet<usize> = FxSet::default();
        for n in (0..10_000).step_by(3) {
            assert!(set.insert(n));
        }
        for n in 0..10_000 {
            assert_eq!(set.contains(&n), n % 3 == 0);
        }
        assert!(!set.insert(9));
    }
}
