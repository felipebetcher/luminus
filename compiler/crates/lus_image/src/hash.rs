//! The hash of a content: BLAKE3 at its full 256 bits.
//!
//! Each kind of thing hashed has a context of its own, given to BLAKE3's
//! key derivation, so the hashes of two kinds never meet even where their
//! bytes do. A number is hashed in little-endian at its own width and a
//! `usize` as a `u64`, so a hash is the same on every machine the compiler
//! runs on. At 256 bits a collision is found neither by chance nor by
//! search: the cost of a search is 2^128 hashes.

use std::fmt;

use crate::{Image, Reader, Writer};

/// A hash of 32 bytes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Hash(pub [u8; 32]);

impl Hash {
    /// The bytes.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// The hash as 64 hexadecimal digits.
    ///
    /// # Cost
    ///
    /// One string of 64 bytes.
    pub fn to_hex(&self) -> String {
        let mut text = String::with_capacity(64);
        for byte in self.0 {
            text.push_str(&format!("{byte:02x}"));
        }
        text
    }

    /// The first eight bytes as a number, for a table in memory that wants
    /// a `u64`.
    pub fn short(&self) -> u64 {
        let mut eight = [0u8; 8];
        eight.copy_from_slice(&self.0[..8]);
        u64::from_le_bytes(eight)
    }
}

impl fmt::Debug for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", &self.to_hex()[..12])
    }
}

impl Image for Hash {
    fn put(&self, w: &mut Writer) {
        for byte in self.0 {
            w.u8(byte);
        }
    }

    fn get(r: &mut Reader) -> crate::Read<Self> {
        let taken = r.take(32)?;
        let mut bytes = [0u8; 32];
        bytes.copy_from_slice(taken);
        Ok(Hash(bytes))
    }
}

/// A hash being made. It is also a [`std::hash::Hasher`], so a type that
/// derives `Hash` can be hashed by it; [`Hasher::finish_hash`] gives the
/// whole hash, and `finish` its first eight bytes.
///
/// Most of what is added comes a few bytes at a time, and each call into
/// BLAKE3 costs more than such bytes do. The bytes wait in a buffer of
/// [`BUFFER`] bytes and go to BLAKE3 together; BLAKE3 hashes a stream, so
/// the hash is the same however its bytes are cut.
#[derive(Clone)]
pub struct Hasher {
    /// The BLAKE3 state, and the bytes not given to it yet.
    state: blake3::Hasher,
    waiting: [u8; BUFFER],
    len: usize,
}

/// The bytes a [`Hasher`] keeps before it gives them to BLAKE3: four of its
/// blocks.
const BUFFER: usize = 256;

impl Hasher {
    /// A hash of the kind `context` names, with nothing in it yet. The
    /// context is a fixed string of the compiler, such as
    /// `"luminus cache 1 statement"`.
    ///
    /// # Cost
    ///
    /// Constant: BLAKE3 derives the key of a context once on each thread,
    /// and a scan of the few contexts derived finds it again.
    pub fn new(context: &'static str) -> Hasher {
        use blake3::hazmat::HasherExt;
        thread_local! {
            static KEYS: std::cell::RefCell<Vec<(&'static str, blake3::hazmat::ContextKey)>> =
                const { std::cell::RefCell::new(Vec::new()) };
        }
        let key = KEYS.with(|keys| {
            let mut keys = keys.borrow_mut();
            let found = keys
                .iter()
                .find(|(known, _)| std::ptr::eq(*known, context) || *known == context);
            match found {
                Some((_, key)) => *key,
                None => {
                    let key = blake3::hazmat::hash_derive_key_context(context);
                    keys.push((context, key));
                    key
                }
            }
        });
        Hasher {
            state: blake3::Hasher::new_from_context_key(&key),
            waiting: [0; BUFFER],
            len: 0,
        }
    }

    /// Adds bytes: to the buffer, or to BLAKE3 with the buffer before them.
    fn add(&mut self, bytes: &[u8]) {
        if bytes.len() > BUFFER - self.len {
            self.drain();
            if bytes.len() >= BUFFER {
                self.state.update(bytes);
                return;
            }
        }
        self.waiting[self.len..self.len + bytes.len()].copy_from_slice(bytes);
        self.len += bytes.len();
    }

    /// Gives the buffer to BLAKE3.
    fn drain(&mut self) {
        if self.len > 0 {
            self.state.update(&self.waiting[..self.len]);
            self.len = 0;
        }
    }

    /// Adds bytes as they are.
    pub fn bytes(&mut self, bytes: &[u8]) -> &mut Hasher {
        self.add(bytes);
        self
    }

    /// Adds bytes after their length, so that two runs of bytes in a row
    /// cannot be read as other two.
    pub fn sized(&mut self, bytes: &[u8]) -> &mut Hasher {
        self.u64(bytes.len() as u64);
        self.add(bytes);
        self
    }

    /// Adds a string after its length.
    pub fn text(&mut self, text: &str) -> &mut Hasher {
        self.sized(text.as_bytes())
    }

    /// Adds a byte.
    pub fn u8(&mut self, n: u8) -> &mut Hasher {
        self.add(&[n]);
        self
    }

    /// Adds a number, in little-endian.
    pub fn u32(&mut self, n: u32) -> &mut Hasher {
        self.add(&n.to_le_bytes());
        self
    }

    /// Adds a number, in little-endian.
    pub fn u64(&mut self, n: u64) -> &mut Hasher {
        self.add(&n.to_le_bytes());
        self
    }

    /// Adds another hash.
    pub fn hash(&mut self, hash: &Hash) -> &mut Hasher {
        self.add(&hash.0);
        self
    }

    /// Adds a value of a type that derives `Hash`.
    pub fn of<T: std::hash::Hash + ?Sized>(&mut self, value: &T) -> &mut Hasher {
        value.hash(self);
        self
    }

    /// The hash of what was added. More may be added after, and hashed with
    /// what came before.
    pub fn finish_hash(&mut self) -> Hash {
        self.drain();
        let mut out = [0u8; 32];
        out.copy_from_slice(self.state.finalize().as_bytes());
        Hash(out)
    }
}

impl std::hash::Hasher for Hasher {
    fn finish(&self) -> u64 {
        self.clone().finish_hash().short()
    }

    fn write(&mut self, bytes: &[u8]) {
        self.add(bytes);
    }

    fn write_u16(&mut self, n: u16) {
        self.add(&n.to_le_bytes());
    }

    fn write_u32(&mut self, n: u32) {
        self.add(&n.to_le_bytes());
    }

    fn write_u64(&mut self, n: u64) {
        self.add(&n.to_le_bytes());
    }

    fn write_u128(&mut self, n: u128) {
        self.add(&n.to_le_bytes());
    }

    fn write_usize(&mut self, n: usize) {
        self.add(&(n as u64).to_le_bytes());
    }

    fn write_i16(&mut self, n: i16) {
        self.add(&n.to_le_bytes());
    }

    fn write_i32(&mut self, n: i32) {
        self.add(&n.to_le_bytes());
    }

    fn write_i64(&mut self, n: i64) {
        self.add(&n.to_le_bytes());
    }

    fn write_i128(&mut self, n: i128) {
        self.add(&n.to_le_bytes());
    }

    fn write_isize(&mut self, n: isize) {
        self.add(&(n as i64).to_le_bytes());
    }
}

/// The hash of bytes, of the kind `context` names.
pub fn hash_bytes(context: &'static str, bytes: &[u8]) -> Hash {
    Hasher::new(context).bytes(bytes).finish_hash()
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_context_derived_once_hashes_as_one_derived_each_time() {
        for _ in 0..2 {
            let mut kept = Hasher::new("luminus cache 1 test");
            kept.bytes(b"some bytes");
            let fresh = blake3::Hasher::new_derive_key("luminus cache 1 test")
                .update(b"some bytes")
                .finalize();
            assert_eq!(kept.finish_hash().0, *fresh.as_bytes());
        }
    }

    use super::*;

    #[test]
    fn bytes_cut_any_way_hash_as_one_run() {
        let all: Vec<u8> = (0..2000u32).map(|n| (n % 251) as u8).collect();
        let whole = blake3::Hasher::new_derive_key("luminus cache 1 test")
            .update(&all)
            .finalize();
        for cut in [1, 7, 64, 255, 256, 257, 300, 1999] {
            let mut hasher = Hasher::new("luminus cache 1 test");
            for (at, piece) in all.chunks(cut).enumerate() {
                hasher.bytes(piece);
                // A hash asked on the way leaves the rest to come.
                if at == 3 {
                    let _ = hasher.finish_hash();
                }
            }
            assert_eq!(hasher.finish_hash().0, *whole.as_bytes(), "cut {cut}");
        }
    }

    #[test]
    fn contexts_keep_kinds_apart() {
        let a = hash_bytes("luminus test a", b"same");
        let b = hash_bytes("luminus test b", b"same");
        assert_ne!(a, b);
        assert_eq!(a, hash_bytes("luminus test a", b"same"));
    }

    #[test]
    fn a_length_keeps_runs_apart() {
        let one = Hasher::new("luminus test")
            .text("ab")
            .text("c")
            .finish_hash();
        let two = Hasher::new("luminus test")
            .text("a")
            .text("bc")
            .finish_hash();
        assert_ne!(one, two);
    }

    #[test]
    fn derived_hashes_do_not_hang_on_usize() {
        let mut one = Hasher::new("luminus test");
        std::hash::Hasher::write_usize(&mut one, 7);
        let mut two = Hasher::new("luminus test");
        std::hash::Hasher::write_u64(&mut two, 7);
        assert_eq!(one.finish_hash(), two.finish_hash());
    }

    #[test]
    fn an_image_reads_back() {
        let hash = hash_bytes("luminus test", b"x");
        let mut out = Writer::new();
        hash.put(&mut out);
        let bytes = out.finish().unwrap_or_default();
        let mut input = Reader::new(&bytes);
        assert_eq!(Hash::get(&mut input), Ok(hash));
    }
}
