//! The bytes of a state of the checker, written to a file and read back in
//! another process.
//!
//! A type is written field by field, in the order of its declaration, each
//! number in little-endian at its own width, each list as its length and
//! then its items. A value behind an `Rc` is written once: the first time
//! it is met it is written whole and given the next number, and every later
//! copy of the same pointer is written as that number, so the values read
//! back share what the values written shared. A reader checks every length
//! and every tag against what is left of the bytes, and answers [`Bad`]
//! where they do not fit: bytes cut short or changed are refused, never
//! read as something else. Whether the state they give is right is not for
//! the reader to say; the user of an image checks that.

use std::any::{Any, TypeId};
use std::cell::{Cell, OnceCell, RefCell};
#[allow(clippy::disallowed_types)]
use std::collections::HashMap;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{BuildHasher, BuildHasherDefault, Hash, Hasher};
use std::num::NonZeroU32;
use std::ops::Range;
use std::rc::Rc;
use std::sync::{Arc, OnceLock};

use num_bigint::{BigInt, BigUint, Sign};

pub mod hash;

pub use hash::{Hash as ContentHash, Hasher as ContentHasher};

/// Bytes that are not those of a state: cut short, or with a tag or a
/// length that does not fit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bad;

/// What a read gives.
pub type Read<T> = Result<T, Bad>;

/// A hasher of the key of a shared value: its type and its address. The
/// table is never iterated, so nothing written depends on its order.
#[derive(Default)]
struct AddressHasher(u64);

impl Hasher for AddressHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.write_u64(u64::from(*byte));
        }
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x51_7C_C1_B7_27_22_0A_95);
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}

/// The bytes written so far, and the shared values already written.
#[derive(Default)]
pub struct Writer {
    bytes: Vec<u8>,
    #[allow(clippy::disallowed_types)]
    shared: HashMap<(TypeId, usize), u32, BuildHasherDefault<AddressHasher>>,
    count: u32,
    refused: Option<&'static str>,
}

impl Writer {
    /// A writer with nothing written.
    pub fn new() -> Writer {
        Writer::default()
    }

    /// A writer with nothing written, that writes into `buffer` once it is
    /// cleared: a caller that writes many small images in turn passes the
    /// bytes [`Writer::finish`] gave, and allocates once.
    ///
    /// # Cost
    ///
    /// Constant: a clear of `buffer`.
    pub fn with_buffer(mut buffer: Vec<u8>) -> Writer {
        buffer.clear();
        Writer {
            bytes: buffer,
            ..Writer::default()
        }
    }

    /// One byte.
    pub fn u8(&mut self, value: u8) {
        self.bytes.push(value);
    }

    /// A number of 32 bits.
    pub fn u32(&mut self, value: u32) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    /// A number of 64 bits.
    pub fn u64(&mut self, value: u64) {
        self.bytes.extend_from_slice(&value.to_le_bytes());
    }

    /// A length. A length that does not fit 32 bits refuses the state.
    pub fn length(&mut self, len: usize) {
        match u32::try_from(len) {
            Ok(len) => self.u32(len),
            Err(_) => {
                self.refuse("a list longer than 2^32 - 1");
                self.u32(0);
            }
        }
    }

    /// Bytes as they are, after their length.
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.length(bytes.len());
        self.bytes.extend_from_slice(bytes);
    }

    /// A value behind the pointer at `address`, of type `T`: written whole
    /// by `put` the first time, and by its number after.
    pub fn shared<T: 'static>(&mut self, address: usize, put: impl FnOnce(&mut Writer)) {
        let key = (TypeId::of::<T>(), address);
        if let Some(&number) = self.shared.get(&key) {
            self.u8(1);
            self.u32(number);
            return;
        }
        self.u8(0);
        put(self);
        self.shared.insert(key, self.count);
        self.count = self.count.saturating_add(1);
    }

    /// Says the state cannot be written as it stands, and why: a part that
    /// is written as empty is not empty. The first reason is kept.
    pub fn refuse(&mut self, why: &'static str) {
        if self.refused.is_none() {
            self.refused = Some(why);
        }
    }

    /// Requires `holds`: a part the state is written without is in fact
    /// empty there.
    pub fn require(&mut self, holds: bool, why: &'static str) {
        if !holds {
            self.refuse(why);
        }
    }

    /// The bytes, or why the state could not be written.
    pub fn finish(self) -> Result<Vec<u8>, &'static str> {
        match self.refused {
            Some(why) => Err(why),
            None => Ok(self.bytes),
        }
    }
}

/// The bytes being read, where the read is, and the shared values read so
/// far, by number.
pub struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    shared: Vec<Box<dyn Any>>,
}

impl<'a> Reader<'a> {
    /// A reader at the start of `bytes`.
    pub fn new(bytes: &'a [u8]) -> Reader<'a> {
        Reader {
            bytes,
            at: 0,
            shared: Vec::new(),
        }
    }

    /// The next `n` bytes.
    pub fn take(&mut self, n: usize) -> Read<&'a [u8]> {
        let end = self.at.checked_add(n).ok_or(Bad)?;
        let taken = self.bytes.get(self.at..end).ok_or(Bad)?;
        self.at = end;
        Ok(taken)
    }

    /// The next byte, left to be read.
    pub fn peek(&self) -> Option<u8> {
        self.bytes.get(self.at).copied()
    }

    /// One byte.
    pub fn u8(&mut self) -> Read<u8> {
        Ok(*self.take(1)?.first().ok_or(Bad)?)
    }

    /// A number of 32 bits.
    pub fn u32(&mut self) -> Read<u32> {
        let bytes: [u8; 4] = self.take(4)?.try_into().map_err(|_| Bad)?;
        Ok(u32::from_le_bytes(bytes))
    }

    /// A number of 64 bits.
    pub fn u64(&mut self) -> Read<u64> {
        let bytes: [u8; 8] = self.take(8)?.try_into().map_err(|_| Bad)?;
        Ok(u64::from_le_bytes(bytes))
    }

    /// A length of a list whose items take a byte at least, so no more than
    /// the bytes left.
    pub fn length(&mut self) -> Read<usize> {
        let len = self.u32()? as usize;
        if len > self.left() {
            return Err(Bad);
        }
        Ok(len)
    }

    /// Bytes after their length.
    pub fn bytes(&mut self) -> Read<&'a [u8]> {
        let len = self.length()?;
        self.take(len)
    }

    /// How many bytes are left.
    pub fn left(&self) -> usize {
        self.bytes.len().saturating_sub(self.at)
    }

    /// A shared value as [`Writer::shared`] wrote it: read whole by `get`
    /// the first time, and a copy of the one read after.
    pub fn shared<T: Clone + 'static>(
        &mut self,
        get: impl FnOnce(&mut Reader) -> Read<T>,
    ) -> Read<T> {
        match self.u8()? {
            0 => {
                let value = get(self)?;
                self.shared.push(Box::new(value.clone()));
                Ok(value)
            }
            1 => {
                let number = self.u32()? as usize;
                self.shared
                    .get(number)
                    .and_then(|kept| kept.downcast_ref::<T>())
                    .cloned()
                    .ok_or(Bad)
            }
            _ => Err(Bad),
        }
    }
}

/// A type whose values are written to bytes and read back.
pub trait Image: Sized {
    /// Writes the value.
    fn put(&self, w: &mut Writer);
    /// Reads a value as [`Image::put`] wrote it.
    fn get(r: &mut Reader) -> Read<Self>;
}

/// Writes a struct field by field, in the order given, which is the order
/// it is read back in.
#[macro_export]
macro_rules! image_struct {
    ($ty:ident $(<$($p:ident),*>)? { $($field:ident),* $(,)? }) => {
        impl $(<$($p: $crate::Image),*>)? $crate::Image for $ty $(<$($p),*>)? {
            fn put(&self, _w: &mut $crate::Writer) {
                $( $crate::Image::put(&self.$field, _w); )*
            }
            fn get(_r: &mut $crate::Reader) -> $crate::Read<Self> {
                Ok($ty { $( $field: $crate::Image::get(_r)?, )* })
            }
        }
    };
}

/// Writes a struct of unnamed fields, by their places.
#[macro_export]
macro_rules! image_tuple {
    ($ty:ident ( $($field:tt : $t:ident),* $(,)? )) => {
        impl $crate::Image for $ty {
            fn put(&self, _w: &mut $crate::Writer) {
                $( $crate::Image::put(&self.$field, _w); )*
            }
            fn get(_r: &mut $crate::Reader) -> $crate::Read<Self> {
                $( let $t = $crate::Image::get(_r)?; )*
                Ok($ty($($t),*))
            }
        }
    };
}

/// Writes an enum as the tag of its variant, then the fields of the
/// variant in order.
#[macro_export]
macro_rules! image_enum {
    ($ty:ident { $( $tag:literal = $v:ident $( ( $($a:ident),* ) )? $( { $($f:ident),* } )? ),* $(,)? }) => {
        impl $crate::Image for $ty {
            #[allow(unused_variables)]
            fn put(&self, w: &mut $crate::Writer) {
                match self {
                    $( $ty::$v $( ( $($a),* ) )? $( { $($f),* } )? => {
                        w.u8($tag);
                        $( $( $crate::Image::put($a, w); )* )?
                        $( $( $crate::Image::put($f, w); )* )?
                    } )*
                }
            }
            fn get(r: &mut $crate::Reader) -> $crate::Read<Self> {
                Ok(match r.u8()? {
                    $( $tag => {
                        $( $( let $a = $crate::Image::get(r)?; )* )?
                        $( $( let $f = $crate::Image::get(r)?; )* )?
                        $ty::$v $( ( $($a),* ) )? $( { $($f),* } )?
                    } )*
                    _ => return Err($crate::Bad),
                })
            }
        }
    };
}

macro_rules! image_number {
    ($($ty:ty: $put:ident, $get:ident;)*) => {$(
        impl Image for $ty {
            fn put(&self, w: &mut Writer) {
                w.$put((*self).into());
            }
            fn get(r: &mut Reader) -> Read<Self> {
                <$ty>::try_from(r.$get()?).map_err(|_| Bad)
            }
        }
    )*};
}

image_number! {
    u8: u8, u8;
    u16: u32, u32;
    u32: u32, u32;
    u64: u64, u64;
}

impl Image for usize {
    fn put(&self, w: &mut Writer) {
        w.u64(*self as u64);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        usize::try_from(r.u64()?).map_err(|_| Bad)
    }
}

impl Image for i64 {
    fn put(&self, w: &mut Writer) {
        w.u64(u64::from_le_bytes(self.to_le_bytes()));
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(i64::from_le_bytes(r.u64()?.to_le_bytes()))
    }
}

impl Image for i32 {
    fn put(&self, w: &mut Writer) {
        w.u32(u32::from_le_bytes(self.to_le_bytes()));
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(i32::from_le_bytes(r.u32()?.to_le_bytes()))
    }
}

impl Image for bool {
    fn put(&self, w: &mut Writer) {
        w.u8(u8::from(*self));
    }
    fn get(r: &mut Reader) -> Read<Self> {
        match r.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Bad),
        }
    }
}

impl Image for () {
    fn put(&self, _w: &mut Writer) {}
    fn get(_r: &mut Reader) -> Read<Self> {
        Ok(())
    }
}

impl<T> Image for std::marker::PhantomData<T> {
    fn put(&self, _w: &mut Writer) {}
    fn get(_r: &mut Reader) -> Read<Self> {
        Ok(std::marker::PhantomData)
    }
}

impl Image for NonZeroU32 {
    fn put(&self, w: &mut Writer) {
        w.u32(self.get());
    }
    fn get(r: &mut Reader) -> Read<Self> {
        NonZeroU32::new(r.u32()?).ok_or(Bad)
    }
}

impl Image for String {
    fn put(&self, w: &mut Writer) {
        w.bytes(self.as_bytes());
    }
    fn get(r: &mut Reader) -> Read<Self> {
        String::from_utf8(r.bytes()?.to_vec()).map_err(|_| Bad)
    }
}

impl Image for Box<str> {
    fn put(&self, w: &mut Writer) {
        w.bytes(self.as_bytes());
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(String::get(r)?.into_boxed_str())
    }
}

/// A text the program holds for good, such as the name of a field of a
/// diagnostic. Each text read is kept once for the rest of the process,
/// however many times it is read, so the texts kept are bounded by the
/// texts the compiler writes.
impl Image for &'static str {
    fn put(&self, w: &mut Writer) {
        w.bytes(self.as_bytes());
    }
    fn get(r: &mut Reader) -> Read<Self> {
        static KEPT: std::sync::Mutex<BTreeSet<&'static str>> =
            std::sync::Mutex::new(BTreeSet::new());
        let text = std::str::from_utf8(r.bytes()?).map_err(|_| Bad)?;
        let mut kept = KEPT
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(found) = kept.get(text) {
            return Ok(found);
        }
        let leaked: &'static str = Box::leak(text.to_string().into_boxed_str());
        kept.insert(leaked);
        Ok(leaked)
    }
}

/// A list the program holds for good, such as the orders an instruction
/// admits. One read is kept for the rest of the process.
impl<T: Image + 'static> Image for &'static [T] {
    fn put(&self, w: &mut Writer) {
        w.length(self.len());
        for item in self.iter() {
            item.put(w);
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(Box::leak(Vec::<T>::get(r)?.into_boxed_slice()))
    }
}

impl<T: Image> Image for Box<T> {
    fn put(&self, w: &mut Writer) {
        (**self).put(w);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(Box::new(T::get(r)?))
    }
}

impl<T: Image> Image for Vec<T> {
    fn put(&self, w: &mut Writer) {
        w.length(self.len());
        for item in self {
            item.put(w);
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let len = r.length()?;
        let mut items = Vec::with_capacity(len);
        for _ in 0..len {
            items.push(T::get(r)?);
        }
        Ok(items)
    }
}

impl<T: Image> Image for Box<[T]> {
    fn put(&self, w: &mut Writer) {
        w.length(self.len());
        for item in self.iter() {
            item.put(w);
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(Vec::<T>::get(r)?.into_boxed_slice())
    }
}

impl<T: Image, const N: usize> Image for [T; N] {
    fn put(&self, w: &mut Writer) {
        for item in self {
            item.put(w);
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let mut items = Vec::with_capacity(N);
        for _ in 0..N {
            items.push(T::get(r)?);
        }
        items.try_into().map_err(|_| Bad)
    }
}

/// Bytes, written as a `Vec<u8>` is and read back in one copy.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Bytes(pub Vec<u8>);

impl Image for Bytes {
    fn put(&self, w: &mut Writer) {
        w.bytes(&self.0);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(Bytes(r.bytes()?.to_vec()))
    }
}

/// Numbers of 32 bits, written as a `Vec<u32>` is and read back in one
/// pass over their bytes.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Words(pub Vec<u32>);

impl Image for Words {
    fn put(&self, w: &mut Writer) {
        w.length(self.0.len());
        for word in &self.0 {
            w.u32(*word);
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let len = r.length()?;
        let bytes = r.take(len.checked_mul(4).ok_or(Bad)?)?;
        Ok(Words(
            bytes
                .chunks_exact(4)
                .map(|word| u32::from_le_bytes([word[0], word[1], word[2], word[3]]))
                .collect(),
        ))
    }
}

/// An optional value given by reference, written as [`Option`] writes it.
pub fn put_option<T: Image>(value: Option<&T>, w: &mut Writer) {
    match value {
        None => w.u8(0),
        Some(value) => {
            w.u8(1);
            value.put(w);
        }
    }
}

impl<T: Image> Image for Option<T> {
    fn put(&self, w: &mut Writer) {
        put_option(self.as_ref(), w);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        match r.u8()? {
            0 => Ok(None),
            1 => Ok(Some(T::get(r)?)),
            _ => Err(Bad),
        }
    }
}

impl<T: Image> Image for Range<T> {
    fn put(&self, w: &mut Writer) {
        self.start.put(w);
        self.end.put(w);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let start = T::get(r)?;
        let end = T::get(r)?;
        Ok(start..end)
    }
}

impl<T: Image + Copy> Image for Cell<T> {
    fn put(&self, w: &mut Writer) {
        self.get().put(w);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(Cell::new(T::get(r)?))
    }
}

impl<T: Image> Image for RefCell<T> {
    fn put(&self, w: &mut Writer) {
        match self.try_borrow() {
            Ok(value) => value.put(w),
            Err(_) => w.refuse("a cell borrowed while the state is written"),
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(RefCell::new(T::get(r)?))
    }
}

impl<T: Image> Image for OnceCell<T> {
    fn put(&self, w: &mut Writer) {
        put_option(self.get(), w);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let cell = OnceCell::new();
        if let Some(value) = Option::<T>::get(r)? {
            let _ = cell.set(value);
        }
        Ok(cell)
    }
}

impl<T: Image> Image for OnceLock<T> {
    fn put(&self, w: &mut Writer) {
        put_option(self.get(), w);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let cell = OnceLock::new();
        if let Some(value) = Option::<T>::get(r)? {
            let _ = cell.set(value);
        }
        Ok(cell)
    }
}

impl<T: Image + 'static> Image for Rc<T> {
    fn put(&self, w: &mut Writer) {
        w.shared::<Rc<T>>(Rc::as_ptr(self) as usize, |w| (**self).put(w));
    }
    fn get(r: &mut Reader) -> Read<Self> {
        r.shared(|r| Ok(Rc::new(T::get(r)?)))
    }
}

impl<T: Image + 'static> Image for Rc<[T]> {
    fn put(&self, w: &mut Writer) {
        w.shared::<Rc<[T]>>(Rc::as_ptr(self).cast::<u8>() as usize, |w| {
            w.length(self.len());
            for item in self.iter() {
                item.put(w);
            }
        });
    }
    fn get(r: &mut Reader) -> Read<Self> {
        r.shared(|r| Ok(Rc::from(Vec::<T>::get(r)?)))
    }
}

impl<T: Image + 'static> Image for Arc<T> {
    fn put(&self, w: &mut Writer) {
        w.shared::<Arc<T>>(Arc::as_ptr(self) as usize, |w| (**self).put(w));
    }
    fn get(r: &mut Reader) -> Read<Self> {
        r.shared(|r| Ok(Arc::new(T::get(r)?)))
    }
}

impl<K: Image + Ord, V: Image> Image for BTreeMap<K, V> {
    fn put(&self, w: &mut Writer) {
        w.length(self.len());
        for (key, value) in self {
            key.put(w);
            value.put(w);
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let len = r.length()?;
        let mut map = BTreeMap::new();
        for _ in 0..len {
            let key = K::get(r)?;
            let value = V::get(r)?;
            map.insert(key, value);
        }
        Ok(map)
    }
}

impl<K: Image + Ord> Image for BTreeSet<K> {
    fn put(&self, w: &mut Writer) {
        w.length(self.len());
        for key in self {
            key.put(w);
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let len = r.length()?;
        let mut set = BTreeSet::new();
        for _ in 0..len {
            set.insert(K::get(r)?);
        }
        Ok(set)
    }
}

/// A map by hash is written in the order it iterates, and read back by
/// inserting in that order. No reader of a map by hash depends on its order.
#[allow(clippy::disallowed_types)]
impl<K: Image + Eq + Hash, V: Image, S: BuildHasher + Default> Image for HashMap<K, V, S> {
    fn put(&self, w: &mut Writer) {
        w.length(self.len());
        for (key, value) in self {
            key.put(w);
            value.put(w);
        }
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let len = r.length()?;
        let mut map = HashMap::with_capacity_and_hasher(len, S::default());
        for _ in 0..len {
            let key = K::get(r)?;
            let value = V::get(r)?;
            map.insert(key, value);
        }
        Ok(map)
    }
}

macro_rules! image_tuples {
    ($(($($t:ident),+);)*) => {$(
        #[allow(non_snake_case)]
        impl<$($t: Image),+> Image for ($($t,)+) {
            fn put(&self, w: &mut Writer) {
                let ($($t,)+) = self;
                $( $t.put(w); )+
            }
            fn get(r: &mut Reader) -> Read<Self> {
                $( let $t = $t::get(r)?; )+
                Ok(($($t,)+))
            }
        }
    )*};
}

image_tuples! {
    (A);
    (A, B);
    (A, B, C);
    (A, B, C, D);
    (A, B, C, D, E);
}

impl Image for BigUint {
    fn put(&self, w: &mut Writer) {
        w.bytes(&self.to_bytes_le());
    }
    fn get(r: &mut Reader) -> Read<Self> {
        Ok(BigUint::from_bytes_le(r.bytes()?))
    }
}

impl Image for BigInt {
    fn put(&self, w: &mut Writer) {
        let (sign, bytes) = self.to_bytes_le();
        w.u8(match sign {
            Sign::Minus => 0,
            Sign::NoSign => 1,
            Sign::Plus => 2,
        });
        w.bytes(&bytes);
    }
    fn get(r: &mut Reader) -> Read<Self> {
        let sign = match r.u8()? {
            0 => Sign::Minus,
            1 => Sign::NoSign,
            2 => Sign::Plus,
            _ => return Err(Bad),
        };
        Ok(BigInt::from_bytes_le(sign, r.bytes()?))
    }
}

/// A sum of `bytes` that a change to any of them changes, almost surely: a
/// file cut short, or with bits flipped, gives another sum. It guards
/// against damage, not against a writer that means harm, and reads eight
/// bytes at a step.
pub fn checksum(bytes: &[u8]) -> u64 {
    const K: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut sum: u64 = (bytes.len() as u64).wrapping_mul(K);
    let mut words = bytes.chunks_exact(8);
    for word in &mut words {
        let mut eight = [0u8; 8];
        eight.copy_from_slice(word);
        sum = (sum.rotate_left(23) ^ u64::from_le_bytes(eight)).wrapping_mul(K);
    }
    let mut last = [0u8; 8];
    for (to, from) in last.iter_mut().zip(words.remainder()) {
        *to = *from;
    }
    sum = (sum.rotate_left(23) ^ u64::from_le_bytes(last)).wrapping_mul(K);
    sum ^ (sum >> 29)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bytes_and_words_are_written_as_their_vectors() {
        let (bytes, words) = (vec![1u8, 2, 255], vec![7u32, u32::MAX, 0]);
        let image = |put: &dyn Fn(&mut Writer)| {
            let mut w = Writer::new();
            put(&mut w);
            w.finish().unwrap()
        };
        let plain = image(&|w| {
            bytes.put(w);
            words.put(w);
        });
        let bulk = image(&|w| {
            Bytes(bytes.clone()).put(w);
            Words(words.clone()).put(w);
        });
        assert_eq!(plain, bulk);
        let mut r = Reader::new(&bulk);
        assert_eq!(Bytes::get(&mut r).unwrap().0, bytes);
        assert_eq!(Words::get(&mut r).unwrap().0, words);
        // A length past the end is refused, not read.
        assert!(Words::get(&mut Reader::new(&[9, 0, 0, 0, 1])).is_err());
    }

    #[test]
    fn a_shared_value_is_read_back_shared() {
        let one = Rc::new(7u32);
        let list = vec![one.clone(), one, Rc::new(8)];
        let mut w = Writer::new();
        list.put(&mut w);
        let bytes = w.finish().unwrap();
        let back = Vec::<Rc<u32>>::get(&mut Reader::new(&bytes)).unwrap();
        assert!(Rc::ptr_eq(&back[0], &back[1]));
        assert_eq!(*back[2], 8);
    }

    #[test]
    fn a_flipped_bit_changes_the_sum() {
        let bytes: Vec<u8> = (0..1000u32).map(|n| (n * 7) as u8).collect();
        let sum = checksum(&bytes);
        for at in [0, 7, 8, 500, 999] {
            let mut changed = bytes.clone();
            changed[at] ^= 1;
            assert_ne!(checksum(&changed), sum);
        }
        assert_ne!(checksum(&bytes[..999]), sum);
    }

    #[test]
    fn bytes_cut_short_are_refused() {
        let mut w = Writer::new();
        vec![String::from("abc"), String::from("de")].put(&mut w);
        let bytes = w.finish().unwrap();
        for end in 0..bytes.len() {
            assert!(Vec::<String>::get(&mut Reader::new(&bytes[..end])).is_err());
        }
    }
}
