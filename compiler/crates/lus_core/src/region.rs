//! The memory the values of one definition live in: a region that hands out
//! space by moving a pointer and gives it all back at once when it is
//! dropped.
//!
//! A value is copied, never counted: every part it shares (a run of
//! arguments, a node of an environment, the cell of a glued call) is a
//! reference into the region, and the region outlives every value made in
//! it. The borrow of the region is the lifetime `'r` of the values, so the
//! types keep a value from outliving its region. Nothing a value holds has a
//! destructor, so a part is never dropped one at a time; a closed number,
//! whose digits are on the heap, is kept on a list the region drops with it.
//!
//! **Why a region and not counts.** A definition makes its values and drops
//! nearly all of them before it ends. With counts every copy of a shared part
//! wrote its count, every drop wrote it back and walked the value, and every
//! part freed was its own call to the allocator. Here a copy is a copy of
//! the bytes and a drop is nothing.
#![allow(unsafe_code)]

use std::alloc::{self, Layout};
use std::cell::{Cell, RefCell};
use std::fmt;
use std::marker::PhantomData;
use std::mem;
use std::ops::Deref;
use std::ptr::{self, NonNull};
use std::slice;

use crate::nat::BigUint;

/// The space of the first chunk of a region, in bytes. Most definitions make
/// less than this.
const FIRST_CHUNK: usize = 16 * 1024;

/// The space of the largest chunk. Each chunk doubles the one before up to
/// this, so a region of `n` bytes takes about `log n` chunks.
const LARGEST_CHUNK: usize = 1024 * 1024;

/// The alignment of every chunk, and the most any item asks for.
const ALIGN: usize = 16;

/// Space that values are made in, all of it given back when the region is
/// dropped.
///
/// # Invariants
///
/// `next..end` is the free space of the last chunk of `chunks`, or both are
/// null before the first chunk is made. Every chunk was allocated with
/// [`Region::chunk_layout`] of its size and is freed when the region is
/// dropped. Nothing written in a chunk has a destructor (`alloc` checks it),
/// so dropping the region drops nothing but the closed numbers in `nats`.
pub struct Region {
    chunks: RefCell<Vec<(NonNull<u8>, usize)>>,
    next: Cell<*mut u8>,
    end: Cell<*mut u8>,
    /// The closed numbers made here. A box keeps the number where it was
    /// put while the list grows, so a reference to one stays good.
    #[allow(clippy::vec_box)]
    nats: RefCell<Vec<Box<BigUint>>>,
}

impl Default for Region {
    fn default() -> Region {
        Region::new()
    }
}

impl Region {
    /// A region that holds nothing yet.
    ///
    /// # Cost
    ///
    /// Constant: no chunk is made until something is written.
    pub fn new() -> Region {
        Region {
            chunks: RefCell::new(Vec::new()),
            next: Cell::new(ptr::null_mut()),
            end: Cell::new(ptr::null_mut()),
            nats: RefCell::new(Vec::new()),
        }
    }

    /// A region that lasts as long as the thread and gives nothing back: for
    /// what is made between two definitions, and outlives neither, while a
    /// run holds no definition open. Each thread has its own.
    ///
    /// # Cost
    ///
    /// Constant: the region is made once per thread and never freed.
    pub fn leaked() -> &'static Region {
        thread_local! {
            static LEAKED: &'static Region = Box::leak(Box::new(Region::new()));
        }
        LEAKED.with(|region| *region)
    }

    /// How many bytes the chunks of the region take.
    pub fn footprint(&self) -> usize {
        self.chunks.borrow().iter().map(|(_, size)| size).sum()
    }

    /// The layout of a chunk of `size` bytes.
    fn chunk_layout(size: usize) -> Layout {
        Layout::from_size_align(size, ALIGN).expect("a chunk larger than the address space")
    }

    /// Space for `layout`, aligned as it asks.
    ///
    /// # Cost
    ///
    /// Constant: a pointer moves, but where the last chunk has no room left,
    /// one allocation of a new chunk.
    fn space(&self, layout: Layout) -> NonNull<u8> {
        assert!(layout.align() <= ALIGN, "an item aligned past a chunk");
        let next = self.next.get();
        let start = next.wrapping_add(next.align_offset(layout.align()));
        let room = self.end.get().addr().checked_sub(start.addr());
        if !next.is_null() && room.is_some_and(|room| room >= layout.size()) {
            self.next.set(start.wrapping_add(layout.size()));
            // SAFETY: `start` is inside the live chunk, so it is not null.
            return unsafe { NonNull::new_unchecked(start) };
        }
        self.space_in_new_chunk(layout)
    }

    /// Space for `layout` at the start of a new chunk.
    #[cold]
    fn space_in_new_chunk(&self, layout: Layout) -> NonNull<u8> {
        let mut chunks = self.chunks.borrow_mut();
        let grown = chunks
            .last()
            .map_or(FIRST_CHUNK, |(_, size)| (size * 2).min(LARGEST_CHUNK));
        let size = grown.max(layout.size().next_multiple_of(ALIGN));
        let chunk_layout = Region::chunk_layout(size);
        // SAFETY: the layout has a nonzero size.
        let raw = unsafe { alloc::alloc(chunk_layout) };
        let Some(chunk) = NonNull::new(raw) else {
            alloc::handle_alloc_error(chunk_layout)
        };
        chunks.push((chunk, size));
        self.next.set(raw.wrapping_add(layout.size()));
        self.end.set(raw.wrapping_add(size));
        chunk
    }

    /// `value`, moved into the region. A value with a destructor is refused
    /// when the crate is built: the region would never run it.
    ///
    /// # Cost
    ///
    /// Constant: as `space`, and one copy of the value.
    pub fn alloc<T>(&self, value: T) -> &T {
        const { assert!(!mem::needs_drop::<T>()) };
        let at = self.space(Layout::new::<T>()).cast::<T>();
        // SAFETY: `at` is fresh space of the layout of `T`, aligned, and
        // nothing was written there yet.
        unsafe { at.as_ptr().write(value) };
        // SAFETY: the value was written just above, is only read from here
        // on, and lives as long as the region.
        unsafe { &*at.as_ptr() }
    }

    /// A closed number, kept for as long as the region.
    ///
    /// # Cost
    ///
    /// One allocation for the box, and a push onto the list of numbers.
    pub fn nat(&self, value: BigUint) -> &BigUint {
        let boxed = Box::new(value);
        let at: *const BigUint = &*boxed;
        self.nats.borrow_mut().push(boxed);
        // SAFETY: the box is never moved out of nor dropped before the
        // region is, and moving the box does not move the number.
        unsafe { &*at }
    }

    /// A run of the items `items` yields, in order.
    ///
    /// # Cost
    ///
    /// One pass over the items. An iterator that says how many it yields is
    /// written straight into the region; any other is collected into a vector
    /// first.
    pub fn run<T: Copy, I: IntoIterator<Item = T>>(&self, items: I) -> Thin<'_, T> {
        let items = items.into_iter();
        match items.size_hint() {
            (low, Some(high)) if low == high => self.run_exact(low, items),
            _ => {
                let collected: Vec<T> = items.collect();
                self.run_of(&collected)
            }
        }
    }

    /// A run that copies `items`.
    ///
    /// # Cost
    ///
    /// One copy of the items.
    pub fn run_of<T: Copy>(&self, items: &[T]) -> Thin<'_, T> {
        self.run_exact(items.len(), items.iter().copied())
    }

    /// The run of the `len` items `items` yields. An iterator that yields
    /// another number than it said is a fault of its own and panics; what it
    /// wrote stays in the region, which drops nothing.
    fn run_exact<T: Copy>(&self, len: usize, items: impl Iterator<Item = T>) -> Thin<'_, T> {
        if len == 0 {
            return Thin::empty();
        }
        let header = self.space(Thin::<T>::layout(len)).cast::<Header>();
        let at = Thin::<T>::items_at(header);
        let mut written = 0;
        for item in items.take(len) {
            // SAFETY: `written` is below `len`, so the place is inside the
            // space for items, and nothing was written there yet.
            unsafe { at.wrapping_add(written).write(item) };
            written += 1;
        }
        assert_eq!(written, len, "an iterator yielded fewer items than it said");
        // SAFETY: the header starts the space, which is aligned for it.
        unsafe { header.as_ptr().write(Header { len: len as u32 }) };
        Thin {
            header,
            _items: PhantomData,
        }
    }
}

impl Drop for Region {
    fn drop(&mut self) {
        for (chunk, size) in self.chunks.get_mut().drain(..) {
            // SAFETY: each chunk was allocated with this layout and nothing
            // reads it once the region is gone: every value made in it
            // borrowed the region.
            unsafe { alloc::dealloc(chunk.as_ptr(), Region::chunk_layout(size)) };
        }
    }
}

impl fmt::Debug for Region {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "Region({} bytes)", self.footprint())
    }
}

/// What a run starts with. The items follow, at the first offset their
/// alignment allows. It is aligned as its one `u32` is, so a run of values,
/// which are aligned at eight, spends eight bytes before its items and
/// starts at an address aligned at eight.
#[repr(C)]
struct Header {
    len: u32,
}

/// The header of every run of no item, at an address aligned for any item,
/// so that the place of the items after it is aligned for theirs.
#[repr(C, align(16))]
struct Empty(Header);

/// The header of every run of no item.
static EMPTY: Empty = Empty(Header { len: 0 });

/// A run of items in a region, behind one word: a copy is a copy of the
/// word, and the items are never written again.
///
/// # Invariants
///
/// `header` points to a header whose `len` items follow it, written and
/// alive for `'r`; or to the header of `EMPTY`, of no item, which is aligned
/// for any item, so its items, of which there are none, start at an address
/// aligned for `T` too.
pub struct Thin<'r, T> {
    header: NonNull<Header>,
    _items: PhantomData<&'r [T]>,
}

impl<T> Clone for Thin<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Thin<'_, T> {}

impl<'r, T> Thin<'r, T> {
    /// Where the items start, from the header.
    const ITEMS: usize = {
        let header = mem::size_of::<Header>();
        let align = mem::align_of::<T>();
        assert!(align <= ALIGN);
        (header + align - 1) & !(align - 1)
    };

    /// The run of no item.
    ///
    /// # Cost
    ///
    /// Constant: every run of no item shares one header, outside any region.
    pub fn empty() -> Thin<'r, T> {
        Thin {
            header: NonNull::from(&EMPTY.0),
            _items: PhantomData,
        }
    }

    /// The layout of a run of `len` items.
    fn layout(len: usize) -> Layout {
        assert!(
            u32::try_from(len).is_ok(),
            "a run of more than u32::MAX items"
        );
        let items = Layout::array::<T>(len).expect("a run larger than the address space");
        let (layout, at) = Layout::new::<Header>()
            .extend(items)
            .expect("a run larger than the address space");
        debug_assert_eq!(at, Self::ITEMS);
        layout
    }

    /// Where the first item is, after the header at `header`.
    fn items_at(header: NonNull<Header>) -> *mut T {
        header
            .as_ptr()
            .cast::<u8>()
            .wrapping_add(Self::ITEMS)
            .cast::<T>()
    }

    /// The items, for as long as the region.
    ///
    /// # Cost
    ///
    /// Constant: it reads the length in the header and borrows the items.
    pub fn as_slice(self) -> &'r [T] {
        // SAFETY: by the invariant the header is alive for `'r`.
        let len = unsafe { self.header.as_ref() }.len as usize;
        // SAFETY: by the invariant `len` items follow the header, written and
        // alive for `'r`, and only read. A run of no item reads nothing, at
        // an address aligned for `T`.
        unsafe { slice::from_raw_parts(Self::items_at(self.header), len) }
    }

    /// The address of the run: two copies of one run have the same one, and
    /// no other run of the region has it.
    pub fn address(self) -> usize {
        self.header.as_ptr().addr()
    }

    /// True when the two are one run.
    pub fn ptr_eq(this: Self, other: Self) -> bool {
        this.header == other.header
    }
}

impl<T> Deref for Thin<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<'a, T> IntoIterator for &'a Thin<'_, T> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: fmt::Debug> fmt::Debug for Thin<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

#[cfg(test)]
mod tests {
    use super::{Region, Thin};

    #[test]
    fn the_items_of_a_run_start_at_the_first_place_their_alignment_allows() {
        assert_eq!(Thin::<'_, u8>::ITEMS, 4);
        assert_eq!(Thin::<'_, u32>::ITEMS, 4);
        assert_eq!(Thin::<'_, u64>::ITEMS, 8);
        assert_eq!(Thin::<'_, u128>::ITEMS, 16);
        let none: Thin<'_, u128> = Thin::empty();
        assert!(none.as_slice().as_ptr().is_aligned());
    }

    #[test]
    fn a_run_is_one_word_and_its_option_too() {
        assert_eq!(std::mem::size_of::<Thin<'_, u64>>(), 8);
        assert_eq!(std::mem::size_of::<Option<Thin<'_, u64>>>(), 8);
    }

    #[test]
    fn each_way_of_making_a_run_reads_back_its_items() {
        let region = Region::new();
        let exact = region.run(0u64..5);
        assert_eq!(&*exact, &[0, 1, 2, 3, 4]);
        let filtered = region.run((0u64..10).filter(|n| n % 3 == 0));
        assert_eq!(&*filtered, &[0, 3, 6, 9]);
        let copied = region.run_of(&[7u8, 8]);
        assert_eq!(&*copied, &[7, 8]);
        let none: Thin<'_, u64> = region.run(std::iter::empty());
        assert!(none.is_empty());
        assert!(Thin::ptr_eq(none, Thin::empty()));
    }

    #[test]
    fn what_is_written_stays_where_it_was_while_chunks_are_added() {
        let region = Region::new();
        let first = region.alloc(41u64);
        let runs: Vec<Thin<'_, u64>> = (0..20_000u64).map(|n| region.run([n, n + 1])).collect();
        for (n, run) in (0u64..).zip(&runs) {
            assert_eq!(&**run, &[n, n + 1]);
        }
        assert_eq!(*first, 41);
        // A run of two `u64` is a header of four bytes, four of padding, and
        // the sixteen bytes of the items.
        assert!(region.footprint() >= 20_000 * 24);
        let big = region.run(0u64..300_000);
        assert_eq!(big.len(), 300_000);
        assert_eq!(big[299_999], 299_999);
    }

    #[test]
    fn a_closed_number_lives_as_long_as_the_region() {
        let region = Region::new();
        let numbers: Vec<_> = (0u32..100)
            .map(|n| region.nat(crate::nat::BigUint::from(n) << 200usize))
            .collect();
        for (n, number) in (0u32..).zip(numbers) {
            assert_eq!(*number, crate::nat::BigUint::from(n) << 200usize);
        }
    }
}
