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
//! whose digits are on the heap, is dropped with the region, and a large one
//! is kept once however many times it is made.
//!
//! **Why a region and not counts.** A definition makes its values and drops
//! nearly all of them before it ends. With counts every copy of a shared part
//! wrote its count, every drop wrote it back and walked the value, and every
//! part freed was its own call to the allocator. Here a copy is a copy of
//! the bytes and a drop is nothing.
//!
//! **The cage.** Every chunk of every region lies in one range of address
//! space, the cage, reserved once for the process and mapped page by page
//! as regions grow into it. A part a value shares is then a [`Ref`]: its
//! offset in the cage, four bytes where a reference takes eight, read by
//! adding the start of the cage. So a value is 28 bytes and aligned at four,
//! where it was 40 and aligned at eight, and so is a little more than half of
//! every node and cell that holds one. Pointer compression in V8 and the
//! compressed references of the JVM keep the parts of a heap the same way.
//! A chunk given back is kept for the next region while the chunks kept so
//! stay under [`RETAINED`], and returned to the system past that.
#![allow(unsafe_code)]

use std::alloc::Layout;
use std::cell::{Cell, RefCell, UnsafeCell};
use std::collections::BTreeMap;
use std::fmt;
use std::hash::{BuildHasher, RandomState};
use std::marker::PhantomData;
use std::mem;
use std::num::NonZeroU32;
use std::ops::Deref;
use std::ptr::{self, NonNull};
use std::slice;
use std::sync::{Mutex, OnceLock, PoisonError};

use hashbrown::HashTable;

use crate::nat::BigUint;

/// The space of the first chunk of a region, in bytes. Most definitions make
/// less than this.
const FIRST_CHUNK: usize = 16 * 1024;

/// The space of the largest chunk. Each chunk doubles the one before up to
/// this, so a region of `n` bytes takes about `log n` chunks.
const LARGEST_CHUNK: usize = 1024 * 1024;

/// The most any item asks for as alignment.
const ALIGN: usize = 16;

/// What an offset counts in: every item starts at a multiple of it, so a
/// 32-bit offset reaches four times as far, and the processor scales it as
/// it reads, at no cost.
const UNIT: usize = 4;

/// How much address space the cage holds: all that a 32-bit offset in
/// [`UNIT`]s reaches, 16 GiB, on a system whose pages the cage maps itself.
/// Only a 64-bit target has that much address space, so a 32-bit one takes
/// the plain allocation below.
#[cfg(all(
    any(target_os = "linux", target_os = "macos"),
    target_pointer_width = "64",
    not(miri)
))]
const CAGE: usize = (1 << 32) * UNIT;

/// How much the cage holds where it is a plain allocation, which holds
/// memory and not address space alone.
#[cfg(all(
    not(all(
        any(target_os = "linux", target_os = "macos"),
        target_pointer_width = "64"
    )),
    not(miri)
))]
const CAGE: usize = 1 << 30;

/// How much the cage holds under Miri, which runs the tests of the region
/// over a plain allocation.
#[cfg(miri)]
const CAGE: usize = 64 << 20;

// Every offset of the cage, counted in units, fits the `u32` of a `Ref`. The
// bound is in `u64`, which holds `1 << 32` on every target.
const _: () = assert!((CAGE / UNIT) as u64 <= 1 << 32);

/// Where the header of every run of no item sits in the cage: in the first
/// page, aligned for any item. Offset zero is never handed out, so an offset
/// is a `NonZeroU32`.
const EMPTY_AT: usize = ALIGN;

/// How many bytes of chunks given back the cage keeps in memory for the next
/// regions. Past this, a chunk given back is returned to the system, which
/// maps fresh pages at its next write. A check of the library peaks at a
/// region of about 150 MB and most regions are far smaller: keeping none
/// costs a fault for every page each region writes, and keeping every one
/// keeps the pages of the largest region for the rest of the run.
const RETAINED: usize = 64 << 20;

/// The start of the cage, dangling until it is made.
///
/// It is written once, as the cage is made, and only read after: a thread
/// reads it only through a place in the cage, which it took after `cage`
/// made the cage, or received from a thread that did. A plain load, where an
/// atomic one is never merged or moved, lets the compiler keep the start in
/// a register along a walk over many references.
struct Base(UnsafeCell<NonNull<u8>>);

// SAFETY: the one write happens before every read, as said above.
unsafe impl Sync for Base {}

static BASE: Base = Base(UnsafeCell::new(NonNull::dangling()));

/// A closed number of more bits than this is kept once in its region: two
/// equal ones are one. The checker makes the same large number again and
/// again where a definition of the library computes on it in unary steps:
/// `length_of` divides by 2^65536, and each `div` it unfolds takes the
/// predecessor of that divisor afresh. Below this a number is a few words,
/// and keeping it twice costs less than looking it up.
const SHARED_BITS: u64 = 1024;

/// The start of the cage. It is made before any offset exists, since an
/// offset is only ever taken of a place in a chunk or of the empty header.
#[inline(always)]
fn base() -> NonNull<u8> {
    // SAFETY: the one write happens before every read (see `Base`).
    unsafe { *BASE.0.get() }
}

/// The address space of the cage and its pages, as the system gives them:
/// reserved at once, mapped as chunks are first handed out, and given back
/// with their contents dropped.
#[cfg(all(
    any(target_os = "linux", target_os = "macos"),
    target_pointer_width = "64",
    not(miri)
))]
mod pages {
    use std::ffi::c_int;

    /// The pages are dropped at once and read as zeros after.
    #[cfg(target_os = "linux")]
    const GIVE_BACK: c_int = libc::MADV_DONTNEED;
    /// The system takes the pages when it needs them, and stops counting
    /// them as memory of the process at once. With `MADV_FREE` they would
    /// count until the system took them; the allocator of macOS gives its
    /// pages back the same way.
    #[cfg(target_os = "macos")]
    const GIVE_BACK: c_int = libc::MADV_FREE_REUSABLE;

    /// The size of a page of the system. It is read and not assumed: a page
    /// is 4 KiB on x86-64, 16 KiB on the arm64 of macOS and up to 64 KiB on
    /// some arm64 and ppc64 kernels of Linux, and `mprotect` refuses an
    /// address that does not start one.
    ///
    /// # Cost
    ///
    /// One call to the system, once, as the cage is made.
    pub(super) fn size() -> usize {
        // SAFETY: `sysconf` reads a setting of the system and touches no
        // memory of the program.
        let size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        usize::try_from(size)
            .ok()
            .filter(|size| size.is_power_of_two())
            .expect("the system gave no size of a page")
    }

    /// `len` bytes of address space that nothing may read or write yet, and
    /// that count against no memory.
    ///
    /// # Cost
    ///
    /// One call to the system, once, as the cage is made. No page is touched.
    pub(super) fn reserve(len: usize) -> *mut u8 {
        // SAFETY: an anonymous private mapping with no address asked for
        // touches nothing the program holds.
        let at = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                len,
                libc::PROT_NONE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
                -1,
                0,
            )
        };
        assert!(
            at != libc::MAP_FAILED && !at.is_null(),
            "the system refused to reserve the address space of the regions"
        );
        at.cast()
    }

    /// Makes the `len` bytes at `at`, inside the reservation and on whole
    /// pages, readable and writable.
    ///
    /// # Cost
    ///
    /// One call to the system. A page counts as memory once it is written.
    pub(super) fn map(at: *mut u8, len: usize) {
        // SAFETY: the range lies in the reservation, which nothing else uses.
        let done = unsafe { libc::mprotect(at.cast(), len, libc::PROT_READ | libc::PROT_WRITE) };
        if done != 0 {
            std::alloc::handle_alloc_error(
                std::alloc::Layout::from_size_align(len, 1)
                    .unwrap_or(std::alloc::Layout::new::<u8>()),
            );
        }
    }

    /// Gives the pages of the `len` bytes at `at`, on whole pages, back to
    /// the system. What they held is lost; they stay readable and writable.
    ///
    /// # Cost
    ///
    /// One call to the system.
    pub(super) fn give_back(at: *mut u8, len: usize) {
        // SAFETY: the range lies in the cage and no region holds it, so
        // nothing reads what the call drops. The call only advises: when the
        // system refuses, the pages stay as they are, which is no fault.
        unsafe { libc::madvise(at.cast(), len, GIVE_BACK) };
    }

    /// Counts the pages of the `len` bytes at `at`, given back before, as
    /// memory of the process again, before a region writes them. Linux
    /// counts a page as it is written, so there it is nothing.
    #[cfg(target_os = "macos")]
    pub(super) fn reuse(at: *mut u8, len: usize) {
        // SAFETY: the range lies in the cage and was given back; the call
        // only changes how its pages are counted.
        unsafe { libc::madvise(at.cast(), len, libc::MADV_FREE_REUSE) };
    }

    /// Linux counts a page as it is written.
    #[cfg(target_os = "linux")]
    pub(super) fn reuse(_at: *mut u8, _len: usize) {}
}

/// The cage as a plain allocation, where the cage does not map its pages
/// itself: under Miri, on a 32-bit target, and on a system the module above
/// does not know.
#[cfg(any(
    not(all(
        any(target_os = "linux", target_os = "macos"),
        target_pointer_width = "64"
    )),
    miri
))]
mod pages {
    /// The size the chunks are rounded to. Nothing is mapped, so any size
    /// serves; this one makes the chunks those of a system of 4 KiB pages.
    pub(super) fn size() -> usize {
        4096
    }

    /// `len` bytes of memory that the cage never frees.
    ///
    /// # Cost
    ///
    /// One allocation of `len` bytes, once, as the cage is made.
    pub(super) fn reserve(len: usize) -> *mut u8 {
        let layout = std::alloc::Layout::from_size_align(len, size())
            .unwrap_or(std::alloc::Layout::new::<u8>());
        // SAFETY: the layout has a nonzero size.
        let at = unsafe { std::alloc::alloc(layout) };
        if at.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        at
    }

    /// The memory is there already.
    pub(super) fn map(_at: *mut u8, _len: usize) {}

    /// The memory stays, to be used again.
    pub(super) fn give_back(_at: *mut u8, _len: usize) {}

    /// The memory was never given back.
    pub(super) fn reuse(_at: *mut u8, _len: usize) {}
}

/// The address space every region takes its chunks from, and the chunks
/// given back.
struct Cage {
    /// The size of a page of the system, a power of two. Every chunk starts
    /// and ends on a page, so that its pages are mapped and given back on
    /// their own, and the first page holds the empty header.
    page: usize,
    state: Mutex<CageState>,
}

/// What the cage has handed out and taken back. Offsets here are in bytes.
struct CageState {
    /// The first offset never handed out, a whole number of pages. Every
    /// page below it is mapped.
    next: usize,
    /// The chunks given back whose pages are still in memory, by their size.
    kept: BTreeMap<usize, Vec<usize>>,
    /// The chunks given back whose pages went back to the system, by their
    /// size. One of `kept` is taken first, since it costs no fault.
    released: BTreeMap<usize, Vec<usize>>,
    /// How many bytes of the chunks given back are still in memory.
    retained: usize,
}

/// The cage, made the first time it is asked for.
fn cage() -> &'static Cage {
    static MADE: OnceLock<Cage> = OnceLock::new();
    MADE.get_or_init(|| {
        let page = pages::size();
        let start = pages::reserve(CAGE);
        pages::map(start, page);
        // SAFETY: the empty header lies in the first page, which is mapped,
        // at an offset aligned for it.
        unsafe {
            start
                .wrapping_add(EMPTY_AT)
                .cast::<Header>()
                .write(Header { len: 0 })
        };
        // SAFETY: no place in the cage exists yet, so nothing reads the
        // start while it is written; `get_or_init` runs this once.
        unsafe { *BASE.0.get() = NonNull::new(start).unwrap_or(NonNull::dangling()) };
        Cage {
            page,
            state: Mutex::new(CageState {
                next: page,
                kept: BTreeMap::new(),
                released: BTreeMap::new(),
                retained: 0,
            }),
        }
    })
}

impl Cage {
    /// The offset in bytes of a chunk of `size` bytes, a whole number of
    /// pages, mapped and free for the region that takes it.
    fn take(&self, size: usize) -> usize {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(at) = state.kept.get_mut(&size).and_then(Vec::pop) {
            state.retained -= size;
            return at;
        }
        if let Some(at) = state.released.get_mut(&size).and_then(Vec::pop) {
            pages::reuse(base().as_ptr().wrapping_add(at), size);
            return at;
        }
        let at = state.next;
        assert!(
            at.checked_add(size).is_some_and(|end| end <= CAGE),
            "the values of the checker outgrew their {} MB of address space",
            CAGE >> 20
        );
        pages::map(base().as_ptr().wrapping_add(at), size);
        state.next = at + size;
        at
    }

    /// Takes back the chunk of `size` bytes at `at`. Its pages stay in memory
    /// while the chunks kept so stay under [`RETAINED`].
    fn give_back(&self, at: usize, size: usize) {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if state.retained + size <= RETAINED {
            state.retained += size;
            state.kept.entry(size).or_default().push(at);
        } else {
            pages::give_back(base().as_ptr().wrapping_add(at), size);
            state.released.entry(size).or_default().push(at);
        }
    }
}

/// A place in a region, as its offset in the cage, counted in [`UNIT`]s: four
/// bytes where a reference takes eight. It reads as the reference it stands
/// for, for as long as the region.
///
/// # Invariants
///
/// `at` times [`UNIT`] is the offset from the start of the cage of an item of
/// type `T`, written in a region that lives for `'r`, or of the empty header.
pub struct Ref<'r, T> {
    at: NonZeroU32,
    _of: PhantomData<&'r T>,
}

impl<T> Clone for Ref<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Ref<'_, T> {}

impl<'r, T> Ref<'r, T> {
    /// The place of `item`.
    ///
    /// # Safety
    ///
    /// `item` is an item a region holds, or the empty header: it lies in the
    /// cage, past its first byte, at a multiple of [`UNIT`] from its start.
    /// The offset of anything else does not fit the `u32` of the place, or
    /// reads back as another address, which `get` would dereference.
    ///
    /// # Cost
    ///
    /// Constant: a subtraction and a shift.
    #[inline]
    unsafe fn new(item: &'r T) -> Ref<'r, T> {
        let at = ptr::from_ref(item)
            .addr()
            .wrapping_sub(base().as_ptr().addr());
        debug_assert!(
            at != 0 && at < CAGE && at.is_multiple_of(UNIT),
            "a reference outside the cage"
        );
        Ref {
            at: NonZeroU32::new((at / UNIT) as u32).unwrap_or(NonZeroU32::MIN),
            _of: PhantomData,
        }
    }

    /// The item, for as long as the region.
    ///
    /// # Cost
    ///
    /// Constant: one load of the start of the cage, which a walk over many
    /// references does once, and one addition, scaled as the processor
    /// reads.
    #[inline]
    pub fn get(self) -> &'r T {
        // SAFETY: by the invariant the place holds an item of type `T` that a
        // region holds for `'r`, written and only read.
        unsafe { &*self.place() }
    }

    /// The address of the place, derived from the start of the cage, so that
    /// what follows the item in its region is in reach of it too.
    #[inline]
    fn place(self) -> *const T {
        // SAFETY: by the invariant the place lies in the cage, one range
        // reserved at once, so the sum stays inside it. Being inside it and
        // derived from its start, which is not null, the place is not null
        // either, and the compiler need not ask.
        unsafe { base().add(self.at.get() as usize * UNIT) }
            .cast::<T>()
            .as_ptr()
    }

    /// The offset: two copies of one place have the same, and no other place
    /// of the cage alive with it has it.
    #[inline]
    pub fn offset(self) -> usize {
        self.at.get() as usize
    }
}

impl<T> Deref for Ref<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        self.get()
    }
}

/// Two places compare as the items they hold, as two references do.
impl<T: PartialEq> PartialEq for Ref<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.get() == other.get()
    }
}

impl<T: Eq> Eq for Ref<'_, T> {}

/// Two places are ordered as the items they hold, as two references are.
impl<T: PartialOrd> PartialOrd for Ref<'_, T> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        self.get().partial_cmp(other.get())
    }
}

impl<T: fmt::Debug> fmt::Debug for Ref<'_, T> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.get(), out)
    }
}

/// Space that values are made in, all of it given back when the region is
/// dropped.
///
/// # Invariants
///
/// `next..end` is the free space of the last chunk of `chunks`, or both are
/// null before the first chunk is made. Every chunk was taken from the cage
/// and is given back to it when the region is dropped. Every item starts at a
/// multiple of [`UNIT`] from the start of the cage, so a [`Ref`] names it.
/// Nothing written in a chunk has a destructor (`alloc` checks it), but the
/// closed numbers in `nats`, which dropping the region drops.
pub struct Region {
    /// Each chunk by its offset in the cage, and its size.
    chunks: RefCell<Vec<(usize, usize)>>,
    next: Cell<*mut u8>,
    end: Cell<*mut u8>,
    /// The closed numbers written in the chunks, dropped with the region.
    nats: RefCell<Vec<NonNull<BigUint>>>,
    /// The numbers of `nats` above [`SHARED_BITS`], found by their value.
    large: RefCell<HashTable<NonNull<BigUint>>>,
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
            large: RefCell::new(HashTable::new()),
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

    /// Space for `layout`, aligned as it asks and at least at [`UNIT`].
    ///
    /// # Cost
    ///
    /// Constant: a pointer moves, but where the last chunk has no room left,
    /// one chunk is taken from the cage.
    fn space(&self, layout: Layout) -> NonNull<u8> {
        assert!(layout.align() <= ALIGN, "an item aligned past a chunk");
        let next = self.next.get();
        let start = next.wrapping_add(next.align_offset(layout.align().max(UNIT)));
        let room = self.end.get().addr().checked_sub(start.addr());
        if !next.is_null() && room.is_some_and(|room| room >= layout.size()) {
            self.next.set(start.wrapping_add(layout.size()));
            // SAFETY: `start` is inside the live chunk, so it is not null.
            return unsafe { NonNull::new_unchecked(start) };
        }
        self.space_in_new_chunk(layout)
    }

    /// Space for `layout` at the start of a new chunk, a whole number of
    /// pages.
    #[cold]
    fn space_in_new_chunk(&self, layout: Layout) -> NonNull<u8> {
        let cage = cage();
        let mut chunks = self.chunks.borrow_mut();
        let grown = chunks
            .last()
            .map_or(FIRST_CHUNK, |(_, size)| (size * 2).min(LARGEST_CHUNK));
        let size = grown.max(layout.size()).next_multiple_of(cage.page);
        let at = cage.take(size);
        let raw = base().as_ptr().wrapping_add(at);
        chunks.push((at, size));
        self.next.set(raw.wrapping_add(layout.size()));
        self.end.set(raw.wrapping_add(size));
        // SAFETY: the chunk lies inside the cage, which is not null.
        unsafe { NonNull::new_unchecked(raw) }
    }

    /// `value`, moved into the region. A value with a destructor is refused
    /// when the crate is built: the region would never run it.
    ///
    /// # Cost
    ///
    /// Constant: as `space`, and one copy of the value.
    pub fn alloc<T>(&self, value: T) -> Ref<'_, T> {
        const { assert!(!mem::needs_drop::<T>()) };
        let at = self.space(Layout::new::<T>()).cast::<T>();
        // SAFETY: `at` is fresh space of the layout of `T`, aligned, and
        // nothing was written there yet.
        unsafe { at.as_ptr().write(value) };
        // SAFETY: the value was written just above, is only read from here
        // on, and lives as long as the region.
        let item = unsafe { &*at.as_ptr() };
        // SAFETY: `space` hands out space in a chunk of the cage, at a
        // multiple of a unit and past the first page.
        unsafe { Ref::new(item) }
    }

    /// A closed number, kept for as long as the region. A number above
    /// [`SHARED_BITS`] equal to one the region holds is that one, and the
    /// copy given is dropped.
    ///
    /// # Cost
    ///
    /// As `space`, and a push onto the list of numbers. Above
    /// [`SHARED_BITS`], one probe of a table hashed by the length and the
    /// outer words of the number, and a comparison of the whole number with
    /// each of the same hash.
    pub fn nat(&self, value: BigUint) -> Ref<'_, BigUint> {
        if value.bits() <= SHARED_BITS {
            let held = self.write_nat(value);
            // SAFETY: the number lies in a chunk of the region, where `space`
            // put it.
            return unsafe { Ref::new(held) };
        }
        let hash = large_hash(&value);
        let found = self
            .large
            .borrow()
            .find(hash, |held| {
                // SAFETY: each number of the table was written in a chunk of this
                // region and is dropped only with it.
                unsafe { held.as_ref() == &value }
            })
            .copied();
        let held = match found {
            // SAFETY: as above.
            Some(held) => unsafe { &*held.as_ptr() },
            None => {
                let held = self.write_nat(value);
                self.large
                    .borrow_mut()
                    .insert_unique(hash, NonNull::from(held), |held| {
                        // SAFETY: as above.
                        large_hash(unsafe { held.as_ref() })
                    });
                held
            }
        };
        // SAFETY: the number, found or written, lies in a chunk of the
        // region, where `space` put it.
        unsafe { Ref::new(held) }
    }

    /// `value`, written in the region and dropped with it.
    fn write_nat(&self, value: BigUint) -> &BigUint {
        let at = self.space(Layout::new::<BigUint>()).cast::<BigUint>();
        // SAFETY: `at` is fresh space of the layout of a number.
        unsafe { at.as_ptr().write(value) };
        self.nats.borrow_mut().push(at);
        // SAFETY: the number was written above and is dropped only with the
        // region.
        unsafe { &*at.as_ptr() }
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

    /// The run of the `count` items `items` yields. An iterator that yields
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
            // SAFETY: `written` is below `count`, so the place is inside the
            // space for items, and nothing was written there yet.
            unsafe { at.wrapping_add(written).write(item) };
            written += 1;
        }
        assert_eq!(written, len, "an iterator yielded fewer items than it said");
        // SAFETY: the header starts the space, which is aligned for it.
        unsafe { header.as_ptr().write(Header { len: len as u32 }) };
        // SAFETY: the header was written above and lives as long as the
        // region.
        let held = unsafe { header.as_ref() };
        // SAFETY: `space` hands out space in a chunk of the cage, at a
        // multiple of a unit and past the first page.
        let header = unsafe { Ref::new(held) };
        Thin {
            header,
            _items: PhantomData,
        }
    }
}

impl Drop for Region {
    fn drop(&mut self) {
        for number in self.nats.get_mut().drain(..) {
            // SAFETY: each number was written in a chunk of this region and
            // is dropped here once: nothing reads it once the region is gone.
            unsafe { ptr::drop_in_place(number.as_ptr()) };
        }
        let cage = cage();
        for (at, size) in self.chunks.get_mut().drain(..) {
            cage.give_back(at, size);
        }
    }
}

impl fmt::Debug for Region {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "Region({} bytes)", self.footprint())
    }
}

/// The hash of a large number, by its length and its outer words: three
/// words to read, whatever its length. Numbers of one length that differ
/// only in the words between share the hash, whatever the keys of the
/// hasher, and are told apart by comparing them whole: a region that held
/// many such numbers would compare each new one with all of them. A check
/// makes few large numbers, and the same ones again (see [`SHARED_BITS`]),
/// and a hash of every word would read the whole number each time one is
/// made.
fn large_hash(value: &BigUint) -> u64 {
    static KEYS: OnceLock<RandomState> = OnceLock::new();
    let mut digits = value.iter_u64_digits();
    let low = digits.next();
    let high = digits.next_back();
    KEYS.get_or_init(RandomState::new)
        .hash_one((value.bits(), low, high))
}

/// What a run starts with. The items follow, at the first offset their
/// alignment allows. It is aligned as its one `u32` is, so a run of values,
/// which are aligned at four, spends four bytes before its items.
#[repr(C)]
struct Header {
    len: u32,
}

/// A run of items in a region, behind the four bytes of a [`Ref`] to its
/// header: a copy is a copy of those bytes, and the items are never written
/// again.
///
/// # Invariants
///
/// `header` is a header whose `len` items follow it, written and alive for
/// `'r`; or the empty header at [`EMPTY_AT`] in the cage, of no item, which is
/// aligned for any item, so its items, of which there are none, start at an
/// address aligned for `T` too.
pub struct Thin<'r, T> {
    header: Ref<'r, Header>,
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
    /// Constant: every run of no item shares one header, in the first page of
    /// the cage, outside any region.
    pub fn empty() -> Thin<'r, T> {
        // The empty header is written when the cage is made.
        let _ = cage();
        Thin {
            header: Ref {
                at: NonZeroU32::new((EMPTY_AT / UNIT) as u32).unwrap_or(NonZeroU32::MIN),
                _of: PhantomData,
            },
            _items: PhantomData,
        }
    }

    /// The layout of a run of `count` items.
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

    /// Where the header is, derived from the start of the cage: the items
    /// that follow the header are reached from it.
    #[inline]
    fn header_at(self) -> NonNull<Header> {
        // SAFETY: the place is inside the cage, which is not null.
        unsafe { NonNull::new_unchecked(self.header.place().cast_mut()) }
    }

    /// The items, for as long as the region.
    ///
    /// # Cost
    ///
    /// Constant: it reads the length in the header and borrows the items.
    #[inline]
    pub fn as_slice(self) -> &'r [T] {
        let len = self.header.get().len as usize;
        // SAFETY: by the invariant `len` items follow the header, written and
        // alive for `'r`, and only read. A run of no item reads nothing, at
        // an address aligned for `T`.
        unsafe { slice::from_raw_parts(Self::items_at(self.header_at()), len) }
    }

    /// The address of the run: two copies of one run have the same one, and
    /// no other run of the region has it.
    pub fn address(self) -> usize {
        self.header.offset()
    }

    /// True when the two are one run.
    pub fn ptr_eq(this: Self, other: Self) -> bool {
        this.header.offset() == other.header.offset()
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
    use super::{Ref, Region, Thin, UNIT};
    use crate::nat::BigUint;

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
    fn a_run_and_a_place_are_four_bytes_and_their_options_too() {
        assert_eq!(std::mem::size_of::<Thin<'_, u64>>(), 4);
        assert_eq!(std::mem::size_of::<Option<Thin<'_, u64>>>(), 4);
        assert_eq!(std::mem::size_of::<Ref<'_, [u64; 9]>>(), 4);
        assert_eq!(std::mem::size_of::<Option<Ref<'_, u8>>>(), 4);
    }

    #[test]
    fn a_place_reads_back_the_item_written_there_and_tells_it_from_another() {
        let region = Region::new();
        let first = region.alloc((7u64, 8u8));
        let second = region.alloc((7u64, 8u8));
        let one = region.alloc(1u8);
        assert_eq!(*first.get(), (7, 8));
        assert_eq!(first, second);
        assert_ne!(first.offset(), second.offset());
        // An item aligned below a unit still starts at a unit.
        assert_eq!(*one.get(), 1);
        assert!(std::ptr::from_ref(one.get()).addr().is_multiple_of(UNIT));
    }

    #[test]
    fn a_large_number_is_kept_once_in_its_region() {
        let region = Region::new();
        let big = |shift: usize| BigUint::from(1u32) << shift;
        let one = region.nat(big(2000));
        let again = region.nat(big(2000));
        assert_eq!(one.offset(), again.offset());
        // The same length and the same outer words, and another number.
        let inside = region.nat(big(2000) + big(1000));
        let elsewhere = region.nat(big(2000) + big(1001));
        assert_ne!(inside.offset(), elsewhere.offset());
        assert_eq!(*elsewhere.get(), big(2000) + big(1001));
        // A small number is written each time.
        assert_ne!(region.nat(big(3)).offset(), region.nat(big(3)).offset());
    }

    #[test]
    fn regions_made_one_after_another_read_what_each_wrote() {
        for round in 0u64..64 {
            let region = Region::new();
            let runs: Vec<_> = (0..2_000u64).map(|n| region.run([n, round])).collect();
            for (n, run) in (0u64..).zip(&runs) {
                assert_eq!(&**run, &[n, round]);
            }
        }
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
