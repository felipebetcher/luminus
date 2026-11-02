//! A shared run of items behind one thin pointer: one allocation that holds
//! the count of its owners, the length, a head of the owner's choosing and
//! then the items.
//!
//! An `Rc<[T]>` is two words, the address and the length, and its allocation
//! keeps a count of weak owners that nothing here uses. A [`ThinRc`] is one
//! word, and its counts take one word between them. The runs of values of a
//! call and of the eliminations of a spine are held in every value, so a
//! word less in each is a word less in every value.
//!
//! No vetted crate offers it: `triomphe`'s `ThinArc` counts its owners
//! atomically, which every copy would pay for, and `thin-dst`'s `ThinRc`,
//! last released in 2020, keeps both counts of `Rc` and a word of length
//! beside the head.
#![allow(unsafe_code)]

use std::alloc::{self, Layout};
use std::cell::Cell;
use std::fmt;
use std::marker::PhantomData;
use std::mem::{self, ManuallyDrop};
use std::ops::Deref;
use std::ptr::{self, NonNull};
use std::slice;

/// What the allocation starts with. The items follow it, at the first offset
/// their alignment allows.
#[repr(C)]
struct Header<H> {
    owners: Cell<u32>,
    len: u32,
    head: H,
}

/// A run of `T` shared by every copy, with a head `H` beside it, behind one
/// word. A copy counts one more owner; the last owner to go drops the head
/// and the items and frees the allocation.
///
/// # Invariants
///
/// `ptr` points to a live allocation of [`ThinRc::layout`] for `len` items,
/// whose header has `owners` at least one, counting this one, and whose `len`
/// items are initialized. Nothing writes an item or the head once it is
/// made: they are only read, through shared references.
pub struct ThinRc<T, H = ()> {
    ptr: NonNull<Header<H>>,
    _owns: PhantomData<(H, T)>,
}

impl<T, H> ThinRc<T, H> {
    /// Where the items start, from the start of the allocation.
    const ITEMS: usize = {
        let header = mem::size_of::<Header<H>>();
        let align = mem::align_of::<T>();
        (header + align - 1) & !(align - 1)
    };

    /// The layout of an allocation of `len` items.
    ///
    /// # Panics
    ///
    /// When `len` does not fit in a `u32` or the allocation would not fit in
    /// the address space, as `Vec` panics on a capacity it cannot have.
    fn layout(len: usize) -> Layout {
        assert!(
            u32::try_from(len).is_ok(),
            "a run of more than u32::MAX items"
        );
        let items = Layout::array::<T>(len).expect("a run larger than the address space");
        let (layout, at) = Layout::new::<Header<H>>()
            .extend(items)
            .expect("a run larger than the address space");
        debug_assert_eq!(at, Self::ITEMS);
        layout.pad_to_align()
    }

    /// An allocation for `len` items with its header written: one owner,
    /// `len` and `head`. The items are not written.
    fn allocate(head: H, len: usize) -> NonNull<Header<H>> {
        let layout = Self::layout(len);
        // SAFETY: the layout has a nonzero size, since the header holds two
        // `u32`.
        let raw = unsafe { alloc::alloc(layout) };
        let Some(ptr) = NonNull::new(raw.cast::<Header<H>>()) else {
            alloc::handle_alloc_error(layout)
        };
        let header = Header {
            owners: Cell::new(1),
            len: len as u32,
            head,
        };
        // SAFETY: `ptr` is a fresh allocation of `layout`, which starts with
        // a `Header<H>` and is aligned for it.
        unsafe { ptr.as_ptr().write(header) };
        ptr
    }

    /// Where the first item is, in the allocation at `ptr`.
    fn items_at(ptr: NonNull<Header<H>>) -> *mut T {
        ptr.as_ptr()
            .cast::<u8>()
            .wrapping_add(Self::ITEMS)
            .cast::<T>()
    }

    /// The run of `items`, moved in, under `head`.
    ///
    /// # Cost
    ///
    /// One allocation and one copy of the items; the vector's buffer is
    /// freed.
    pub fn from_vec(head: H, mut items: Vec<T>) -> Self {
        let len = items.len();
        let ptr = Self::allocate(head, len);
        // SAFETY: the allocation has room for `len` items from `items_at`,
        // and a fresh allocation does not overlap the vector's.
        unsafe { ptr::copy_nonoverlapping(items.as_ptr(), Self::items_at(ptr), len) };
        // SAFETY: the items were moved out by the copy above; a length of
        // zero makes the vector forget them, and it frees only its buffer.
        unsafe { items.set_len(0) };
        ThinRc {
            ptr,
            _owns: PhantomData,
        }
    }

    /// The run of `items`, moved in, under `head`.
    ///
    /// # Cost
    ///
    /// One allocation and one copy of the items.
    pub fn from_array<const N: usize>(head: H, items: [T; N]) -> Self {
        let ptr = Self::allocate(head, N);
        let items = ManuallyDrop::new(items);
        // SAFETY: the allocation has room for `N` items from `items_at`; the
        // array is not dropped, so each item is moved and not copied.
        unsafe { ptr::copy_nonoverlapping(items.as_ptr(), Self::items_at(ptr), N) };
        ThinRc {
            ptr,
            _owns: PhantomData,
        }
    }

    /// The run of what `items` yields, under `head`. An iterator that says
    /// how many it yields is written straight into the allocation; any other
    /// is collected first.
    ///
    /// # Cost
    ///
    /// One allocation and one pass over the items; an iterator that does not
    /// say how many it yields costs a vector besides, as [`Self::from_vec`].
    pub fn from_iter_with<I: IntoIterator<Item = T>>(head: H, items: I) -> Self {
        let items = items.into_iter();
        match items.size_hint() {
            (low, Some(high)) if low == high => Self::from_exact(head, low, items),
            _ => Self::from_vec(head, items.collect()),
        }
    }

    /// The run of the `len` items `items` yields. An iterator that yields
    /// another number than it said is a fault of its own: the items written
    /// are dropped, the allocation is freed and the call panics.
    fn from_exact(head: H, len: usize, items: impl Iterator<Item = T>) -> Self {
        /// What is dropped if the iterator panics or falls short: the items
        /// written so far, the head and the allocation.
        struct Partial<T, H> {
            ptr: NonNull<Header<H>>,
            written: usize,
            len: usize,
            _owns: PhantomData<(H, T)>,
        }
        impl<T, H> Drop for Partial<T, H> {
            fn drop(&mut self) {
                let items = ThinRc::<T, H>::items_at(self.ptr);
                let written = ptr::slice_from_raw_parts_mut(items, self.written);
                // SAFETY: the first `written` items were written and nothing
                // else owns them.
                unsafe { ptr::drop_in_place(written) };
                // SAFETY: the header was written by `allocate`, so the place
                // of its head is in the allocation.
                let head = unsafe { &raw mut (*self.ptr.as_ptr()).head };
                // SAFETY: the head was written by `allocate` and nothing else
                // owns it.
                unsafe { ptr::drop_in_place(head) };
                // SAFETY: the allocation was made with this layout and
                // nothing points into it any more.
                unsafe {
                    alloc::dealloc(self.ptr.as_ptr().cast(), ThinRc::<T, H>::layout(self.len))
                };
            }
        }
        let mut partial: Partial<T, H> = Partial {
            ptr: Self::allocate(head, len),
            written: 0,
            len,
            _owns: PhantomData,
        };
        for item in items.take(len) {
            let at = Self::items_at(partial.ptr).wrapping_add(partial.written);
            // SAFETY: `written` is below `len`, so `at` is within the room
            // for items, and nothing was written there yet.
            unsafe { at.write(item) };
            partial.written += 1;
        }
        assert_eq!(
            partial.written, len,
            "an iterator yielded fewer items than it said"
        );
        let ptr = partial.ptr;
        mem::forget(partial);
        ThinRc {
            ptr,
            _owns: PhantomData,
        }
    }

    fn header(&self) -> &Header<H> {
        // SAFETY: by the invariant the header is live and initialized while
        // this owner is, and it is only read through shared references.
        unsafe { self.ptr.as_ref() }
    }

    /// The head of the run, shared by every copy.
    pub fn head(&self) -> &H {
        &self.header().head
    }

    /// True when the two are copies of one run.
    pub fn ptr_eq(this: &Self, other: &Self) -> bool {
        this.ptr == other.ptr
    }

    /// The address of the run: the same for every copy, and another run's
    /// only once every copy of this one is gone.
    pub fn address(&self) -> usize {
        self.ptr.as_ptr().addr()
    }
}

impl<T, H> Deref for ThinRc<T, H> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        let len = self.header().len as usize;
        // SAFETY: by the invariant the `len` items from `items_at` are
        // initialized, live while this owner is, and only read.
        unsafe { slice::from_raw_parts(Self::items_at(self.ptr), len) }
    }
}

impl<T, H> Clone for ThinRc<T, H> {
    fn clone(&self) -> Self {
        let owners = &self.header().owners;
        // As `Rc` does, a count that would wrap aborts: it takes more copies
        // than memory can hold, so only leaked copies reach it.
        let Some(more) = owners.get().checked_add(1) else {
            std::process::abort()
        };
        owners.set(more);
        ThinRc {
            ptr: self.ptr,
            _owns: PhantomData,
        }
    }
}

impl<T, H> Drop for ThinRc<T, H> {
    fn drop(&mut self) {
        let header = self.header();
        let left = header.owners.get() - 1;
        header.owners.set(left);
        if left > 0 {
            return;
        }
        let len = header.len as usize;
        let items = ptr::slice_from_raw_parts_mut(Self::items_at(self.ptr), len);
        // SAFETY: this was the last owner, so nothing else reads the items,
        // and they were initialized.
        unsafe { ptr::drop_in_place(items) };
        // SAFETY: by the invariant the allocation is live, so the place of
        // its head is in it.
        let head = unsafe { &raw mut (*self.ptr.as_ptr()).head };
        // SAFETY: this was the last owner, so nothing else reads the head,
        // and it was initialized.
        unsafe { ptr::drop_in_place(head) };
        // SAFETY: the allocation was made with the layout of `len` items and
        // nothing points into it any more.
        unsafe { alloc::dealloc(self.ptr.as_ptr().cast(), Self::layout(len)) };
    }
}

impl<T, H: Default> Default for ThinRc<T, H> {
    fn default() -> Self {
        Self::from_array(H::default(), [])
    }
}

impl<T, H: Default, const N: usize> From<[T; N]> for ThinRc<T, H> {
    fn from(items: [T; N]) -> Self {
        Self::from_array(H::default(), items)
    }
}

impl<T, H: Default> From<Vec<T>> for ThinRc<T, H> {
    fn from(items: Vec<T>) -> Self {
        Self::from_vec(H::default(), items)
    }
}

impl<T: Clone, H: Default> From<&[T]> for ThinRc<T, H> {
    fn from(items: &[T]) -> Self {
        Self::from_iter_with(H::default(), items.iter().cloned())
    }
}

impl<T, H: Default> FromIterator<T> for ThinRc<T, H> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        Self::from_iter_with(H::default(), items)
    }
}

impl<'a, T, H> IntoIterator for &'a ThinRc<T, H> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: fmt::Debug, H> fmt::Debug for ThinRc<T, H> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

/// A shared run is written once, and every copy of it after as its number.
impl<T: lus_image::Image + 'static, H: lus_image::Image + 'static> lus_image::Image
    for ThinRc<T, H>
{
    fn put(&self, w: &mut lus_image::Writer) {
        w.shared::<ThinRc<T, H>>(self.address(), |w| {
            self.head().put(w);
            w.length(self.len());
            for item in self.iter() {
                item.put(w);
            }
        });
    }

    fn get(r: &mut lus_image::Reader) -> lus_image::Read<Self> {
        r.shared(|r| {
            let head = H::get(r)?;
            let items = Vec::<T>::get(r)?;
            Ok(ThinRc::from_vec(head, items))
        })
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;
    use std::rc::Rc;

    use super::ThinRc;

    /// Counts its drops in a shared cell.
    struct Counted(Rc<Cell<u32>>);

    impl Drop for Counted {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    #[test]
    fn a_run_is_one_word_and_its_option_too() {
        assert_eq!(std::mem::size_of::<ThinRc<u64>>(), 8);
        assert_eq!(std::mem::size_of::<Option<ThinRc<u64, Cell<u32>>>>(), 8);
    }

    #[test]
    fn each_way_of_making_a_run_reads_back_its_items() {
        let made: [ThinRc<String>; 5] = [
            ThinRc::from([String::from("a"), String::from("b")]),
            ThinRc::from(vec![String::from("a"), String::from("b")]),
            ThinRc::from(&[String::from("a"), String::from("b")][..]),
            ["a", "b"].iter().map(|text| String::from(*text)).collect(),
            ["a", "x", "b"]
                .iter()
                .filter(|text| **text != "x")
                .map(|text| String::from(*text))
                .collect(),
        ];
        for run in &made {
            assert_eq!(&run[..], ["a", "b"]);
        }
        let empty: ThinRc<String> = ThinRc::default();
        assert!(empty.is_empty());
    }

    #[test]
    fn the_last_copy_drops_the_head_and_every_item_once() {
        let drops = Rc::new(Cell::new(0));
        let run = ThinRc::from_iter_with(
            Counted(drops.clone()),
            (0..3).map(|_| Counted(drops.clone())),
        );
        let copy = run.clone();
        assert!(ThinRc::ptr_eq(&run, &copy));
        assert_eq!(run.address(), copy.address());
        drop(run);
        assert_eq!(drops.get(), 0);
        drop(copy);
        assert_eq!(drops.get(), 4);
    }

    #[test]
    fn a_head_is_shared_by_every_copy() {
        let run: ThinRc<u8, Cell<u32>> = ThinRc::from_array(Cell::new(0), [1, 2]);
        let copy = run.clone();
        run.head().set(7);
        assert_eq!(copy.head().get(), 7);
    }

    #[test]
    fn an_iterator_that_panics_midway_leaves_nothing_behind() {
        let drops = Rc::new(Cell::new(0));
        let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ThinRc::from_iter_with(
                Counted(drops.clone()),
                (0..3).map(|at| {
                    if at == 2 {
                        panic!("midway")
                    } else {
                        Counted(drops.clone())
                    }
                }),
            )
        }));
        assert!(caught.is_err());
        assert_eq!(drops.get(), 3);
    }

    #[test]
    fn items_of_a_wider_alignment_than_the_header_are_aligned() {
        #[repr(align(32))]
        #[derive(Clone, Copy, PartialEq, Debug)]
        struct Wide(u8);
        let run: ThinRc<Wide> = ThinRc::from([Wide(1), Wide(2), Wide(3)]);
        assert_eq!(run.as_ptr().addr() % 32, 0);
        assert_eq!(&run[..], [Wide(1), Wide(2), Wide(3)]);
    }
}
