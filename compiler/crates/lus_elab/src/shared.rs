//! Memory shared by a run and the processes it forks to elaborate
//! definitions (`crate::parallel`).
//!
//! The run maps one region before its first fork, cut into slots. A
//! forked process turns its slot on, and every allocation it makes from
//! then on is taken from the slot, at the same address in the run. What it
//! builds there, a value with no pointer outside the slot, the run reads in
//! place once the process has ended, and clones into its own heap. A free
//! inside the region is nothing: a slot is emptied whole when it is given
//! out again.
//!
//! The global allocator of the command asks [`alloc`] first and [`owns`]
//! before each free; with no slot on, both are one load.
#![allow(unsafe_code)]

use std::alloc::Layout;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

static BASE: AtomicUsize = AtomicUsize::new(0);
static SIZE: AtomicUsize = AtomicUsize::new(0);
static SLOT: AtomicUsize = AtomicUsize::new(0);
/// The next free byte of the slot that is on, or zero with none on.
static NEXT: AtomicUsize = AtomicUsize::new(0);
/// One past the last byte of the slot that is on.
static END: AtomicUsize = AtomicUsize::new(0);
static OVERFLOW: AtomicBool = AtomicBool::new(false);
/// Whether the global allocator of the process asks [`alloc`] and [`owns`].
static TAKES_SLOTS: AtomicBool = AtomicBool::new(false);

/// Says that the global allocator asks [`alloc`] first and [`owns`] before
/// each free. With no such allocator no slot can be built in, and no
/// process is forked.
pub fn allocator_takes_slots() {
    TAKES_SLOTS.store(true, Ordering::Relaxed);
}

/// The bytes a slot starts with: where the value built in it is.
const HEADER: usize = 64;

unsafe extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
    fn madvise(addr: *mut u8, len: usize, advice: i32) -> i32;
}

const PROT_READ_WRITE: i32 = 0x1 | 0x2;
const MAP_SHARED: i32 = 0x01;
#[cfg(target_os = "linux")]
const MAP_ANONYMOUS: i32 = 0x20;
#[cfg(target_os = "linux")]
const MAP_NORESERVE: i32 = 0x4000;
#[cfg(not(target_os = "linux"))]
const MAP_ANONYMOUS: i32 = 0x1000;
#[cfg(not(target_os = "linux"))]
const MAP_NORESERVE: i32 = 0x40;
/// Gives the pages of a range of shared memory back.
#[cfg(target_os = "linux")]
const MADV_REMOVE: i32 = 9;

/// An allocation from the slot that is on, or `None` with no slot on.
/// A slot that is full is marked so, and `None` is the answer.
#[inline]
pub fn alloc(layout: Layout) -> Option<*mut u8> {
    let next = NEXT.load(Ordering::Relaxed);
    if next == 0 {
        return None;
    }
    let start = next.checked_add(layout.align() - 1)? & !(layout.align() - 1);
    let end = start.checked_add(layout.size())?;
    if end > END.load(Ordering::Relaxed) {
        OVERFLOW.store(true, Ordering::Relaxed);
        return None;
    }
    NEXT.store(end.max(start + 1), Ordering::Relaxed);
    Some(start as *mut u8)
}

/// Whether the region holds this address: its free is nothing.
#[inline]
pub fn owns(ptr: *mut u8) -> bool {
    let base = BASE.load(Ordering::Relaxed);
    let at = ptr as usize;
    base != 0 && at >= base && at < base + SIZE.load(Ordering::Relaxed)
}

/// Whether a slot is on, so that a reallocation must not go to the
/// allocator underneath.
#[inline]
pub fn on() -> bool {
    NEXT.load(Ordering::Relaxed) != 0
}

/// Maps the region: `slots` slots of `slot` bytes each. False where it
/// could not be had.
pub(crate) fn map(slots: usize, slot: usize) -> bool {
    if !TAKES_SLOTS.load(Ordering::Relaxed) {
        return false;
    }
    if BASE.load(Ordering::Relaxed) != 0 {
        return SIZE.load(Ordering::Relaxed) >= slots * slot;
    }
    let len = slots * slot;
    // SAFETY: an anonymous mapping asks no file and no address; the call
    // reads only its arguments. A failure is the address `!0`, checked.
    let base = unsafe {
        mmap(
            std::ptr::null_mut(),
            len,
            PROT_READ_WRITE,
            MAP_SHARED | MAP_ANONYMOUS | MAP_NORESERVE,
            -1,
            0,
        )
    };
    if base as usize == usize::MAX || base.is_null() {
        return false;
    }
    SLOT.store(slot, Ordering::Relaxed);
    SIZE.store(len, Ordering::Relaxed);
    BASE.store(base as usize, Ordering::Relaxed);
    true
}

/// Turns slot `at` on, empty, in a forked process.
pub(crate) fn begin(at: usize) {
    let slot = SLOT.load(Ordering::Relaxed);
    let start = BASE.load(Ordering::Relaxed) + at * slot;
    OVERFLOW.store(false, Ordering::Relaxed);
    END.store(start + slot, Ordering::Relaxed);
    NEXT.store(start + HEADER, Ordering::Relaxed);
}

/// Turns the slot off; false when it filled up, and what was built in it
/// is then not whole.
pub(crate) fn end() -> bool {
    NEXT.store(0, Ordering::Relaxed);
    !OVERFLOW.load(Ordering::Relaxed)
}

/// Writes in the header of slot `at` where the value built in it is.
pub(crate) fn publish<T>(at: usize, value: *const T) {
    let header = header(at);
    header.store(value as usize, Ordering::Release);
}

/// The value slot `at` holds, as its process left it, once it has ended.
///
/// # Safety
///
/// The process that had the slot built a `T` there with [`publish`] and has
/// ended, and the slot was not given out again since: the value is whole,
/// at the address the header gives, and nothing writes it any more.
unsafe fn read<'a, T>(at: usize) -> Option<&'a T> {
    let found = header(at).load(Ordering::Acquire);
    if found == 0 {
        return None;
    }
    // SAFETY: the caller says a `T` was built at this address in a slot
    // that is still mapped and is no longer written.
    Some(unsafe { &*(found as *const T) })
}

/// A copy of the value slot `at` holds, in this process's heap, and the
/// slot emptied for its next process. It is called once the process that
/// had the slot has ended, and only for the type that process built there:
/// the one place that reads a slot (`crate::parallel`) asks it so.
pub(crate) fn take_built<T: Clone>(at: usize) -> Option<T> {
    // SAFETY: the only caller waits for the process that had the slot, and
    // that process built a `T` there with `publish` or left the header at
    // zero; the slot is given out again only after it is cleared below.
    let found = unsafe { read::<T>(at) }.cloned();
    clear(at);
    found
}

/// Empties slot `at` for its next process: the header says nothing is
/// built there, and the pages are given back.
fn clear(at: usize) {
    header(at).store(0, Ordering::Release);
    #[cfg(target_os = "linux")]
    {
        let slot = SLOT.load(Ordering::Relaxed);
        let start = BASE.load(Ordering::Relaxed) + at * slot;
        // SAFETY: the range is one slot of the region this module mapped,
        // page aligned since the region and the slot size are, and nothing
        // in it is read again: its header was just cleared.
        let _ = unsafe { madvise(start as *mut u8, slot, MADV_REMOVE) };
    }
}

fn header(at: usize) -> &'static AtomicUsize {
    let slot = SLOT.load(Ordering::Relaxed);
    let start = BASE.load(Ordering::Relaxed) + at * slot;
    // SAFETY: the first word of a slot of the mapped region is aligned,
    // lives as long as the process, and is only ever read and written
    // through this atomic.
    unsafe { &*(start as *const AtomicUsize) }
}
