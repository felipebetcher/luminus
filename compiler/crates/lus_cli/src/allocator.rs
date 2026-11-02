//! The allocator of `lus`: jemalloc, and the slot of shared memory a forked
//! process builds its answer in while one is on (`lus_elab::shared`).
#![allow(unsafe_code)]

/// jemalloc, and the slot of shared memory while one is on.
pub(crate) struct Allocator;

// SAFETY: each method gives jemalloc what jemalloc gave, and keeps what the
// slot gave away from it: a free of an address of the shared region is
// nothing, and a reallocation that starts or ends there is a new allocation
// and a copy of the smaller of the two sizes.
unsafe impl std::alloc::GlobalAlloc for Allocator {
    unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
        if let Some(ptr) = lus_elab::shared::alloc(layout) {
            return ptr;
        }
        // SAFETY: the caller's layout, as `GlobalAlloc::alloc` asks.
        unsafe { tikv_jemallocator::Jemalloc.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
        if let Some(ptr) = lus_elab::shared::alloc(layout) {
            // SAFETY: the slot gave `layout.size()` bytes at `ptr`, which
            // a slot used again may hold old bytes in.
            unsafe { std::ptr::write_bytes(ptr, 0, layout.size()) };
            return ptr;
        }
        // SAFETY: the caller's layout, as `GlobalAlloc::alloc_zeroed` asks.
        unsafe { tikv_jemallocator::Jemalloc.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: std::alloc::Layout) {
        if lus_elab::shared::owns(ptr) {
            return;
        }
        // SAFETY: jemalloc gave `ptr` with this layout.
        unsafe { tikv_jemallocator::Jemalloc.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: std::alloc::Layout, new_size: usize) -> *mut u8 {
        if !lus_elab::shared::on() && !lus_elab::shared::owns(ptr) {
            // SAFETY: jemalloc gave `ptr` with this layout, and the caller
            // asks a size that is not zero.
            return unsafe { tikv_jemallocator::Jemalloc.realloc(ptr, layout, new_size) };
        }
        // SAFETY: the caller's alignment with a size that is not zero is a
        // layout, as `GlobalAlloc::realloc` promises.
        let wanted =
            unsafe { std::alloc::Layout::from_size_align_unchecked(new_size, layout.align()) };
        // SAFETY: a layout of a size that is not zero.
        let made = unsafe { self.alloc(wanted) };
        if !made.is_null() {
            // SAFETY: both blocks hold at least the smaller size, and a new
            // block never overlaps a live one.
            unsafe { std::ptr::copy_nonoverlapping(ptr, made, layout.size().min(new_size)) };
            // SAFETY: `ptr` was given with `layout` and is not used again.
            unsafe { self.dealloc(ptr, layout) };
        }
        made
    }
}
