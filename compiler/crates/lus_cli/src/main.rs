//! The binary `lus`. It only calls `lus_cli::run`.

use std::io::Write;

#[cfg(all(not(target_env = "msvc"), not(feature = "heap-profile")))]
#[global_allocator]
static ALLOCATOR: Allocator = Allocator;

/// jemalloc, and the slot of shared memory a forked process builds its
/// answer in while one is on (`lus_elab::shared`).
#[cfg(all(not(target_env = "msvc"), not(feature = "heap-profile")))]
struct Allocator;

// SAFETY: each method gives jemalloc what jemalloc gave, and keeps what the
// slot gave away from it: a free of an address of the shared region is
// nothing, and a reallocation that starts or ends there is a new allocation
// and a copy of the smaller of the two sizes.
#[cfg(all(not(target_env = "msvc"), not(feature = "heap-profile")))]
#[allow(unsafe_code)]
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

/// Under the feature `heap-profile`, every allocation goes through dhat,
/// which writes the heap at its peak to `dhat-heap.json` at the end.
#[cfg(feature = "heap-profile")]
#[global_allocator]
static ALLOCATOR: dhat::Alloc = dhat::Alloc;

/// jemalloc reads its options from this symbol before `main` runs. One
/// arena keeps the peak lower than the default of four per core, and the
/// run has two threads, so one arena costs it nothing.
// SAFETY: the symbol is the name jemalloc looks up (`_rjem_` is the prefix
// `tikv-jemallocator` builds it with); it holds a NUL-terminated string
// that is only read, so no other definition of it exists to clash with.
#[cfg(all(not(target_env = "msvc"), not(feature = "heap-profile")))]
#[allow(unsafe_code)]
#[unsafe(export_name = "_rjem_malloc_conf")]
pub static MALLOC_CONF: &[u8] = b"narenas:1\0";

fn main() {
    #[cfg(all(not(target_env = "msvc"), not(feature = "heap-profile")))]
    lus_elab::shared::allocator_takes_slots();
    #[cfg(feature = "heap-profile")]
    let profiler = dhat::Profiler::new_heap();
    let args: Vec<String> = std::env::args().skip(1).collect();
    // Neither stream is locked for the run: a panic of the compiler writes
    // its message to standard error from the thread of the work while this
    // one waits for it.
    let mut out = std::io::stdout();
    let mut err = std::io::stderr();
    let status = lus_cli::run(&args, &mut out, &mut err);
    // `exit` runs no destructor, so the two streams are flushed by hand.
    let _ = out.flush();
    let _ = err.flush();
    // `exit` runs no destructor, so the profile is written here.
    #[cfg(feature = "heap-profile")]
    drop(profiler);
    std::process::exit(i32::from(status));
}
