//! The binary `lus`. It only calls `lus_cli::run`.

use std::io::Write;

#[cfg(all(not(target_env = "msvc"), not(feature = "heap-profile")))]
#[global_allocator]
static ALLOCATOR: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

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
    #[cfg(feature = "heap-profile")]
    let profiler = dhat::Profiler::new_heap();
    let args: Vec<String> = std::env::args().skip(1).collect();
    // Neither stream is locked for the run: a panic of the compiler writes
    // its message to standard error from the thread of the work while this
    // one waits for it.
    let mut out = std::io::stdout();
    let mut err = std::io::stderr();
    // The executable checks with the cache the environment asks for.
    let settings = lus_cli::Settings {
        cache: true,
        ..lus_cli::Settings::from_env()
    };
    let status = lus_cli::run_with(&args, settings, &mut out, &mut err);
    // `exit` runs no destructor, so the two streams are flushed by hand.
    let _ = out.flush();
    let _ = err.flush();
    // `exit` runs no destructor, so the profile is written here.
    #[cfg(feature = "heap-profile")]
    drop(profiler);
    std::process::exit(i32::from(status));
}
