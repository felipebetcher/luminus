//! What every benchmark binary shares: the runtimes, the check of the
//! result, the `BENCH_SIZES` report, and a yield for the futures executor.

// Without `cell-sizes` the counting allocator is not installed, and unused.
#![cfg_attr(not(feature = "cell-sizes"), allow(dead_code))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::future::Future;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::task::{Context, Poll};

use futures::executor::LocalSpawner;
use futures::task::LocalSpawnExt;

/// The current-thread tokio runtime.
pub fn tokio_ct() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap()
}

/// The multi-thread tokio runtime with 4 workers.
pub fn tokio_mt() -> tokio::runtime::Runtime {
    tokio::runtime::Builder::new_multi_thread()
        .worker_threads(4)
        .enable_all()
        .build()
        .unwrap()
}

/// Prints `line` if the result is right, else fails with exit status 1.
pub fn check(ok: bool, line: &str) {
    if ok {
        println!("{line}");
    } else {
        eprintln!("wrong result, expected: {line}");
        std::process::exit(1);
    }
}

pub fn bench_sizes() -> bool {
    std::env::var_os("BENCH_SIZES").is_some()
}

/// A future that wakes itself and returns `Pending` once, so the task goes
/// back through the executor's queue. futures has no `yield_now`.
pub struct YieldNow(bool);

pub fn yield_now() -> YieldNow {
    YieldNow(false)
}

impl Future for YieldNow {
    type Output = ();
    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            Poll::Ready(())
        } else {
            self.0 = true;
            cx.waker().wake_by_ref();
            Poll::Pending
        }
    }
}

// The system allocator, counting only while `COUNTING` is set. It is the
// global allocator only with the feature `cell-sizes`, so the builds that are
// measured use `System` itself.
struct Counting;

static COUNTING: AtomicBool = AtomicBool::new(false);
static ALLOCS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);

#[inline(always)]
fn note(size: usize) {
    if COUNTING.load(Relaxed) {
        ALLOCS.fetch_add(1, Relaxed);
        BYTES.fetch_add(size, Relaxed);
    }
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note(layout.size());
        System.alloc(layout)
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        note(layout.size());
        System.alloc_zeroed(layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        note(new_size);
        System.realloc(ptr, layout, new_size)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout)
    }
}

#[cfg(feature = "cell-sizes")]
#[global_allocator]
static GLOBAL: Counting = Counting;

pub fn count_start() {
    ALLOCS.store(0, Relaxed);
    BYTES.store(0, Relaxed);
    COUNTING.store(true, Relaxed);
}

/// Stops counting; returns (allocations, bytes) since `count_start`.
pub fn count_stop() -> (usize, usize) {
    COUNTING.store(false, Relaxed);
    (ALLOCS.load(Relaxed), BYTES.load(Relaxed))
}

/// `task_bytes` is the size of the future handed to spawn. The heap holds
/// more: tokio puts the future in a cell with a header (state, vtable,
/// queue links), the scheduler handle, the task id and a trailer (owned
/// list links, join waker), aligned to a cache line; futures boxes it in a
/// `Remote` next to a oneshot channel and an `Arc` node of its
/// `FuturesUnordered`. `task_cell_bytes` and `task_allocs` count every
/// allocation one spawn makes until the task is joined.
pub fn report(task_bytes: usize, allocs: usize, bytes: usize) {
    eprintln!("task_bytes {task_bytes}");
    if cfg!(feature = "cell-sizes") {
        eprintln!("task_cell_bytes {bytes}");
        eprintln!("task_allocs {allocs}");
    }
}

/// Tasks spawned and joined uncounted before the one that is measured, so
/// that queues have grown and every lock is set up. On macOS a std `Mutex`
/// allocates on first use, and tokio keeps its tasks in 4 (current thread)
/// or 16 (4 workers) lists, each with its own `Mutex`, picked by task id.
const WARM: usize = 64;

/// Spawns one task made by `make` on tokio, joins it, and reports its sizes.
pub async fn tokio_sizes<F, M>(mut make: M)
where
    M: FnMut() -> F,
    F: Future + Send + 'static,
    F::Output: Send + 'static,
{
    for _ in 0..WARM {
        let _ = tokio::spawn(make()).await;
    }
    let task = make();
    let size = std::mem::size_of_val(&task);
    count_start();
    let _ = tokio::spawn(task).await;
    let (allocs, bytes) = count_stop();
    report(size, allocs, bytes);
}

/// The same on a futures `LocalPool`, through `spawn_local_with_handle`.
pub async fn futures_sizes<F, M>(spawner: &LocalSpawner, mut make: M)
where
    M: FnMut() -> F,
    F: Future + 'static,
    F::Output: 'static,
{
    for _ in 0..WARM {
        spawner.spawn_local_with_handle(make()).unwrap().await;
    }
    let task = make();
    let size = std::mem::size_of_val(&task);
    count_start();
    spawner.spawn_local_with_handle(task).unwrap().await;
    let (allocs, bytes) = count_stop();
    report(size, allocs, bytes);
}
