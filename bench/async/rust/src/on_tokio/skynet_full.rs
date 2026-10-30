//! skynet_full: one tree of fan-out 10 and depth 6; every node spawns its
//! 10 children, then awaits them; the 1,000,000 leaves return 0..999999.

use std::future::Future;

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;
use tokio::task::JoinHandle;

const LEAVES: u64 = 1_000_000;

// The `Send` bound is written out: an `async fn` that spawns itself cannot
// prove its own future `Send`.
#[allow(clippy::manual_async_fn)]
fn node(num: u64, size: u64) -> impl Future<Output = u64> + Send + 'static {
    async move {
        if size == 1 {
            return num;
        }
        let step = size / 10;
        let kids: [JoinHandle<u64>; 10] =
            std::array::from_fn(|i| tokio::spawn(node(num + i as u64 * step, step)));
        let mut sum = 0;
        for h in kids {
            sum += h.await.unwrap();
        }
        sum
    }
}

pub fn main(rt: Runtime) {
    let sum = rt.block_on(async {
        if bench_sizes() {
            tokio_sizes(|| node(0, 1)).await;
        }
        tokio::spawn(node(0, LEAVES)).await.unwrap()
    });
    check(sum == LEAVES * (LEAVES - 1) / 2, "skynet: the sum is right");
}
