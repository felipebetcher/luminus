//! many_all: 1,000,000 tasks that yield once and return their index, all
//! spawned before any is joined.

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;

const N: u64 = 1_000_000;

async fn task(i: u64) -> u64 {
    tokio::task::yield_now().await;
    i
}

pub fn main(rt: Runtime) {
    let sum = rt.block_on(async {
        if bench_sizes() {
            tokio_sizes(|| task(0)).await;
        }
        let handles: Vec<_> = (0..N).map(|i| tokio::spawn(task(i))).collect();
        let mut sum = 0;
        for h in handles {
            sum += h.await.unwrap();
        }
        sum
    });
    check(sum == N * (N - 1) / 2, "many: the sum is right");
}
