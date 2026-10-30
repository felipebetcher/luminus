//! many_all: 1,000,000 tasks that yield once and return their index, all
//! spawned before any is joined.

use bench_async::{bench_sizes, check, futures_sizes, yield_now};
use futures::executor::LocalPool;
use futures::task::LocalSpawnExt;

const N: u64 = 1_000_000;

async fn task(i: u64) -> u64 {
    yield_now().await;
    i
}

fn main() {
    let mut pool = LocalPool::new();
    let spawner = pool.spawner();
    let sum = pool.run_until(async move {
        if bench_sizes() {
            futures_sizes(&spawner, || task(0)).await;
        }
        let handles: Vec<_> = (0..N)
            .map(|i| spawner.spawn_local_with_handle(task(i)).unwrap())
            .collect();
        let mut sum = 0;
        for h in handles {
            sum += h.await;
        }
        sum
    });
    check(sum == N * (N - 1) / 2, "many: the sum is right");
}
