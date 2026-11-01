//! many: 1,000,000 tasks that yield once and return their index, at most
//! 64 alive.

use bench_async::{bench_sizes, check, futures_sizes, yield_now};
use futures::executor::LocalPool;
use futures::task::LocalSpawnExt;
use std::collections::VecDeque;

const N: u64 = 1_000_000;
const WINDOW: usize = 64;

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
        // The window is a FIFO of handles, the oldest awaited first: fewer
        // instructions than a `FuturesUnordered`, which allocates a node of its own
        // for every task.
        let mut live = VecDeque::with_capacity(WINDOW);
        let mut sum = 0;
        for i in 0..N {
            if live.len() == WINDOW {
                sum += live.pop_front().unwrap().await;
            }
            live.push_back(spawner.spawn_local_with_handle(task(i)).unwrap());
        }
        for h in live {
            sum += h.await;
        }
        sum
    });
    check(sum == N * (N - 1) / 2, "many: the sum is right");
}
