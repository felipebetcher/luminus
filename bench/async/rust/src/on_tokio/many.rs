//! many: 1,000,000 tasks that yield once and return their index, at most
//! 64 alive.

use std::collections::VecDeque;

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;
use tokio::task::JoinHandle;

const N: u64 = 1_000_000;
const WINDOW: usize = 64;

async fn task(i: u64) -> u64 {
    tokio::task::yield_now().await;
    i
}

pub fn main(rt: Runtime) {
    let sum = rt.block_on(async {
        if bench_sizes() {
            tokio_sizes(|| task(0)).await;
        }
        // The window is a FIFO of handles, the oldest awaited first: fewer
        // instructions than a `JoinSet`, which allocates a node of its own
        // for every task.
        let mut live: VecDeque<JoinHandle<u64>> = VecDeque::with_capacity(WINDOW);
        let mut sum = 0;
        for i in 0..N {
            if live.len() == WINDOW {
                sum += live.pop_front().unwrap().await.unwrap();
            }
            live.push_back(tokio::spawn(task(i)));
        }
        for h in live {
            sum += h.await.unwrap();
        }
        sum
    });
    check(sum == N * (N - 1) / 2, "many: the sum is right");
}
