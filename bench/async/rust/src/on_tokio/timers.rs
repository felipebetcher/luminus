//! timers: 100,000 tasks, at most 64 alive; task i sleeps until
//! t0 + i*10us, then returns 1.

use std::collections::VecDeque;
use std::time::Duration;

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;
use tokio::task::JoinHandle;
use tokio::time::Instant;

const N: u64 = 100_000;
const WINDOW: usize = 64;

async fn timer(deadline: Instant) -> u64 {
    tokio::time::sleep_until(deadline).await;
    1
}

pub fn main(rt: Runtime) {
    let fired = rt.block_on(async {
        if bench_sizes() {
            tokio_sizes(|| timer(Instant::now())).await;
        }
        let t0 = Instant::now();
        // The window is a FIFO of handles, the oldest awaited first: fewer
        // instructions than a `JoinSet`, which allocates a node of its own
        // for every task.
        let mut live: VecDeque<JoinHandle<u64>> = VecDeque::with_capacity(WINDOW);
        let mut fired = 0;
        for i in 0..N {
            if live.len() == WINDOW {
                fired += live.pop_front().unwrap().await.unwrap();
            }
            live.push_back(tokio::spawn(timer(t0 + Duration::from_micros(i * 10))));
        }
        for h in live {
            fired += h.await.unwrap();
        }
        fired
    });
    check(fired == N, "timers: 100000 fired");
}
