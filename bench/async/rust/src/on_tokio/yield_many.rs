//! yield_many: 64 tasks, each yields 10,000 times.

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;
use tokio::task::JoinHandle;

const TASKS: usize = 64;
const YIELDS: u64 = 10_000;

async fn task(yields: u64) -> u64 {
    for _ in 0..yields {
        tokio::task::yield_now().await;
    }
    yields
}

pub fn main(rt: Runtime) {
    let sum = rt.block_on(async {
        if bench_sizes() {
            tokio_sizes(|| task(0)).await;
        }
        let tasks: [JoinHandle<u64>; TASKS] = std::array::from_fn(|_| tokio::spawn(task(YIELDS)));
        let mut sum = 0;
        for h in tasks {
            sum += h.await.unwrap();
        }
        sum
    });
    check(sum == TASKS as u64 * YIELDS, "yield_many: 640000 yields");
}
