//! yield_many: 64 tasks, each yields 10,000 times.

use bench_async::{bench_sizes, check, futures_sizes, yield_now};
use futures::executor::LocalPool;
use futures::future::RemoteHandle;
use futures::task::LocalSpawnExt;

const TASKS: usize = 64;
const YIELDS: u64 = 10_000;

async fn task(yields: u64) -> u64 {
    for _ in 0..yields {
        yield_now().await;
    }
    yields
}

fn main() {
    let mut pool = LocalPool::new();
    let spawner = pool.spawner();
    let sum = pool.run_until(async move {
        if bench_sizes() {
            futures_sizes(&spawner, || task(0)).await;
        }
        let tasks: [RemoteHandle<u64>; TASKS] =
            std::array::from_fn(|_| spawner.spawn_local_with_handle(task(YIELDS)).unwrap());
        let mut sum = 0;
        for h in tasks {
            sum += h.await;
        }
        sum
    });
    check(sum == TASKS as u64 * YIELDS, "yield_many: 640000 yields");
}
