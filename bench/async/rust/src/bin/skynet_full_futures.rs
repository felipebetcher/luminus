//! skynet_full: one tree of fan-out 10 and depth 6; every node spawns its
//! 10 children, then awaits them; the 1,000,000 leaves return 0..999999.

use bench_async::{bench_sizes, check, futures_sizes};
use futures::executor::{LocalPool, LocalSpawner};
use futures::future::RemoteHandle;
use futures::task::LocalSpawnExt;

const LEAVES: u64 = 1_000_000;

async fn node(sp: LocalSpawner, num: u64, size: u64) -> u64 {
    if size == 1 {
        return num;
    }
    let step = size / 10;
    let kids: [RemoteHandle<u64>; 10] = std::array::from_fn(|i| {
        sp.spawn_local_with_handle(node(sp.clone(), num + i as u64 * step, step))
            .unwrap()
    });
    let mut sum = 0;
    for h in kids {
        sum += h.await;
    }
    sum
}

fn main() {
    let mut pool = LocalPool::new();
    let spawner = pool.spawner();
    let sum = pool.run_until(async move {
        if bench_sizes() {
            futures_sizes(&spawner, || node(spawner.clone(), 0, 1)).await;
        }
        spawner
            .spawn_local_with_handle(node(spawner.clone(), 0, LEAVES))
            .unwrap()
            .await
    });
    check(sum == LEAVES * (LEAVES - 1) / 2, "skynet: the sum is right");
}
