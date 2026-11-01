//! skynet: 100,000 nodes one after another, each awaited by one root task
//! under one `run_until`; a node spawns 10 leaves, leaf (r, i) returns
//! r*10+i, and awaits them in order.

use bench_async::{bench_sizes, check, futures_sizes};
use futures::executor::{LocalPool, LocalSpawner};
use futures::future::RemoteHandle;
use futures::task::LocalSpawnExt;

const NODES: u64 = 100_000;

async fn leaf(v: u64) -> u64 {
    v
}

async fn node(sp: LocalSpawner, r: u64) -> u64 {
    let leaves: [RemoteHandle<u64>; 10] =
        std::array::from_fn(|i| sp.spawn_local_with_handle(leaf(r * 10 + i as u64)).unwrap());
    let mut sum = 0;
    for h in leaves {
        sum += h.await;
    }
    sum
}

async fn tree(sp: LocalSpawner) -> u64 {
    let mut sum = 0;
    for r in 0..NODES {
        sum += node(sp.clone(), r).await;
    }
    sum
}

fn main() {
    let mut pool = LocalPool::new();
    let spawner = pool.spawner();
    if bench_sizes() {
        pool.run_until(futures_sizes(&spawner, || leaf(0)));
    }
    let sum = pool.run_until(tree(spawner));
    let n = NODES * 10;
    check(sum == n * (n - 1) / 2, "skynet: the sum is right");
}
