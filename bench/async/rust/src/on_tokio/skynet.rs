//! skynet: 100,000 nodes one after another, each awaited by one root task
//! under one `block_on`; a node spawns 10 leaves, leaf (r, i) returns
//! r*10+i, and awaits them in order.

use crate::Runtime;
use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::task::JoinHandle;

const NODES: u64 = 100_000;

async fn leaf(v: u64) -> u64 {
    v
}

async fn node(r: u64) -> u64 {
    let leaves: [JoinHandle<u64>; 10] =
        std::array::from_fn(|i| tokio::spawn(leaf(r * 10 + i as u64)));
    let mut sum = 0;
    for h in leaves {
        sum += h.await.unwrap();
    }
    sum
}

async fn tree() -> u64 {
    let mut sum = 0;
    for r in 0..NODES {
        sum += node(r).await;
    }
    sum
}

pub fn main(rt: Runtime) {
    if bench_sizes() {
        rt.block_on(tokio_sizes(|| leaf(0)));
    }
    let sum = rt.block_on(tree());
    let n = NODES * 10;
    check(sum == n * (n - 1) / 2, "skynet: the sum is right");
}
