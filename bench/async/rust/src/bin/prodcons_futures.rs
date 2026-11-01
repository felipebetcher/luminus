//! prodcons: a spawned producer sends 0..999999 over an mpsc channel; the
//! root task consumes and sums.

use bench_async::{bench_sizes, check, futures_sizes};
use futures::channel::mpsc;
use futures::executor::LocalPool;
use futures::task::LocalSpawnExt;
use futures::{SinkExt, StreamExt};

const N: u64 = 1_000_000;

async fn producer(mut tx: mpsc::Sender<u64>, n: u64) {
    for v in 0..n {
        tx.send(v).await.unwrap();
    }
}

fn main() {
    let mut pool = LocalPool::new();
    let spawner = pool.spawner();
    let sum = pool.run_until(async move {
        if bench_sizes() {
            futures_sizes(&spawner, || producer(mpsc::channel(64).0, 0)).await;
        }
        // channel(64) holds 64 plus one slot per sender: 65 here.
        let (tx, mut rx) = mpsc::channel(64);
        let h = spawner.spawn_local_with_handle(producer(tx, N)).unwrap();
        let mut sum = 0;
        while let Some(v) = rx.next().await {
            sum += v;
        }
        h.await;
        sum
    });
    check(sum == N * (N - 1) / 2, "prodcons: the sum is right");
}
