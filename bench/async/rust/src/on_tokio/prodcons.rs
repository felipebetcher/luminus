//! prodcons: a spawned producer sends 0..999999 over an mpsc channel of
//! capacity 64; the root task consumes and sums.

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;
use tokio::sync::mpsc;

const N: u64 = 1_000_000;

async fn producer(tx: mpsc::Sender<u64>, n: u64) {
    for v in 0..n {
        tx.send(v).await.unwrap();
    }
}

pub fn main(rt: Runtime) {
    let sum = rt.block_on(async {
        if bench_sizes() {
            tokio_sizes(|| producer(mpsc::channel(64).0, 0)).await;
        }
        let (tx, mut rx) = mpsc::channel(64);
        let h = tokio::spawn(producer(tx, N));
        let mut sum = 0;
        while let Some(v) = rx.recv().await {
            sum += v;
        }
        h.await.unwrap();
        sum
    });
    check(sum == N * (N - 1) / 2, "prodcons: the sum is right");
}
