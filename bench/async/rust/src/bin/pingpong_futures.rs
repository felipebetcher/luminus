//! pingpong: 100,000 rounds one after another, each awaited by one root
//! task under one `run_until`; a round spawns a partner holding a oneshot
//! receiver, sends on it, then joins the partner, which returns 1.

use bench_async::{bench_sizes, check, futures_sizes};
use futures::channel::oneshot;
use futures::executor::{LocalPool, LocalSpawner};
use futures::task::LocalSpawnExt;

const ROUNDS: u64 = 100_000;

async fn partner(ping: oneshot::Receiver<()>) -> u64 {
    ping.await.unwrap();
    1
}

async fn round(sp: LocalSpawner) -> u64 {
    let (tx, rx) = oneshot::channel();
    let h = sp.spawn_local_with_handle(partner(rx)).unwrap();
    tx.send(()).unwrap();
    h.await
}

async fn play(sp: LocalSpawner) -> u64 {
    let mut rounds = 0;
    for _ in 0..ROUNDS {
        rounds += round(sp.clone()).await;
    }
    rounds
}

fn main() {
    let mut pool = LocalPool::new();
    let spawner = pool.spawner();
    if bench_sizes() {
        pool.run_until(futures_sizes(&spawner, || {
            let (tx, rx) = oneshot::channel();
            tx.send(()).unwrap();
            partner(rx)
        }));
    }
    let rounds = pool.run_until(play(spawner));
    check(rounds == ROUNDS, "pingpong: 100000 rounds");
}
