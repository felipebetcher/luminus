//! pingpong_long: two long-lived tasks wake each other 100,000 times each
//! way through two mpsc channels of one slot.

use bench_async::{bench_sizes, check, futures_sizes};
use futures::channel::mpsc;
use futures::executor::LocalPool;
use futures::task::LocalSpawnExt;
use futures::{SinkExt, StreamExt};

const ROUNDS: u64 = 100_000;

async fn player(
    mut me: mpsc::Receiver<()>,
    mut other: mpsc::Sender<()>,
    rounds: u64,
    serves: bool,
) -> u64 {
    for _ in 0..rounds {
        if serves {
            other.send(()).await.unwrap();
            me.next().await.unwrap();
        } else {
            me.next().await.unwrap();
            other.send(()).await.unwrap();
        }
    }
    rounds
}

fn main() {
    let mut pool = LocalPool::new();
    let spawner = pool.spawner();
    let rounds = pool.run_until(async move {
        if bench_sizes() {
            futures_sizes(&spawner, || {
                player(mpsc::channel(0).1, mpsc::channel(0).0, 0, true)
            })
            .await;
        }
        // channel(0): one slot, the one each sender is guaranteed.
        let (a_tx, a_rx) = mpsc::channel(0);
        let (b_tx, b_rx) = mpsc::channel(0);
        let ha = spawner
            .spawn_local_with_handle(player(a_rx, b_tx, ROUNDS, true))
            .unwrap();
        let hb = spawner
            .spawn_local_with_handle(player(b_rx, a_tx, ROUNDS, false))
            .unwrap();
        let ra = ha.await;
        let rb = hb.await;
        if ra == rb {
            ra
        } else {
            0
        }
    });
    check(rounds == ROUNDS, "pingpong: 100000 rounds");
}
