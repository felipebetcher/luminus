//! pingpong: 100,000 rounds one after another, each awaited by one root
//! task under one `block_on`; a round spawns a partner holding a oneshot
//! receiver, sends on it, then joins the partner, which returns 1.

use crate::Runtime;
use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::sync::oneshot;

const ROUNDS: u64 = 100_000;

async fn partner(ping: oneshot::Receiver<()>) -> u64 {
    ping.await.unwrap();
    1
}

async fn round() -> u64 {
    let (tx, rx) = oneshot::channel();
    let h = tokio::spawn(partner(rx));
    tx.send(()).unwrap();
    h.await.unwrap()
}

async fn play() -> u64 {
    let mut rounds = 0;
    for _ in 0..ROUNDS {
        rounds += round().await;
    }
    rounds
}

pub fn main(rt: Runtime) {
    if bench_sizes() {
        rt.block_on(tokio_sizes(|| {
            let (tx, rx) = oneshot::channel();
            tx.send(()).unwrap();
            partner(rx)
        }));
    }
    let rounds = rt.block_on(play());
    check(rounds == ROUNDS, "pingpong: 100000 rounds");
}
