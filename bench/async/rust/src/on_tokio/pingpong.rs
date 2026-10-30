//! pingpong: 100,000 rounds one after another, each the root task of its
//! own `block_on`; a round spawns a partner holding a oneshot receiver,
//! sends on it, then joins the partner, which returns 1.

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;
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

pub fn main(rt: Runtime) {
    if bench_sizes() {
        rt.block_on(tokio_sizes(|| {
            let (tx, rx) = oneshot::channel();
            tx.send(()).unwrap();
            partner(rx)
        }));
    }
    let mut rounds = 0;
    for _ in 0..ROUNDS {
        rounds += rt.block_on(round());
    }
    check(rounds == ROUNDS, "pingpong: 100000 rounds");
}
