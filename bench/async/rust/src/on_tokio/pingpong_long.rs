//! pingpong_long: two long-lived tasks wake each other 100,000 times each
//! way through two `Notify`.

use std::sync::Arc;

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;
use tokio::sync::Notify;

const ROUNDS: u64 = 100_000;

async fn player(me: Arc<Notify>, other: Arc<Notify>, rounds: u64, serves: bool) -> u64 {
    for _ in 0..rounds {
        if serves {
            other.notify_one();
            me.notified().await;
        } else {
            me.notified().await;
            other.notify_one();
        }
    }
    rounds
}

pub fn main(rt: Runtime) {
    let rounds = rt.block_on(async {
        if bench_sizes() {
            tokio_sizes(|| player(Arc::new(Notify::new()), Arc::new(Notify::new()), 0, true)).await;
        }
        let a = Arc::new(Notify::new());
        let b = Arc::new(Notify::new());
        let ha = tokio::spawn(player(a.clone(), b.clone(), ROUNDS, true));
        let hb = tokio::spawn(player(b, a, ROUNDS, false));
        let ra = ha.await.unwrap();
        let rb = hb.await.unwrap();
        if ra == rb {
            ra
        } else {
            0
        }
    });
    check(rounds == ROUNDS, "pingpong: 100000 rounds");
}
