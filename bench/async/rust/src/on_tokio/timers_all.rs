//! timers_all: 100,000 tasks, all sleeping at once; task i sleeps until
//! t0 + i*10us, then returns 1.

use std::time::Duration;

use bench_async::{bench_sizes, check, tokio_sizes};
use tokio::runtime::Runtime;
use tokio::time::Instant;

const N: u64 = 100_000;

async fn timer(deadline: Instant) -> u64 {
    tokio::time::sleep_until(deadline).await;
    1
}

pub fn main(rt: Runtime) {
    let fired = rt.block_on(async {
        if bench_sizes() {
            tokio_sizes(|| timer(Instant::now())).await;
        }
        let t0 = Instant::now();
        let handles: Vec<_> = (0..N)
            .map(|i| tokio::spawn(timer(t0 + Duration::from_micros(i * 10))))
            .collect();
        let mut fired = 0;
        for h in handles {
            fired += h.await.unwrap();
        }
        fired
    });
    check(fired == N, "timers: 100000 fired");
}
