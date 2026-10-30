use tokio::runtime::Runtime;

#[path = "../on_tokio/pingpong_long.rs"]
mod prog;

fn main() {
    prog::main(bench_async::tokio_mt());
}
