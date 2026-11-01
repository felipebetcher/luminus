use tokio::runtime::Runtime;

#[path = "../on_tokio/yield_many.rs"]
mod prog;

fn main() {
    prog::main(bench_async::tokio_ct());
}
