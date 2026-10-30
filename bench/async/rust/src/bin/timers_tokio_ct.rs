#[path = "../on_tokio/timers.rs"]
mod prog;

fn main() {
    prog::main(bench_async::tokio_ct());
}
