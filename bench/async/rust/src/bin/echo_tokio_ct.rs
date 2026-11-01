#[path = "../on_tokio/echo.rs"]
mod prog;

fn main() {
    prog::main(bench_async::tokio_ct());
}
