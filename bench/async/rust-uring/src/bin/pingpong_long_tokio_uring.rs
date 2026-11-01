use tokio_uring::Runtime;

#[path = "../../../rust/src/on_tokio/pingpong_long.rs"]
mod prog;

fn main() {
    prog::main(Runtime::new(&tokio_uring::builder()).unwrap());
}
