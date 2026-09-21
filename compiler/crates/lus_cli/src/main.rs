//! The binary `lus`. It only calls `lus_cli::run`.

#![forbid(unsafe_code)]

use std::io::Write;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut out = std::io::stdout().lock();
    let mut err = std::io::stderr().lock();
    let status = lus_cli::run(&args, &mut out, &mut err);
    // `exit` runs no destructor, so the two streams are flushed by hand.
    let _ = out.flush();
    let _ = err.flush();
    std::process::exit(i32::from(status));
}
