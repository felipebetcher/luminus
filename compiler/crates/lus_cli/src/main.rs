//! The binary `lus`. It only calls `lus_cli::run`.

#![forbid(unsafe_code)]

use std::io::Write;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // Neither stream is locked for the run: a panic of the compiler writes
    // its message to standard error from the thread of the work while this
    // one waits for it.
    let mut out = std::io::stdout();
    let mut err = std::io::stderr();
    let status = lus_cli::run(&args, &mut out, &mut err);
    // `exit` runs no destructor, so the two streams are flushed by hand.
    let _ = out.flush();
    let _ = err.flush();
    std::process::exit(i32::from(status));
}
