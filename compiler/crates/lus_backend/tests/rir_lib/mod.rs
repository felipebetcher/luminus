//! A program of the runtime IR read from its text form, as the tests of
//! this crate take it.

#![allow(dead_code)]

use lus_backend::rir::Program;
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::verify::verify;

/// Reads the program `name`, or the test fails with what does not read.
pub fn read(name: &str, text: &str) -> Program {
    match parse_program(text) {
        Ok(program) => program,
        Err(errors) => {
            let lines: Vec<String> = errors.iter().map(ToString::to_string).collect();
            panic!("{name} does not read:\n{}", lines.join("\n"));
        }
    }
}

/// Reads the program `name` and checks that the verifier takes it: the
/// emitter and the interpreter are only promised a program the verifier
/// accepted.
pub fn checked(name: &str, text: &str) -> Program {
    let program = read(name, text);
    if let Err(found) = verify(&program) {
        let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
        panic!("{name} does not verify:\n{}", lines.join("\n"));
    }
    program
}
