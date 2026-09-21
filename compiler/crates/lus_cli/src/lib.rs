//! The `lus` command: it reads the arguments, runs the phases and prints the
//! diagnostics.

#![forbid(unsafe_code)]

use std::io::Write;

/// The four lines of the usage, printed on a wrong use.
const USAGE: &str = "\
lus check [--root DIR]... [--format text|json] PATH...
lus dump tokens FILE
lus dump ast FILE
lus --version";

/// Runs the command. It writes what the user asked for to `out`, the
/// diagnostics and the errors of the run to `err`, and returns the exit status.
///
/// Today every use is a wrong use: it prints the usage and returns 2. The
/// commands come in M0.5.
pub fn run(args: &[String], out: &mut dyn Write, err: &mut dyn Write) -> u8 {
    let _ = (args, out);
    usage(err)
}

/// Prints the usage and gives the exit status of a wrong use.
fn usage(err: &mut dyn Write) -> u8 {
    let _ = writeln!(err, "{USAGE}");
    2
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(args: &[&str]) -> (u8, String, String) {
        let args: Vec<String> = args.iter().map(|arg| (*arg).to_string()).collect();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let status = run(&args, &mut out, &mut err);
        let out = String::from_utf8(out).unwrap_or_default();
        let err = String::from_utf8(err).unwrap_or_default();
        (status, out, err)
    }

    #[test]
    fn no_argument_prints_the_usage_and_returns_two() {
        let (status, out, err) = call(&[]);
        assert_eq!(status, 2);
        assert!(out.is_empty(), "{out}");
        assert_eq!(err, format!("{USAGE}\n"));
    }

    #[test]
    fn the_usage_has_the_four_lines() {
        let (_, _, err) = call(&["check", "examples"]);
        let lines: Vec<&str> = err.lines().collect();
        assert_eq!(lines.len(), 4, "{err}");
        assert!(lines[0].starts_with("lus check "), "{err}");
        assert_eq!(lines[1], "lus dump tokens FILE");
        assert_eq!(lines[2], "lus dump ast FILE");
        assert_eq!(lines[3], "lus --version");
    }
}
