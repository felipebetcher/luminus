//! The small pieces of LLVM text the emitter builds on: the names it makes up
//! and the bytes of a string constant (M5.B5).

use std::fmt::Write as _;

/// A source of names for the values the emitter makes up inside one function.
/// They are `%t.N`, which no value of the RIR can be called.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Names {
    next: u32,
}

impl Names {
    /// A fresh source, for one function.
    pub fn new() -> Names {
        Names::default()
    }

    /// The next name. It is taken once and never again.
    pub fn take(&mut self) -> String {
        let name = format!("%t.{}", self.next);
        // A function never has four billion temporaries, so the stop below is
        // not reachable; it only keeps this total.
        self.next = self.next.saturating_add(1);
        name
    }
}

/// The bytes of a string constant as LLVM reads them, with the final 0. LLVM
/// reads what stands between the quotes as bytes, so everything that is not
/// plain printable ASCII is written `\XX`.
pub fn string_constant(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() + 4);
    for &byte in bytes {
        match byte {
            b'"' | b'\\' => {
                let _ = write!(out, "\\{byte:02X}");
            }
            0x20..=0x7e => out.push(char::from(byte)),
            _ => {
                let _ = write!(out, "\\{byte:02X}");
            }
        }
    }
    out.push_str("\\00");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_is_taken_once() {
        let mut names = Names::new();
        assert_eq!(names.take(), "%t.0");
        assert_eq!(names.take(), "%t.1");
        assert_eq!(names.take(), "%t.2");
    }

    #[test]
    fn plain_text_stands_as_it_is_and_the_final_zero_comes_after() {
        assert_eq!(string_constant(b"hello"), "hello\\00");
        assert_eq!(string_constant(b""), "\\00");
    }

    #[test]
    fn what_llvm_cannot_read_plainly_is_written_in_hexadecimal() {
        assert_eq!(string_constant(b"a\nb"), "a\\0Ab\\00");
        assert_eq!(string_constant(b"\"q\""), "\\22q\\22\\00");
        assert_eq!(string_constant(b"a\\b"), "a\\5Cb\\00");
        assert_eq!(string_constant(&[0xff, 0x00]), "\\FF\\00\\00");
    }
}
