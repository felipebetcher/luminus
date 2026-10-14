//! The one rewriting of a text into a name the text form of the runtime IR
//! accepts: a letter or `_`, then letters, digits and `_`, and none of the
//! words that name a leaf type (`i64`, `ptr`, `code`, `int`).
//!
//! Functions, variants and structs are all named through it. It is
//! injective, so two different texts never give one name: `f.1`, the second
//! instance of `f`, is `f_d1`, and a global named `f_1` is `f__1`.
//!
//! **Why it is injective.** Each character is written as a code of its own:
//! an ASCII letter or digit as itself, `_` as `__`, `.` as `_d`, and any other
//! character as `_x`, its code point in lowercase hex, and `_`. A code that is
//! not one character starts with `_`, and the character after that `_` says
//! how long the code is. Two more codes stand for nothing: `_s` goes in front
//! of a text that would start with a digit or be empty, and `_k` after a text
//! that is one of the words of a leaf type. So the name can be read back one
//! code at a time, from the left, into the text it came from, and a function
//! that can be undone never sends two texts to one name.

use crate::rir::build::is_name;

/// The name of the text form for `text`, by the rewriting this module
/// describes. Different texts give different names.
pub fn rewrite(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    if text
        .chars()
        .next()
        .is_none_or(|first| first.is_ascii_digit())
    {
        out.push_str("_s");
    }
    for ch in text.chars() {
        match ch {
            'a'..='z' | 'A'..='Z' | '0'..='9' => out.push(ch),
            '_' => out.push_str("__"),
            '.' => out.push_str("_d"),
            other => {
                out.push_str("_x");
                out.push_str(&format!("{:x}", u32::from(other)));
                out.push('_');
            }
        }
    }
    // Only a text of letters and digits comes out as itself, so only such a
    // text can be one of the words of a leaf type.
    if !is_name(&out) {
        out.push_str("_k");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The rewriting read back, code by code: what shows it can be undone.
    fn read_back(name: &str) -> Option<String> {
        let mut out = String::new();
        let mut chars = name.chars();
        while let Some(ch) = chars.next() {
            if ch != '_' {
                out.push(ch);
                continue;
            }
            match chars.next()? {
                '_' => out.push('_'),
                'd' => out.push('.'),
                's' | 'k' => {}
                'x' => {
                    let mut hex = String::new();
                    loop {
                        match chars.next()? {
                            '_' => break,
                            digit => hex.push(digit),
                        }
                    }
                    out.push(char::from_u32(u32::from_str_radix(&hex, 16).ok()?)?);
                }
                _ => return None,
            }
        }
        Some(out)
    }

    #[test]
    fn a_plain_name_is_kept() {
        assert_eq!(rewrite("Option"), "Option");
        assert_eq!(rewrite("main"), "main");
        assert_eq!(rewrite("x1"), "x1");
    }

    #[test]
    fn a_dot_and_an_underscore_are_written_apart() {
        assert_eq!(rewrite("f.1"), "f_d1");
        assert_eq!(rewrite("f_1"), "f__1");
        assert_ne!(rewrite("f.1"), rewrite("f_1"));
        assert_eq!(rewrite("vec.new"), "vec_dnew");
        assert_eq!(rewrite("vec.new.3"), "vec_dnew_d3");
    }

    #[test]
    fn every_rewritten_text_is_a_name() {
        for text in [
            "", "_", ".", "1", "3d", "int", "ptr", "i64", "code", "é", "a b", "(1, 2)", "_s", "_k",
        ] {
            let name = rewrite(text);
            assert!(is_name(&name), "{text:?} gave {name:?}");
        }
        assert_eq!(rewrite(""), "_s");
        assert_eq!(rewrite("3d"), "_s3d");
        assert_eq!(rewrite("int"), "int_k");
        assert_eq!(rewrite("é"), "_xe9_");
    }

    #[test]
    fn a_name_reads_back_into_its_text() {
        let texts = [
            "", "_", "__", ".", "..", "._", "_.", "f.1", "f_1", "f_d1", "f__1", "1", "_s", "s",
            "int", "int_k", "i64", "a.b_c", "é", "x_xe9_", "ptr.", "(1, 2)",
        ];
        for text in texts {
            assert_eq!(read_back(&rewrite(text)).as_deref(), Some(text), "{text:?}");
        }
        let mut names: Vec<String> = texts.iter().map(|text| rewrite(text)).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), texts.len());
    }
}
