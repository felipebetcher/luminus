//! The source map: the files of a run, their text, and positions in them.

use crate::span::FileId;

/// A place in a file, ready to print. Lines and columns start at 1, a column
/// counts bytes, and `offset` counts bytes from 0.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Position {
    /// The 1-based line.
    pub line: u32,
    /// The 1-based column, in bytes.
    pub column: u32,
    /// The byte offset from the start of the file.
    pub offset: u32,
}

/// One file of a run: the path as the caller gave it, its text, and the byte
/// offset where each line starts.
struct SourceFile {
    path: String,
    text: String,
    line_starts: Vec<u32>,
}

/// Every file of a run, in the order they were added. A `FileId` is an index
/// into it.
#[derive(Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    /// An empty source map.
    pub fn new() -> Self {
        SourceMap::default()
    }

    /// Adds a file and returns its id. The path is stored as it is given, and
    /// the text must be at most `u32::MAX` bytes; the command checks that.
    pub fn add(&mut self, path: String, text: String) -> FileId {
        let line_starts = line_starts(&text);
        let index = as_offset(self.files.len());
        self.files.push(SourceFile {
            path,
            text,
            line_starts,
        });
        FileId::new(index)
    }

    /// The number of files in the map.
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// True when no file was added.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// The path of a file, as it was given. An id from another source map gives
    /// the empty string rather than a panic.
    pub fn path(&self, file: FileId) -> &str {
        match self.get(file) {
            Some(found) => &found.path,
            None => "",
        }
    }

    /// The text of a file. An id from another source map gives the empty string
    /// rather than a panic.
    pub fn text(&self, file: FileId) -> &str {
        match self.get(file) {
            Some(found) => &found.text,
            None => "",
        }
    }

    /// The line, column and offset of a byte offset. An offset past the end of
    /// the text gives the position of the end.
    pub fn position(&self, file: FileId, offset: u32) -> Position {
        let Some(found) = self.get(file) else {
            return Position {
                line: 1,
                column: 1,
                offset: 0,
            };
        };
        let offset = offset.min(as_offset(found.text.len()));
        // The last line that starts at or before the offset holds it.
        let line = as_offset(found.line_starts.partition_point(|start| *start <= offset)).max(1);
        let start = found
            .line_starts
            .get(line as usize - 1)
            .copied()
            .unwrap_or(0);
        Position {
            line,
            column: offset.saturating_sub(start) + 1,
            offset,
        }
    }

    /// The text of a 1-based line, without its line end. A line that the file
    /// does not have gives the empty string.
    pub fn line_text(&self, file: FileId, line: u32) -> &str {
        let Some(found) = self.get(file) else {
            return "";
        };
        let Some(index) = (line as usize).checked_sub(1) else {
            return "";
        };
        let Some(start) = found.line_starts.get(index).copied() else {
            return "";
        };
        let end = found
            .line_starts
            .get(index + 1)
            .copied()
            .unwrap_or_else(|| as_offset(found.text.len()));
        let text = found.text.get(start as usize..end as usize).unwrap_or("");
        // A `\r` before the `\n` belongs to the line end.
        text.strip_suffix('\n')
            .map_or(text, |cut| cut.strip_suffix('\r').unwrap_or(cut))
    }

    fn get(&self, file: FileId) -> Option<&SourceFile> {
        self.files.get(file.index() as usize)
    }
}

/// The byte offset where each line starts. The first line starts at 0, and a
/// line starts after every `\n`.
fn line_starts(text: &str) -> Vec<u32> {
    let mut starts = vec![0];
    for (index, byte) in text.bytes().enumerate() {
        if byte == b'\n' {
            starts.push(as_offset(index + 1));
        }
    }
    starts
}

/// A length as a byte offset. A file larger than `u32::MAX` is refused before
/// it reaches the source map, so the clamp is never seen.
fn as_offset(value: usize) -> u32 {
    u32::try_from(value).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn one(text: &str) -> (SourceMap, FileId) {
        let mut map = SourceMap::new();
        let file = map.add("a.lus".to_string(), text.to_string());
        (map, file)
    }

    #[test]
    fn a_file_keeps_its_path_and_text() {
        let (map, file) = one("let x = 1;\n");
        assert_eq!(map.path(file), "a.lus");
        assert_eq!(map.text(file), "let x = 1;\n");
        assert_eq!(map.len(), 1);
        assert!(!map.is_empty());
    }

    #[test]
    fn an_empty_map_has_no_file() {
        let map = SourceMap::new();
        assert!(map.is_empty());
        assert_eq!(map.len(), 0);
    }

    #[test]
    fn files_get_the_ids_they_were_added_with() {
        let mut map = SourceMap::new();
        let first = map.add("one.lus".to_string(), String::new());
        let second = map.add("two.lus".to_string(), String::new());
        assert_eq!(first.index(), 0);
        assert_eq!(second.index(), 1);
        assert_eq!(map.path(second), "two.lus");
    }

    #[test]
    fn an_unknown_file_gives_empty_answers() {
        let (map, _) = one("x\n");
        let other = FileId::new(9);
        assert_eq!(map.path(other), "");
        assert_eq!(map.text(other), "");
        assert_eq!(map.line_text(other, 1), "");
        assert_eq!(
            map.position(other, 3),
            Position {
                line: 1,
                column: 1,
                offset: 0
            }
        );
    }

    #[test]
    fn the_start_of_the_text_is_line_one_column_one() {
        let (map, file) = one("ab\ncd\n");
        assert_eq!(
            map.position(file, 0),
            Position {
                line: 1,
                column: 1,
                offset: 0
            }
        );
    }

    #[test]
    fn a_position_in_the_middle_of_a_line_counts_bytes() {
        let (map, file) = one("ab\ncd\n");
        assert_eq!(
            map.position(file, 4),
            Position {
                line: 2,
                column: 2,
                offset: 4
            }
        );
    }

    #[test]
    fn the_line_end_belongs_to_the_line_it_ends() {
        let (map, file) = one("ab\ncd\n");
        // Offset 2 is the `\n` of line 1, so it is still on line 1.
        assert_eq!(
            map.position(file, 2),
            Position {
                line: 1,
                column: 3,
                offset: 2
            }
        );
        // Offset 3 is the first byte of line 2.
        assert_eq!(
            map.position(file, 3),
            Position {
                line: 2,
                column: 1,
                offset: 3
            }
        );
    }

    #[test]
    fn the_last_line_with_a_final_line_end() {
        let (map, file) = one("ab\ncd\n");
        // The text ends after the last `\n`, which opens an empty line 3.
        assert_eq!(
            map.position(file, 6),
            Position {
                line: 3,
                column: 1,
                offset: 6
            }
        );
        assert_eq!(map.line_text(file, 2), "cd");
        assert_eq!(map.line_text(file, 3), "");
    }

    #[test]
    fn the_last_line_without_a_final_line_end() {
        let (map, file) = one("ab\ncd");
        assert_eq!(
            map.position(file, 5),
            Position {
                line: 2,
                column: 3,
                offset: 5
            }
        );
        assert_eq!(map.line_text(file, 2), "cd");
        assert_eq!(map.line_text(file, 3), "");
    }

    #[test]
    fn an_offset_past_the_end_is_the_end() {
        let (map, file) = one("ab\ncd");
        assert_eq!(map.position(file, 99), map.position(file, 5));
    }

    #[test]
    fn a_carriage_return_belongs_to_the_line_end() {
        let (map, file) = one("ab\r\ncd\r\n");
        assert_eq!(map.line_text(file, 1), "ab");
        assert_eq!(map.line_text(file, 2), "cd");
        // The `\r` is a byte of line 1, so it is column 3.
        assert_eq!(
            map.position(file, 2),
            Position {
                line: 1,
                column: 3,
                offset: 2
            }
        );
        assert_eq!(
            map.position(file, 4),
            Position {
                line: 2,
                column: 1,
                offset: 4
            }
        );
    }

    #[test]
    fn a_carriage_return_alone_does_not_start_a_line() {
        let (map, file) = one("ab\rcd");
        assert_eq!(map.line_text(file, 1), "ab\rcd");
        assert_eq!(
            map.position(file, 4),
            Position {
                line: 1,
                column: 5,
                offset: 4
            }
        );
    }

    #[test]
    fn an_empty_text_has_one_empty_line() {
        let (map, file) = one("");
        assert_eq!(map.line_text(file, 1), "");
        assert_eq!(map.line_text(file, 2), "");
        assert_eq!(
            map.position(file, 0),
            Position {
                line: 1,
                column: 1,
                offset: 0
            }
        );
    }

    #[test]
    fn a_column_counts_bytes_not_characters() {
        let (map, file) = one("héllo\n");
        // `é` is two bytes, so `l` sits at column 4.
        assert_eq!(
            map.position(file, 3),
            Position {
                line: 1,
                column: 4,
                offset: 3
            }
        );
    }

    #[test]
    fn line_zero_has_no_text() {
        let (map, file) = one("ab\n");
        assert_eq!(map.line_text(file, 0), "");
    }
}
