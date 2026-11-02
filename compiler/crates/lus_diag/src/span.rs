//! Where something is: a file, a range of bytes in it, and the two together.

use std::ops::Range;

/// The index of a file in the source map.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FileId(u32);

impl FileId {
    /// The id of the file that sits at `index` in the source map.
    pub fn new(index: u32) -> Self {
        FileId(index)
    }

    /// The index of the file in the source map.
    pub fn index(self) -> u32 {
        self.0
    }
}

/// A range of bytes in one file. `end` is the first byte after the range.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Span {
    /// The first byte of the range.
    pub start: u32,
    /// The first byte after the range.
    pub end: u32,
}

impl Span {
    /// The span from `start` to `end`.
    pub fn new(start: u32, end: u32) -> Self {
        Span { start, end }
    }

    /// The empty span at `offset`, which points between two bytes.
    pub fn empty(offset: u32) -> Self {
        Span::new(offset, offset)
    }

    /// The number of bytes the span covers.
    pub fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    /// True when the span covers no byte.
    pub fn is_empty(self) -> bool {
        self.end <= self.start
    }

    /// The smallest span that covers both, used to give a node the span of all
    /// of it.
    pub fn join(self, other: Span) -> Self {
        Span::new(self.start.min(other.start), self.end.max(other.end))
    }

    /// The span as an index into the text of its file, so that a caller writes
    /// `&text[span.range()]`.
    pub fn range(self) -> Range<usize> {
        self.start as usize..self.end.max(self.start) as usize
    }
}

/// A span with the file it belongs to.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Loc {
    /// The file the span is in.
    pub file: FileId,
    /// The range of bytes in that file.
    pub span: Span,
}

impl Loc {
    /// The location of `span` in `file`.
    pub fn new(file: FileId, span: Span) -> Self {
        Loc { file, span }
    }
}

lus_image::image_tuple!(FileId(0: file));
lus_image::image_struct!(Span { start, end });
lus_image::image_struct!(Loc { file, span });

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_span_measures_its_bytes() {
        let span = Span::new(3, 8);
        assert_eq!(span.len(), 5);
        assert!(!span.is_empty());
        assert_eq!(span.range(), 3..8);
    }

    #[test]
    fn join_covers_both_spans() {
        assert_eq!(Span::new(2, 4).join(Span::new(9, 12)), Span::new(2, 12));
        assert_eq!(Span::new(9, 12).join(Span::new(2, 4)), Span::new(2, 12));
        assert_eq!(Span::new(2, 12).join(Span::new(4, 6)), Span::new(2, 12));
    }
}
