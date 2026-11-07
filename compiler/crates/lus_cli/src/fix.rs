//! `lus check --fix`: the edits that the errors of spelling carry, applied
//! to the files, and the run checked again until no edit is left
//! (`lang.md` 8).
//!
//! A fix is the edits of one error, applied together or not at all, each in
//! any file of the run. Two fixes that touch the same bytes are not both
//! applied in one round: the first is, and the run is checked again, which
//! gives the other again against the new text if it still holds. A fix
//! that two runs give is applied once. A file is written only where its
//! text on disk is the text the run read, so a module the compiler writes
//! itself, `std.target`, and a file changed meanwhile are left alone.
//!
//! A round whose check again brings an error that is no spelling, one that
//! carries no edit and that the round before did not have, is taken back:
//! the files it wrote get their texts back, and the fixes stop there, as
//! `cargo fix` backs its fixes out of a crate they break.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use lus_diag::codes::Code;
use lus_diag::diagnostic::{Diagnostic, Edit};
use lus_diag::source::SourceMap;
use lus_diag::span::Loc;

/// How many times at most the runs are checked again: an edit that undoes
/// another would otherwise go on for ever.
pub(crate) const MOST_ROUNDS: usize = 16;

/// One edit of a fix, at a file named by its path on disk.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct FileEdit {
    /// The file, as the system names it.
    path: PathBuf,
    /// The first byte replaced.
    start: usize,
    /// The first byte after the ones replaced.
    end: usize,
    /// What stands there instead.
    replacement: String,
}

/// The edits of one error, applied together or not at all.
pub(crate) type Fix = Vec<FileEdit>;

/// An error that carries no edit, as a round compares it with the round
/// before: its code, the file it stands in, and its message. Its place is
/// left out, since the edits of the round move it.
pub(crate) type Plain = (Code, Option<PathBuf>, String);

/// What a round needs of one run: its fixes, and the text of every file
/// it read, by path.
#[derive(Default, Clone)]
pub(crate) struct Gathered {
    /// The fixes of the errors, in the order of the errors.
    pub(crate) fixes: Vec<Fix>,
    /// The text each file had when the run read it.
    pub(crate) texts: BTreeMap<PathBuf, String>,
    /// Every file the run read, which says whether a round that wrote some
    /// files has to check it again.
    pub(crate) read: BTreeSet<PathBuf>,
    /// How many times each error with no edit stands in the run.
    pub(crate) plain: BTreeMap<Plain, usize>,
}

/// The fixes of the errors of one run. `only` keeps the fixes of those
/// codes alone.
pub(crate) fn gather(diags: &[Diagnostic], sources: &SourceMap, only: Option<&[Code]>) -> Gathered {
    let mut gathered = Gathered {
        read: sources
            .ids()
            .filter_map(|file| std::fs::canonicalize(sources.path(file)).ok())
            .collect(),
        ..Gathered::default()
    };
    let mut paths: BTreeMap<lus_diag::span::FileId, Option<PathBuf>> = BTreeMap::new();
    let mut on_disk = |loc: Loc, gathered: &mut Gathered| -> Option<PathBuf> {
        let found = paths
            .entry(loc.file)
            .or_insert_with(|| std::fs::canonicalize(sources.path(loc.file)).ok())
            .clone()?;
        gathered
            .texts
            .entry(found.clone())
            .or_insert_with(|| sources.text(loc.file).to_string());
        Some(found)
    };
    for diag in diags {
        if diag.edits.is_empty() {
            let path = on_disk(diag.loc, &mut gathered);
            *gathered
                .plain
                .entry((diag.code, path, diag.message.clone()))
                .or_insert(0) += 1;
            continue;
        }
        if only.is_some_and(|codes| !codes.contains(&diag.code)) {
            continue;
        }
        let fix: Option<Fix> = diag
            .edits
            .iter()
            .map(|edit: &Edit| {
                Some(FileEdit {
                    path: on_disk(edit.loc, &mut gathered)?,
                    start: edit.loc.span.start as usize,
                    end: edit.loc.span.end as usize,
                    replacement: edit.replacement.clone(),
                })
            })
            .collect();
        if let Some(fix) = fix {
            gathered.fixes.push(fix);
        }
    }
    gathered
}

/// What applying the fixes of a round did: for each file written, how many
/// edits it took.
pub(crate) type Applied = BTreeMap<PathBuf, usize>;

/// Applies the fixes in order, each whole or not at all, and writes the
/// files. A fix is left out when an edit of it touches bytes an applied
/// edit touches, or stands in a file whose text on disk is not the one the
/// runs read. An edit equal to one applied already counts once.
pub(crate) fn apply(fixes: &[Fix], texts: &BTreeMap<PathBuf, String>) -> Result<Applied, String> {
    let mut accepted: BTreeMap<PathBuf, Vec<&FileEdit>> = BTreeMap::new();
    let mut readable: BTreeMap<PathBuf, bool> = BTreeMap::new();
    for fix in fixes {
        let fits = fix.iter().all(|edit| {
            let same = *readable.entry(edit.path.clone()).or_insert_with(|| {
                texts.get(&edit.path).is_some_and(|text| {
                    std::fs::read_to_string(&edit.path).is_ok_and(|disk| disk == *text)
                })
            });
            let inside = texts.get(&edit.path).is_some_and(|text| {
                edit.start <= edit.end && text.get(edit.start..edit.end).is_some()
            });
            same && inside
                && accepted.get(&edit.path).is_none_or(|taken| {
                    taken
                        .iter()
                        .all(|other| *other == edit || !clash(other, edit))
                })
        });
        if !fits {
            continue;
        }
        for edit in fix {
            let taken = accepted.entry(edit.path.clone()).or_default();
            if !taken.contains(&edit) {
                taken.push(edit);
            }
        }
    }
    let mut applied = Applied::new();
    for (path, mut edits) in accepted {
        let Some(text) = texts.get(&path) else {
            continue;
        };
        // From the end of the file back, so that an edit leaves the bytes of
        // the ones still to come where they were; of two at one start, the
        // longer first, so that an insertion there stands before it.
        edits.sort_by_key(|edit| std::cmp::Reverse((edit.start, edit.end)));
        let mut made = text.clone();
        for edit in &edits {
            if made.get(edit.start..edit.end).is_none() {
                return Err(format!(
                    "{}: an edit falls inside a character",
                    path.display()
                ));
            }
            made.replace_range(edit.start..edit.end, &edit.replacement);
        }
        std::fs::write(&path, made).map_err(|error| format!("{}: {error}", path.display()))?;
        applied.insert(path, edits.len());
    }
    Ok(applied)
}

/// The errors with no edit that `after` has more of than `before`: what a
/// round of fixes broke.
pub(crate) fn brought<'a>(
    before: &BTreeMap<Plain, usize>,
    after: &'a BTreeMap<Plain, usize>,
) -> Vec<&'a Plain> {
    after
        .iter()
        .filter(|(plain, count)| before.get(*plain).is_none_or(|was| was < *count))
        .map(|(plain, _)| plain)
        .collect()
}

/// Writes back the texts the files had before a round wrote them.
pub(crate) fn take_back(texts: &BTreeMap<PathBuf, String>) -> Result<(), String> {
    for (path, text) in texts {
        std::fs::write(path, text).map_err(|error| format!("{}: {error}", path.display()))?;
    }
    Ok(())
}

/// Whether two edits of one file cannot both be made: their bytes overlap,
/// one inserts strictly inside the other, or both insert at one place.
fn clash(one: &FileEdit, other: &FileEdit) -> bool {
    let overlap = one.start < other.end && other.start < one.end;
    let inserts = |at: &FileEdit, around: &FileEdit| {
        at.start == at.end && around.start < at.start && at.start < around.end
    };
    let both_insert = one.start == one.end && other.start == other.end && one.start == other.start;
    overlap || inserts(one, other) || inserts(other, one) || both_insert
}

/// The codes of `--fix-only`, written `LUS2052,LUS2054`, or nothing where
/// one is no code.
pub(crate) fn codes_named(text: &str) -> Option<Vec<Code>> {
    text.split(',')
        .map(|one| {
            let digits = one.trim().strip_prefix("LUS")?;
            if digits.len() != 4 {
                return None;
            }
            digits.parse::<u16>().ok().map(Code)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn edit(start: usize, end: usize, replacement: &str) -> FileEdit {
        FileEdit {
            path: PathBuf::from("a.lus"),
            start,
            end,
            replacement: replacement.to_string(),
        }
    }

    #[test]
    fn two_edits_clash_where_their_bytes_meet() {
        assert!(clash(&edit(2, 5, ""), &edit(4, 8, "x")));
        assert!(clash(&edit(3, 3, "a"), &edit(3, 3, "b")));
        assert!(clash(&edit(4, 4, "a"), &edit(2, 6, "")));
        assert!(!clash(&edit(2, 4, ""), &edit(4, 6, "")));
        assert!(!clash(&edit(4, 4, "a"), &edit(4, 6, "")));
    }

    fn plain(code: u16, message: &str) -> Plain {
        (
            Code(code),
            Some(PathBuf::from("a.lus")),
            message.to_string(),
        )
    }

    #[test]
    fn a_round_brings_the_errors_with_no_edit_it_has_more_of() {
        let before = BTreeMap::from([(plain(2002, "cannot infer `n`"), 1)]);
        let same = before.clone();
        assert!(brought(&before, &same).is_empty());
        // One error fewer is no error brought.
        assert!(brought(&before, &BTreeMap::new()).is_empty());
        let twice = BTreeMap::from([(plain(2002, "cannot infer `n`"), 2)]);
        assert_eq!(
            brought(&before, &twice),
            vec![&plain(2002, "cannot infer `n`")]
        );
        let other = BTreeMap::from([(plain(2001, "type mismatch"), 1)]);
        assert_eq!(
            brought(&before, &other),
            vec![&plain(2001, "type mismatch")]
        );
    }

    #[test]
    fn a_round_taken_back_gives_each_file_its_text() {
        let dir = std::env::temp_dir().join(format!("lus_fix_take_back_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&dir);
        let path = dir.join("main.lus");
        let wrote = std::fs::write(&path, "after");
        assert!(wrote.is_ok(), "{wrote:?}");
        let texts = BTreeMap::from([(path.clone(), "before".to_string())]);
        assert_eq!(take_back(&texts), Ok(()));
        assert_eq!(
            std::fs::read_to_string(&path).ok().as_deref(),
            Some("before")
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn the_codes_of_fix_only_are_read_with_their_prefix() {
        assert_eq!(
            codes_named("LUS2052,LUS2054"),
            Some(vec![Code(2052), Code(2054)])
        );
        assert_eq!(codes_named("2052"), None);
        assert_eq!(codes_named("LUS20520"), None);
    }
}
