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
//! `--positional` reads every call the runs made through a binder declared
//! `= _`: a binder that every call writes gains nothing from `= _`, so once
//! no error has a fix left, the `= _` comes off its declaration and every
//! call that writes it is written again to fit (`lang.md` 2.3).

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use lus_diag::codes::Code;
use lus_diag::diagnostic::{Diagnostic, Edit};
use lus_diag::source::SourceMap;
use lus_diag::span::Loc;
use lus_elab::edits::ImplicitCall;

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

/// What a round needs of one run: its fixes, its calls through a binder
/// declared `= _`, and the text of every file it read, by path.
#[derive(Default)]
pub(crate) struct Gathered {
    /// The fixes of the errors, in the order of the errors.
    pub(crate) fixes: Vec<Fix>,
    /// The calls through a binder declared `= _`, with their edits.
    pub(crate) calls: Vec<Call>,
    /// The text each file had when the run read it.
    pub(crate) texts: BTreeMap<PathBuf, String>,
    /// Every file the run read, which says whether a round that wrote some
    /// files has to check it again.
    pub(crate) read: BTreeSet<PathBuf>,
}

/// A call through a binder declared `= _`, at paths on disk.
pub(crate) struct Call {
    /// The binder: its file and the offset of its name.
    binder: (PathBuf, usize),
    /// The call: its file and offset.
    call: (PathBuf, usize),
    /// Whether the call writes the binder.
    written: bool,
    /// The edit that takes `= _` off the declaration.
    declaration: Option<FileEdit>,
    /// The entries of the call written again, where they change.
    entries: Option<FileEdit>,
}

/// The fixes of the errors of one run, and its calls through a binder
/// declared `= _`. `only` keeps the fixes of those codes alone.
pub(crate) fn gather(
    diags: &[Diagnostic],
    calls: &[ImplicitCall],
    sources: &SourceMap,
    only: Option<&[Code]>,
) -> Gathered {
    let mut gathered = Gathered {
        read: sources
            .files()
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
    let mut file_edit = |edit: &Edit, gathered: &mut Gathered| -> Option<FileEdit> {
        Some(FileEdit {
            path: on_disk(edit.loc, gathered)?,
            start: edit.loc.span.start as usize,
            end: edit.loc.span.end as usize,
            replacement: edit.replacement.clone(),
        })
    };
    for diag in diags {
        if diag.edits.is_empty() || only.is_some_and(|codes| !codes.contains(&diag.code)) {
            continue;
        }
        let fix: Option<Fix> = diag
            .edits
            .iter()
            .map(|edit| file_edit(edit, &mut gathered))
            .collect();
        if let Some(fix) = fix {
            gathered.fixes.push(fix);
        }
    }
    for call in calls {
        let (Some(binder), Some(at)) = (
            file_edit(
                &Edit {
                    loc: call.binder,
                    replacement: String::new(),
                },
                &mut gathered,
            ),
            file_edit(
                &Edit {
                    loc: call.call,
                    replacement: String::new(),
                },
                &mut gathered,
            ),
        ) else {
            continue;
        };
        let declaration = file_edit(&call.declaration, &mut gathered);
        let entries = call
            .entries
            .as_ref()
            .and_then(|edit| file_edit(edit, &mut gathered));
        gathered.calls.push(Call {
            binder: (binder.path, binder.start),
            call: (at.path, at.start),
            written: call.written,
            declaration,
            entries,
        });
    }
    gathered
}

/// The fixes that make written each binder declared `= _` that every call
/// of the runs writes, one fix for each binder: the declaration loses its
/// `= _`, and each call that writes it is written again. A binder that no
/// call reaches, or that a call leaves out, keeps it.
pub(crate) fn positional(calls: &[&Call]) -> Vec<Fix> {
    let mut by_binder: BTreeMap<(PathBuf, usize), Vec<&Call>> = BTreeMap::new();
    for call in calls {
        by_binder.entry(call.binder.clone()).or_default().push(call);
    }
    let mut fixes = Vec::new();
    for (_, calls) in by_binder {
        if calls.is_empty() || calls.iter().any(|call| !call.written) {
            continue;
        }
        let Some(declaration) = calls.iter().find_map(|call| call.declaration.clone()) else {
            continue;
        };
        let mut fix = vec![declaration];
        let mut seen = BTreeSet::new();
        for call in &calls {
            if !seen.insert(call.call.clone()) {
                continue;
            }
            if let Some(entries) = &call.entries
                && !fix.contains(entries)
            {
                fix.push(entries.clone());
            }
        }
        fixes.push(fix);
    }
    fixes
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

    #[test]
    fn the_codes_of_fix_only_are_read_with_their_prefix() {
        assert_eq!(
            codes_named("LUS2052,LUS2054"),
            Some(vec![Code(2052), Code(2054)])
        );
        assert_eq!(codes_named("2052"), None);
        assert_eq!(codes_named("LUS20520"), None);
    }

    #[test]
    fn a_binder_one_call_leaves_out_keeps_its_found_default() {
        let call = |written, at| Call {
            binder: (PathBuf::from("a.lus"), 3),
            call: (PathBuf::from("a.lus"), at),
            written,
            declaration: Some(edit(5, 9, "")),
            entries: None,
        };
        let both = [call(true, 20), call(true, 40)];
        assert_eq!(positional(&both.iter().collect::<Vec<_>>()).len(), 1);
        let one_left_out = [call(true, 20), call(false, 40)];
        assert!(positional(&one_left_out.iter().collect::<Vec<_>>()).is_empty());
    }
}
