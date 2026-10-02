//! The library: every `.lus` file of `std/` and of `examples/`, run
//! twice against the real `std/` as its root.
//!
//! `dump core` gives the core terms the file elaborates to, and its snapshot is
//! `compiler/tests/elab/dump/NAME.core`. `check` gives what the checker still
//! reports about the file, and its snapshot is `NAME.check`: the exit status,
//! the errors, the definitions that were not checked, and the proof holes that
//! stay open (`lang.md` section 3). The errors are in the `.check` snapshot
//! alone, so that one of them shows up as one diff and not as two.
//!
//! Both runs leave the proof holes open, because that is what the library
//! elaborates to until the checker decides them: a run with them closed would
//! pin an error for every `_` of the source and hide everything else.
//!
//! Write `LUS_BLESS=1` in the environment to record the snapshots again, and
//! read each one against the source it came from before it is kept.

mod support;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use lus_testkit::{repo_root, snapshot};

/// The files of the library skipped until the compiler checks what they
/// need, by their name without `.lus`, under what they wait for. None is
/// left.
const LATER: &[&str] = &[];

#[test]
fn every_later_entry_names_a_case() {
    let names: Vec<String> = all_library_files()
        .iter()
        .map(|path| support::stem(path))
        .collect();
    for entry in LATER {
        assert!(
            names.iter().any(|name| name == entry),
            "{entry} is in LATER and is no file of the library"
        );
    }
}

#[test]
fn every_file_of_the_library_dumps_to_its_snapshot() {
    for path in library_files() {
        let (_, out, _) = run(&["dump", "core"], &path);
        snapshot(&into(&path, "core"), &out);
    }
}

#[test]
fn every_file_of_the_library_checks_to_its_snapshot() {
    for path in library_files() {
        let (status, out, err) = run(&["check"], &path);
        let text = format!("exit {status}\n{out}{err}");
        snapshot(&into(&path, "check"), &text);
    }
}

/// One error a file still gives: its code and the file and line it stands at.
type Owed = (&'static str, &'static str);

/// Every error each file still gives in its own text, with the code and the
/// line, so that an error that moves from one line to another, or one that
/// goes away, is seen at this list and not only in a snapshot. A file that
/// reads another reports what that one owes too, at the lines of that one:
/// those are held against the entry of that file. A file with no entry
/// gives none.
const STILL_REPORTS: &[(&str, &[Owed])] = &[
    (
        "arc",
        &[
            ("LUS3002", "std/arc.lus:89"),
            ("LUS3002", "std/arc.lus:108"),
            ("LUS9003", "std/arc.lus:297"),
            ("LUS2001", "std/arc.lus:398"),
            ("LUS4018", "std/arc.lus:672"),
            ("LUS2018", "std/arc.lus:770"),
            ("LUS4023", "std/arc.lus:1005"),
            ("LUS4018", "std/arc.lus:1086"),
            ("LUS9003", "std/arc.lus:1211"),
        ],
    ),
    ("bytes", &[("LUS2024", "std/bytes.lus:70")]),
    ("chain", &[("LUS9003", "std/chain.lus:111")]),
    (
        "dlist",
        &[
            ("LUS4001", "std/dlist.lus:320"),
            ("LUS4001", "std/dlist.lus:374"),
            ("LUS4021", "std/dlist.lus:403"),
            ("LUS4006", "std/dlist.lus:448"),
            ("LUS9003", "std/dlist.lus:465"),
            ("LUS4006", "std/dlist.lus:560"),
            ("LUS9003", "std/dlist.lus:605"),
        ],
    ),
    ("ghost", &[("LUS4028", "std/ghost.lus:252")]),
    ("mutex", &[("LUS9003", "std/mutex.lus:133")]),
    (
        "ord",
        &[
            ("LUS7001", "std/ord.lus:39"),
            ("LUS7001", "std/ord.lus:40"),
            ("LUS7001", "std/ord.lus:41"),
            ("LUS7001", "std/ord.lus:42"),
        ],
    ),
    (
        "vec",
        &[
            ("LUS3002", "std/vec.lus:127"),
            ("LUS4018", "std/vec.lus:147"),
            ("LUS4018", "std/vec.lus:238"),
            ("LUS4018", "std/vec.lus:281"),
            ("LUS4018", "std/vec.lus:311"),
            ("LUS3002", "std/vec.lus:327"),
            ("LUS2001", "std/vec.lus:364"),
            ("LUS4018", "std/vec.lus:412"),
        ],
    ),
    ("arc_shared", &[("LUS9001", "examples/arc_shared.lus:68")]),
    (
        "binary_search",
        &[("LUS2001", "examples/binary_search.lus:120")],
    ),
    ("counter", &[("LUS9001", "examples/counter.lus:20")]),
    ("exposed", &[("LUS4018", "examples/exposed.lus:32")]),
    (
        "flag",
        &[
            ("LUS9003", "examples/flag.lus:96"),
            ("LUS4018", "examples/flag.lus:157"),
        ],
    ),
    (
        "halves",
        &[
            ("LUS2002", "examples/halves.lus:67"),
            ("LUS4018", "examples/halves.lus:77"),
        ],
    ),
    ("heap", &[("LUS4018", "examples/heap.lus:24")]),
    (
        "mutex_counter",
        &[("LUS4018", "examples/mutex_counter.lus:70")],
    ),
    (
        "table",
        &[
            ("LUS2001", "examples/table.lus:39"),
            ("LUS2028", "examples/table.lus:55"),
            ("LUS2038", "examples/table.lus:59"),
            ("LUS2038", "examples/table.lus:66"),
        ],
    ),
    ("tagged", &[("LUS4018", "examples/tagged.lus:53")]),
    (
        "widths",
        &[
            ("LUS7001", "examples/widths.lus:38"),
            ("LUS7001", "examples/widths.lus:42"),
            ("LUS7001", "examples/widths.lus:46"),
            ("LUS7001", "examples/widths.lus:50"),
            ("LUS7001", "examples/widths.lus:61"),
            ("LUS7001", "examples/widths.lus:67"),
            ("LUS7001", "examples/widths.lus:74"),
            ("LUS7001", "examples/widths.lus:80"),
        ],
    ),
    ("words", &[("LUS4018", "examples/words.lus:28")]),
];

#[test]
fn every_file_reports_the_codes_and_the_lines_this_suite_names() {
    for path in library_files() {
        let name = support::stem(&path);
        let own = format!("{}:", support::relative(&path));
        let (status, out, err) = run(&["check"], &path);
        let every = reported(&format!("{out}{err}"));
        let found: Vec<(String, String)> = every
            .iter()
            .filter(|(_, place)| place.starts_with(&own))
            .cloned()
            .collect();
        let expected: Vec<(String, String)> = STILL_REPORTS
            .iter()
            .find(|(named, _)| *named == name)
            .map(|(_, errors)| *errors)
            .unwrap_or(&[])
            .iter()
            .map(|(code, place)| ((*code).to_string(), (*place).to_string()))
            .collect();
        assert_eq!(
            found, expected,
            "{name}.lus does not report what this suite names"
        );
        assert_eq!(
            status != 0,
            !every.is_empty(),
            "{name}.lus exits with {status} and reports {} errors",
            every.len()
        );
    }
}

/// The code and the place of every error in the text of a run, in order. An
/// error writes its code on one line and the place it points at on the next.
fn reported(text: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let Some(rest) = line.strip_prefix("error[") else {
            continue;
        };
        let Some((code, _)) = rest.split_once(']') else {
            continue;
        };
        let place = lines
            .next()
            .and_then(|next| next.split_once("--> "))
            .map(|(_, place)| place.to_string())
            .unwrap_or_default();
        // The column is where the error points inside the line, which a
        // change of the source moves without moving the error.
        let place = match place.rsplit_once(':') {
            Some((head, _)) => head.to_string(),
            None => place,
        };
        found.push((code.to_string(), place));
    }
    found
}

/// Every `.lus` file of the library that is not [`LATER`], in the order of
/// their paths.
fn library_files() -> Vec<PathBuf> {
    all_library_files()
        .into_iter()
        .filter(|path| !LATER.contains(&support::stem(path).as_str()))
        .collect()
}

/// Every `.lus` file of the library, in the order of their paths. Two files of
/// one name anywhere in it would share a snapshot and hide each other.
fn all_library_files() -> Vec<PathBuf> {
    let root = repo_root();
    let mut files = support::lus_files(&root.join("std"));
    files.extend(support::lus_files(&root.join("examples")));
    assert!(!files.is_empty(), "no .lus file under std/ or examples/");
    let mut names = BTreeSet::new();
    for path in &files {
        let name = support::stem(path);
        assert!(
            names.insert(name.clone()),
            "two files are called {name}.lus, and one snapshot cannot hold both"
        );
    }
    files
}

/// Where a file's snapshot of that kind lives.
fn into(path: &Path, kind: &str) -> PathBuf {
    repo_root()
        .join("compiler/tests/elab/dump")
        .join(format!("{}.{kind}", support::stem(path)))
}

/// Runs one command on one file of the library, with `std/` as the root `std`,
/// and gives the exit status, standard output and standard error, all written
/// the way the repository writes its paths.
fn run(command: &[&str], file: &Path) -> (u8, String, String) {
    let mut args: Vec<String> = command.iter().map(|part| (*part).to_string()).collect();
    args.push("--root".to_string());
    args.push(format!("std={}", repo_root().join("std").to_string_lossy()));
    args.push(file.to_string_lossy().into_owned());
    let settings = lus_cli::Settings::default();
    let mut out = Vec::new();
    let mut err = Vec::new();
    let status = lus_cli::run_with(&args, settings, &mut out, &mut err);
    (
        status,
        from_the_repository(&String::from_utf8_lossy(&out)),
        from_the_repository(&String::from_utf8_lossy(&err)),
    )
}

/// The text with every path of this machine written from the repository root,
/// so that what a snapshot holds is what a run from there prints.
fn from_the_repository(text: &str) -> String {
    let root = repo_root().to_string_lossy().into_owned();
    text.replace(&format!("{root}/"), "")
}
