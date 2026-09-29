//! `const` and keys elaborated against the real library (`lang.md` 2.15):
//! an instance given to a key by name, and calls through its fields.

use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};

/// The disk with one file that is not on it, so that the silent
/// `import prelude` finds `std/prelude.lus` and nothing of `std/` is
/// written to.
struct WithSource {
    path: String,
    text: String,
}

impl Files for WithSource {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.path {
            return Ok(self.text.clone());
        }
        DiskFiles.read(path)
    }

    fn identity(&self, path: &str) -> Option<String> {
        if path == self.path {
            return Some(self.path.clone());
        }
        DiskFiles.identity(path)
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let mut found = DiskFiles.list(dir)?;
        if let Some(name) = self.path.strip_prefix(&format!("{dir}/")) {
            found.push(name.to_string());
            found.sort();
        }
        Some(found)
    }
}

/// The errors of one source elaborated against the real library, with the
/// passes over the core, that stand in that source. The library reports
/// what it reports; a test reads its own.
fn own_errors(text: &str) -> Vec<String> {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/a_const_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        let mut elaboration = top::elaborate(&session);
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        diagnostics.extend(passes::run(&mut elaboration));
        let file = session
            .modules()
            .iter()
            .find(|module| {
                session
                    .path_of(module.id)
                    .ends_with("a_const_of_a_test.lus")
            })
            .map(|module| module.file);
        diagnostics
            .iter()
            .filter(|diagnostic| Some(diagnostic.loc.file) == file)
            .map(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.message))
            .collect()
    })
}

/// One step of a binary search over any order, as `binary_search` takes it:
/// the order is a key, and the step reads it through `eq` and `lt`.
const PROBE: &str = "ord = std.ord;
Ord = std.ord.Ord;

pub probe = function (
    T: * Type,
    at: function (i: u64) -> T,
    lower: u64,
    upper: u64,
    key: T,
    ord: const Ord(T),
) -> Option(u64) {
    .Yes = lower < upper else {
        .No { .None }
    };
    mid = lower + { upper - lower } / 2;
    found = at(i = mid);
    match ord.eq(a = found, b = key) {
        .Yes { .Some(value = mid) }
        .No {
            match ord.lt(a = key, b = found) {
                .Yes { .Some(value = lower) }
                .No { .Some(value = mid + 1) }
            }
        }
    }
};

pub run = function (at: function (i: u64) -> u64, count: u64) -> Option(u64) {
    probe(at, lower = 0, upper = count, key = 5, ord = ord.of_u64)
};
";

#[test]
#[ignore = "waits for its program respelled"]
fn a_search_step_with_the_order_of_u64_as_its_key_elaborates() {
    assert_eq!(own_errors(PROBE), Vec::<String>::new());
}

#[test]
#[ignore = "waits for its program respelled"]
fn a_key_given_a_runtime_order_names_the_instance_in_scope() {
    let text = format!(
        "{PROBE}\npub given = function (at: function (i: u64) -> u64, \
         same: function (a: u64, b: u64) -> Dec(Eq(a, b))) -> Option(u64) {{\n    \
         probe(at, lower = 0, upper = 9, key = 5, ord = .Ord(\n        lt = lt_u64,\n        eq = same,\n        less = function (a: u64, b: u64) -> 0 Type {{ Lt(nat(a), nat(b)) }},\n    ))\n}};\n"
    );
    let errors = own_errors(&text);
    assert!(
        errors
            .iter()
            .any(|error| error.starts_with("LUS2030") && error.contains("`ord = ord.of_u64`")),
        "{errors:?}"
    );
}
