//! `const` and keys elaborated against the real library (`lang.md` 2.15):
//! an instance given to a key by name, and calls through its fields.

use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, dump, load, passes, top};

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
    own(text).0
}

/// The same, with the core of that source as a dump writes it.
fn own(text: &str) -> (Vec<String>, String) {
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
        let module = session.modules().iter().find(|module| {
            session
                .path_of(module.id)
                .ends_with("a_const_of_a_test.lus")
        });
        let file = module.map(|module| module.file);
        let dump = match module.map(|module| module.id) {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        let errors = diagnostics
            .iter()
            .filter(|diagnostic| Some(diagnostic.loc.file) == file)
            .map(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.message))
            .collect();
        (errors, dump)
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
    ord: Const Ord(T),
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
fn a_search_step_with_the_order_of_u64_as_its_key_elaborates() {
    assert_eq!(own_errors(PROBE), Vec::<String>::new());
}

#[test]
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

// ---- `const` before a type (lang.md 2.15) -----------------------------------

/// A function with a key, a call that gives it a constant and a call that
/// gives it a variable of the program, with the type of the key written as
/// the caller says.
fn scan_with(key: &str) -> String {
    format!(
        "pub scan = function (input: u64, n: {key}) -> u64 {{ input }};
pub good = function (x: u64) -> u64 {{ scan(input = x, n = 8) }};
pub bad = function (x: u64) -> u64 {{ scan(input = x, n = x) }};
"
    )
}

#[test]
fn const_before_the_type_of_a_parameter_makes_it_a_key() {
    let (errors, dump) = own(&scan_with("const u64"));
    // A key is given a constant: `good` passes and `bad` does not.
    assert_eq!(
        errors,
        vec!["LUS2030: `n` is a key: give it a constant; it mentions `x`, which runs"]
    );
    assert!(
        dump.contains("scan : function (input: u64, n: const u64) -> u64"),
        "{dump}"
    );
}

#[test]
fn the_old_word_and_the_prefix_make_the_same_key() {
    let (old_errors, old_dump) = own(&scan_with("Const u64"));
    let (new_errors, new_dump) = own(&scan_with("const u64"));
    assert_eq!(old_errors, new_errors);
    assert_eq!(old_dump, new_dump);
}

#[test]
fn the_old_word_and_the_prefix_are_one_type() {
    // A function written with one fits a type written with the other, in
    // both orders.
    let errors = own_errors(
        "pub old = function (n: Const u64) -> u64 { n };
pub new = function (n: const u64) -> u64 { n };
pub as_new: function (n: const u64) -> u64 = old;
pub as_old: function (n: Const u64) -> u64 = new;
",
    );
    assert_eq!(errors, Vec::<String>::new());
}

#[test]
fn a_key_and_a_plain_binder_are_two_types_and_the_error_prints_const() {
    for key in ["const u64", "Const u64"] {
        let errors = own_errors(&format!(
            "pub plain = function (n: u64) -> u64 {{ n }};
pub keyed = function (n: {key}) -> u64 {{ n }};
pub one: function (n: {key}) -> u64 = plain;
pub two: function (n: u64) -> u64 = keyed;
"
        ));
        assert_eq!(
            errors,
            vec![
                "LUS2001: expected `function (n: const u64) -> u64`, \
                 found `function (n: u64) -> u64`",
                "LUS2001: expected `function (n: u64) -> u64`, \
                 found `function (n: const u64) -> u64`",
            ],
            "{key}"
        );
    }
}

#[test]
fn const_type_is_type() {
    let (errors, dump) = own("pub same = function (T: const Type, x: T) -> T { x };
pub many = function (T: * const Type, x: T) -> T { x };
pub Kind: const Type = Type;
pub user = function (x: u64) -> u64 { same(x) };
");
    assert_eq!(errors, Vec::<String>::new());
    // The binder is written as `T: Type` is: a key without the word.
    assert!(
        dump.contains("same : function (T: Type, x: T) -> T"),
        "{dump}"
    );
    assert!(
        dump.contains("many : function (T: * Type, x: T) -> T"),
        "{dump}"
    );
}

#[test]
fn a_binding_of_type_const_takes_a_computed_value() {
    let (errors, dump) = own("pub pick = function (n: u64) -> u64 { n };
pub run = function () -> u64 {
    x: const u64 = const pick(n = 3);
    x
};
");
    assert_eq!(errors, Vec::<String>::new());
    // The binding has the type `u64`, and its value is what the checker
    // computed.
    assert!(dump.contains("x: * u64 = const pick(3)"), "{dump}");
    // A value form is computed as it is written, and a variable of the
    // program is not.
    assert_eq!(
        own_errors("pub run = function () -> u64 { x: const u64 = 4; x };\n"),
        Vec::<String>::new()
    );
    let errors = own_errors("pub run = function (y: u64) -> u64 { x: const u64 = y; x };\n");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS9001"), "{errors:?}");
}

#[test]
fn const_inside_a_larger_type_is_an_error_that_prints_const() {
    for text in [
        "pub bad = function (xs: List(const u64)) -> u64 { 0 };\n",
        "pub bad = function (xs: List(Const u64)) -> u64 { 0 };\n",
    ] {
        assert_eq!(
            own_errors(text),
            vec![
                "LUS2018: `const T` stands at the head of the type of a binder or of a result, \
                 never inside a larger type"
            ],
            "{text}"
        );
    }
}
