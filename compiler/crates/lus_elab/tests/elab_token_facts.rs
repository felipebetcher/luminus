//! What the checker states of the tokens in scope (`lang.md` 4.6), from
//! source, beside the library, so that the calls are the ones of the real
//! `memory`: a goal that holds by a fact of `placed`, and the same goal
//! with no token in scope, which is refused with its counterexample.

use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, top};

/// The disk with one file that is not on it, beside the library.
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

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Ref, Access) = std.memory;
";

/// What a run of one source left: each error of the elaborator and of the
/// passes over the core, as its code and its text, and the dump of the core.
struct Left {
    errors: Vec<(String, String)>,
    dump: String,
}

/// Elaborates `text` beside the library and runs the passes over its core.
fn run(text: &str) -> Left {
    let text = format!("{NAMES}{text}");
    lus_testkit::with_big_stack(move || {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_source_of_the_token_facts.lus");
        let files = WithSource {
            path: path.clone(),
            text,
        };
        let mut session = load(
            &files,
            &[("std".to_string(), library)],
            std::slice::from_ref(&path),
        );
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let passes = lus_elab::passes::run(&mut run);
        let module = session
            .modules()
            .iter()
            .find(|module| session.sources.path(module.file) == path)
            .map(|module| module.id);
        let errors = run
            .diagnostics()
            .iter()
            .chain(passes.iter())
            .filter(|diag| session.module_of_file(diag.loc.file) == module)
            .map(|diag| {
                (
                    diag.code.to_string(),
                    lus_diag::text::render_text(diag, &session.sources),
                )
            })
            .collect();
        let dump = match module {
            Some(module) => lus_elab::dump::print_module(&mut run, module),
            None => String::new(),
        };
        Left { errors, dump }
    })
}

/// A function that holds the access to a cell of `T` at `at`, and states
/// `goal` with a hole.
fn with_the_access(ty: &str, goal: &str) -> String {
    format!(
        "pub probe = function ({ty}at: Ref(T), x: 0 T, access: Access(at, x, part = _))\n\
         \x20   -> (fact: {goal}, access) {{\n\
         \x20   fact: {goal} = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// The same goal where the access is only mentioned: a binder held at `0`
/// is no token in scope, and gives no fact.
fn with_no_token(ty: &str, goal: &str) -> String {
    format!(
        "pub probe = function ({ty}at: Ref(T), x: 0 T, access: 0 Access(at, x, part = _))\n\
         \x20   -> (fact: {goal}) {{\n\
         \x20   fact: {goal} = _;\n\
         \x20   (fact)\n\
         }};\n"
    )
}

/// The type of the cell: `u64`, written as a definition so that both
/// programs name it `T`.
const AT_U64: &str = "";
const U64: &str = "T = u64;\n";

/// A type parameter.
const ANY: &str = "T: Type, ";

/// The goal holds with the access in scope, and is LUS3001 with a
/// counterexample with none.
fn holds_by_the_token(before: &str, ty: &str, goal: &str) {
    let held = run(&format!("{before}{}", with_the_access(ty, goal)));
    assert_eq!(held.errors, Vec::new(), "{}", held.dump);
    assert!(held.dump.contains("placed("), "{}", held.dump);
    let bare = run(&format!("{before}{}", with_no_token(ty, goal)));
    let codes: Vec<&str> = bare.errors.iter().map(|(code, _)| code.as_str()).collect();
    assert_eq!(codes, ["LUS3001"], "{:?}", bare.errors);
    let text = &bare
        .errors
        .first()
        .map(|(_, text)| text.clone())
        .unwrap_or_default();
    assert!(text.contains("counterexample"), "{text}");
    assert!(!bare.dump.contains("placed("), "{}", bare.dump);
}

/// The address of an access to a `u64` is a multiple of eight, so its low
/// bit is zero (`lang.md` 2.10): `align(u64)` is read as the number it is.
#[test]
fn the_low_bit_of_the_address_of_a_u64_is_zero() {
    holds_by_the_token(U64, AT_U64, "Eq(rem(nat(memory.address(at)), 2), 0)");
}

/// The address of an access is aligned for its type, whatever the type is.
#[test]
fn the_address_of_an_access_is_aligned_for_its_type() {
    holds_by_the_token("", ANY, "memory.Aligned(T, at)");
}

/// The address of an access is not null.
#[test]
fn the_address_of_an_access_is_not_null() {
    holds_by_the_token("", ANY, "Lt(0, nat(memory.address(at)))");
}

/// The cell of an access ends at or before the end of the numbers of
/// addresses: with the eight bytes of a `u64`, one more than the number of
/// its address is the number of an address.
#[test]
fn the_cell_of_an_access_is_inside_the_numbers_of_addresses() {
    holds_by_the_token(
        U64,
        AT_U64,
        "Lt(add(nat(memory.address(at)), 1), 18446744073709551616)",
    );
}

/// The same for any type, with its size as it is written.
#[test]
fn the_cell_of_an_access_of_any_type_is_inside() {
    holds_by_the_token(
        "",
        ANY,
        "Le(add(nat(memory.address(at)), memory.size(T)), 18446744073709551616)",
    );
}

/// The call takes the access and gives it back: the function still gives
/// its access, and `placed` is called once for one address.
#[test]
fn the_access_is_given_back_and_the_fact_is_stated_once() {
    let out = run(&format!(
        "{U64}pub probe = function (at: Ref(T), x: 0 T, access: Access(at, x))\n\
         \x20   -> (value: T, after: 0 T, access: Access(at, after)) {{\n\
         \x20   first: Lt(0, nat(memory.address(at))) = _;\n\
         \x20   mut at.deref = 7;\n\
         \x20   second: Eq(rem(nat(memory.address(at)), 4), 0) = _;\n\
         \x20   (value = at.deref)\n\
         }};\n"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert_eq!(out.dump.matches("= placed(").count(), 1, "{}", out.dump);
}

/// A goal that speaks of no address and of no layout holds as it does with
/// no token in scope: the call that states the facts is written, and the
/// goal is decided from the bound of its own number.
#[test]
fn a_goal_of_other_numbers_holds_beside_the_facts_of_a_token() {
    let out = run(&format!(
        "{U64}pub probe = function (at: Ref(T), x: 0 T, access: Access(at, x, part = _), n: u64)\n\
         \x20   -> (access) {{\n\
         \x20   fact: Le(nat(n), 18446744073709551615) = _;\n\
         }};\n"
    ));
    assert_eq!(out.errors, Vec::new(), "{}", out.dump);
    assert!(out.dump.contains("placed("), "{}", out.dump);
}
