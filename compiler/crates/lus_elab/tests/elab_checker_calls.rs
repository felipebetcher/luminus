//! Calls of functions the checker runs, against the real library (`lang.md`
//! 2.15): a function whose result is `const U` runs in the checker with the
//! checker's memory, and its call stands for the value form it gives.

use lus_core::ids::TermId;
use lus_core::print::print_term;
use lus_core::term::Term;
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

/// The errors of the checker in a source that stands in the library, and
/// each term the checker computed, with its value form, as they are written.
fn own(text: &str) -> (Vec<String>, Vec<(String, String)>) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/a_checker_call_of_a_test.lus");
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
                    .ends_with("a_checker_call_of_a_test.lus")
            })
            .map(|module| module.file);
        let errors = diagnostics
            .iter()
            .filter(|diagnostic| Some(diagnostic.loc.file) == file)
            .map(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.message))
            .collect();
        let ctx = elaboration.ctx();
        let store = ctx.cx().store();
        let names = |name| ctx.text_of(name);
        let show = |term| print_term(store, ctx.cx().signature(), &names, term);
        let mut computed = Vec::new();
        for at in 0..store.term_count() {
            if let Some(Term::Const(written, value)) = store.term(TermId::new(at)) {
                computed.push((show(written), show(value)));
            }
        }
        (errors, computed)
    })
}

/// The value form the checker computed for the term written `written`.
fn value_of(computed: &[(String, String)], written: &str) -> String {
    computed
        .iter()
        .find(|(term, _)| term == written)
        .map(|(_, value)| value.clone())
        .unwrap_or_else(|| panic!("nothing computed `{written}`: {computed:?}"))
}

/// A function that fills an array in the checker's memory and gives it.
const POWERS: &str = "(Access) = std.memory;

powers = function () -> const Array(u64, 8) {
    cells: Array(u64, 8) = [0; 8];
    done: (items: 0 Array(u64, 8), filled: Filled(items), access: Access(cells.ref, items)) = loop (
        i: u64 = 0,
        items: 0 Array(u64, 8) = [0; 8],
        filled: Filled(items) = _,
        access: Access(cells.ref, items),
    ) {
        .Yes = i < 8 else {
            .No { }
        };
        bit = 1 << i;
        mut cells[i] = bit;
        self(i = i + 1)
    };
    cells
};
";

#[test]
fn a_function_that_fills_an_array_in_a_loop_gives_the_array() {
    let (errors, computed) = own(&format!("{POWERS}\ntable = powers();\n"));
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(
        value_of(&computed, "powers()"),
        "[1, 2, 4, 8, 16, 32, 64, 128]"
    );
}

#[test]
fn a_function_the_checker_runs_reads_what_it_wrote() {
    // An element is written over, and the read after it gives what was
    // written.
    let (errors, computed) = own("(Ref) = std.memory;

total = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    first = cells[0];
    mut cells[1] = 8;
    second = cells[1];
    first ^ second
};

sum = total();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "total()"), "9");
}

#[test]
fn a_function_the_checker_runs_writes_at_an_index_of_an_array_moved_out() {
    // The array moved out is `.Uninit`, which a write at an index reads as
    // `[.Uninit; 3]` (`lang.md` 2.10): each element is written in its cell.
    let (errors, computed) = own("memory = std.memory;

refill = function () -> const u64 {
    cells: Array(u64, 3) = [1, 2, 3];
    memory.move_out(at = cells.ref, full = .Full(_));
    memory.write_at(at = cells.ref, i = 0, value = 7);
    memory.write_at(at = cells.ref, i = 1, value = 8);
    mut cells[2] = 9;
    cells[0] ^ cells[1] ^ cells[2]
};

mixed = refill();
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "refill()"), "6");
}

#[test]
fn a_function_the_checker_runs_calls_another() {
    let (errors, computed) = own("half = function (n: const u64) -> const u64 { n / 2 };
quarter = function (n: const u64) -> const u64 {
    once = half(n);
    half(n = once)
};

three = quarter(n = 12);
");
    assert_eq!(errors, Vec::<String>::new());
    assert_eq!(value_of(&computed, "quarter(n = 12)"), "3");
    // The calls inside the body are part of what is run: nothing is
    // computed for them alone.
    assert_eq!(computed.len(), 1, "{computed:?}");
}

#[test]
fn a_binder_in_the_program_of_a_function_the_checker_runs_is_a_const() {
    let errors = own("half = function (n: u64) -> const u64 { n / 2 };\n").0;
    assert_eq!(
        errors,
        vec!["LUS2033: `half` runs in the checker: write `n: const u64`".to_string()]
    );
    // An erased binder is the checker's already.
    let errors = own("pick = function (n: Nat, m: const u64) -> const u64 { m };\n").0;
    assert_eq!(errors, Vec::<String>::new());
}

#[test]
fn a_call_the_checker_runs_in_a_loop_that_runs_is_refused() {
    let errors = own("half = function (n: const u64) -> const u64 { n / 2 };
pub run = function (count: u64) -> u64 {
    loop (i: u64 = 0, total: u64 = 0) {
        .Yes = i < count else {
            .No { total }
        };
        step = half(n = 12);
        self(i = i + 1, total = total ^ step)
    }
};
")
    .0;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with(
            "LUS2034: `half` runs in the checker, and this call stands in the body of a loop that runs"
        ),
        "{errors:?}"
    );
}

#[test]
fn a_call_the_checker_runs_that_reaches_an_extern_is_stuck_at_it() {
    let errors = own("extern mystery: function (n: u64) -> u64;
ask = function (n: const u64) -> const u64 { mystery(n) };

answer = ask(n = 4);
")
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS2029: this call runs in the checker, and it is stuck at `mystery`, an extern with no equation"
                .to_string()
        ]
    );
}

#[test]
fn a_call_the_checker_runs_is_cut_short_at_the_limit() {
    let errors = own("count = function () -> const u64 {
    loop (i: u64 = 0) {
        .Yes = i < 100000000 else {
            .No { i }
        };
        self(i = i + 1)
    }
};

many = count();
")
    .0;
    assert_eq!(
        errors,
        vec![
            "LUS9005: the evaluation of this call, which the checker runs, was cut short at the limit of 10,000,000 steps"
                .to_string()
        ]
    );
}

#[test]
fn an_address_of_the_checkers_memory_does_not_leave_it() {
    let errors = own("(Ref) = std.memory;

leak = function () -> const Ref(u64) {
    cell: u64 = 0;
    cell.ref
};

address = leak();
")
    .0;
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2035"), "{errors:?}");
}
