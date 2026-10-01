//! The driver of the passes over the core: which definitions are grouped, in
//! which order the groups run, and what one definition reports.
//!
//! The programs are small and written by hand, with the prelude of
//! `elab_lib`. The last test is the real library: it writes
//! `compiler/tests/check/erased.txt`, which says for every definition of
//! `prelude.lus` and `machine.lus` whether the checker found it erased and
//! what it still refuses. A reader holds that file against the source: every
//! lemma is erased, every function that runs is not.

mod elab_lib;

use std::collections::BTreeMap;
use std::fmt::Write as _;

use lus_core::ids::GlobalId;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::session::ModuleId;
use lus_elab::{DiskFiles, collect, load, passes, top};
use lus_testkit::{repo_root, snapshot, with_big_stack};

/// What one run left: what each phase reported, and what the passes inferred.
struct Out {
    /// The errors of phase 2.
    elaborated: Vec<Diagnostic>,
    /// The errors of phases 4 and 5.
    passes: Vec<Diagnostic>,
    /// The definitions that were not checked, each with the reason.
    not_checked: Vec<(String, String)>,
    /// Whether each definition of `main.lus` may not end, by name.
    may_not_end: Vec<(String, bool)>,
}

impl Out {
    /// The code of each error of the passes, in order.
    fn codes(&self) -> Vec<String> {
        self.passes
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    }
}

/// One file `main.lus`, elaborated and then checked by every pass.
fn main_file(text: &str) -> Out {
    let mut session = elab_lib::session(&[("main.lus", text)]);
    assert!(
        session.diagnostics().is_empty(),
        "phase 1 reported {:?}",
        session
            .diagnostics()
            .iter()
            .map(|diag| (diag.code.to_string(), diag.message.clone()))
            .collect::<Vec<(String, String)>>()
    );
    let zero = session.interner.intern("zero");
    let succ = session.interner.intern("succ");
    let unit = session.interner.intern("unit");
    let mut run = top::elaborate_with(&session, move |ctx| {
        elab_lib::with_nat(ctx, zero, succ);
        elab_lib::with_unit(ctx, unit);
    });
    let passes = passes::run(&mut run);
    let module = session.module_by_name("main");
    let may_not_end = run
        .definitions()
        .iter()
        .filter(|defined| Some(defined.module) == module)
        .map(|defined| {
            let at = defined.global.index() as usize;
            (
                run.ctx().text_of(defined.name),
                run.check_info()
                    .may_not_end
                    .get(at)
                    .copied()
                    .unwrap_or(false),
            )
        })
        .collect();
    Out {
        elaborated: run.diagnostics().to_vec(),
        passes,
        not_checked: run
            .not_checked()
            .iter()
            .map(|entry| (entry.name.clone(), entry.because.clone()))
            .collect(),
        may_not_end,
    }
}

/// The one error of the passes, with nothing wrong in phase 2 before it.
fn only(out: &Out) -> &Diagnostic {
    assert!(
        out.elaborated.is_empty(),
        "phase 2 reported {:?}",
        out.elaborated
            .iter()
            .map(|diag| (diag.code.to_string(), diag.message.clone()))
            .collect::<Vec<(String, String)>>()
    );
    assert_eq!(
        out.passes.len(),
        1,
        "expected one error, found {:?}",
        out.codes()
    );
    out.passes.first().unwrap_or_else(|| unreachable!())
}

// ---- one error for each code -------------------------------------------------

#[test]
fn a_type_that_mentions_itself_to_the_left_of_an_arrow_is_refused() {
    let out = main_file("Bad = type { Bad(f: function (x: Self) -> Nat) };\n");
    assert_eq!(only(&out).code.to_string(), "LUS5004");
}

#[test]
fn a_call_that_does_not_go_down_is_refused() {
    let out = main_file(
        "bad = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .zero { .zero }\n\
         \x20       .succ(n1) { self(n) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(only(&out).code.to_string(), "LUS5001");
}

#[test]
fn a_loop_call_that_is_not_in_tail_position_is_refused() {
    let out = main_file(
        "same = function (x: u64) -> u64 {\n    x\n};\n\
         bad = function (x: u64) -> u64 {\n\
         \x20   loop (x) unbounded {\n\
         \x20       same(x = self(x))\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(only(&out).code.to_string(), "LUS5002");
}

#[test]
fn an_unbounded_loop_in_an_erased_argument_is_refused() {
    let out = main_file(
        "ignore = function (n: Nat, x: u64) -> u64 {\n    x\n};\n\
         forever = function (x: u64) -> Nat {\n\
         \x20   loop (x) unbounded {\n\
         \x20       self(x)\n\
         \x20   }\n\
         };\n\
         bad = function (x: u64) -> u64 {\n    ignore(x, n = forever(x))\n};\n",
    );
    assert_eq!(only(&out).code.to_string(), "LUS5003");
}

#[test]
fn an_owned_name_used_twice_is_refused() {
    let out = main_file(
        "pub extern Heap: 1 Type;\n\
         keep = function (first: Heap, second: Heap) -> (left: Heap, right: Heap) {\n\
         \x20   (left = first, right = second)\n\
         };\n\
         bad = function (held: Heap) -> (left: Heap, right: Heap) {\n\
         \x20   keep(first = held, second = held)\n\
         };\n",
    );
    let error = only(&out);
    assert_eq!(error.code.to_string(), "LUS4001");
    assert!(error.message.contains("`held`"), "{}", error.message);
}

#[test]
fn a_program_that_is_right_reports_nothing() {
    let out = main_file(
        "add_one = function (n: Nat) -> Nat {\n    .succ(n)\n};\n\
         twice = function (n: Nat) -> Nat {\n    add_one(add_one(n))\n};\n\
         count = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .zero { .zero }\n\
         \x20       .succ(n1) { .succ(self(n1)) }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.elaborated.is_empty(), "{:?}", out.elaborated);
    assert!(out.passes.is_empty(), "{:?}", out.codes());
}

// ---- one error for each definition -------------------------------------------

#[test]
fn a_definition_that_two_passes_refuse_reports_the_first_of_them() {
    // `bad` recurses on the parameter itself, which is LUS5001 at the call,
    // and drops an owned name, which is LUS4001 at the binder. One definition
    // gives one error, the first in source order (`lang.md` section 8), and
    // the binder comes before the call.
    let out = main_file(
        "pub extern Heap: 1 Type;\n\
         Count = * type { Done, More(rest: Self) };\n\
         bad = function (n: Count, held: Heap) -> Count {\n\
         \x20   match n {\n\
         \x20       .Done { .Done }\n\
         \x20       .More(rest) { self(n, held) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(only(&out).code.to_string(), "LUS4001");
}

#[test]
fn a_definition_that_failed_before_the_passes_reports_nothing_more() {
    // `wrong` has no declared type and its value does not check, so it is
    // absent; `mentions_it` is listed as not checked and neither of them
    // reaches a pass (`lang.md` section 8).
    let out = main_file(
        "wrong = nowhere;\n\
         mentions_it = function (held: Unit) -> Unit {\n    wrong\n};\n",
    );
    assert_eq!(out.elaborated.len(), 1, "{:?}", out.elaborated);
    assert_eq!(
        out.elaborated.first().map(|diag| diag.code.to_string()),
        Some("LUS1004".to_string())
    );
    assert!(out.passes.is_empty(), "{:?}", out.codes());
    assert_eq!(
        out.not_checked,
        vec![("mentions_it".to_string(), "wrong".to_string())]
    );
}

// ---- the groups --------------------------------------------------------------

#[test]
fn a_cycle_of_forward_declarations_is_one_group() {
    // `even` and `odd` call each other, so they are one cycle and each owes
    // one parameter that every call of the cycle goes down on (`lang.md`
    // 2.8). `odd(n)` passes the parameter itself, so the cycle is refused.
    // Checked one by one, neither would recurse at all and nothing would be
    // reported, so this error is the group.
    let out = main_file(
        "odd: function (n: Nat) -> Nat;\n\
         even = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .zero { .zero }\n\
         \x20       .succ(n1) { odd(n) }\n\
         \x20   }\n\
         };\n\
         odd = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .zero { .zero }\n\
         \x20       .succ(n1) { even(n1) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(only(&out).code.to_string(), "LUS5001");
}

#[test]
fn a_group_runs_after_the_definitions_it_calls() {
    // `caller` may not end because it mentions `forever`, which holds an
    // `unbounded` loop (`lang.md` 2.8). The table is filled one group at a
    // time, so the answer for `caller` is only right when the group of
    // `forever` ran first.
    let out = main_file(
        "forever = function (x: u64) -> Nat {\n\
         \x20   loop (x) unbounded {\n\
         \x20       self(x)\n\
         \x20   }\n\
         };\n\
         caller = function (x: u64) -> Nat {\n    forever(x)\n};\n\
         plain = function (x: u64) -> u64 {\n    x\n};\n",
    );
    assert!(out.elaborated.is_empty(), "{:?}", out.elaborated);
    assert_eq!(
        out.may_not_end,
        vec![
            ("forever".to_string(), true),
            ("caller".to_string(), true),
            ("plain".to_string(), false),
        ]
    );
}

// ---- the library -------------------------------------------------------------

/// The two files a reader holds `erased.txt` against.
const LIBRARY: &[&str] = &["std/prelude.lus", "std/machine.lus"];

#[test]
fn the_library_says_which_of_its_definitions_are_erased() {
    let made = with_big_stack(erased_table);
    snapshot(&repo_root().join("compiler/tests/check/erased.txt"), &made);
}

/// Every definition of the library, in source order, with whether the checker
/// found it erased and the code it still refuses it with.
fn erased_table() -> String {
    let root = repo_root();
    let library = root.join("std").to_string_lossy().into_owned();
    let paths: Vec<String> = LIBRARY
        .iter()
        .map(|name| root.join(name).to_string_lossy().into_owned())
        .collect();
    let mut session = load(&DiskFiles, &[("std".to_string(), library)], &paths);
    collect(&mut session);
    let mut run = top::elaborate(&session);
    let errors = passes::run(&mut run);
    let mut out = String::new();
    for name in LIBRARY {
        let short = name.rsplit('/').next().unwrap_or(name);
        let stem = short.strip_suffix(".lus").unwrap_or(short);
        // A module of the library is named under its root (`lang.md` 2.9).
        let Some(module) = session.module_by_name(&format!("std.{stem}")) else {
            continue;
        };
        let _ = writeln!(out, "{name}");
        for line in lines_of(&session, &run, &errors, module) {
            let _ = writeln!(out, "{line}");
        }
    }
    out
}

/// One line for each definition of a module: its name, whether it is erased,
/// and the code of the error it still gives.
fn lines_of(
    session: &lus_elab::Session,
    run: &top::Elaboration,
    errors: &[Diagnostic],
    module: ModuleId,
) -> Vec<String> {
    let file = session.module(module).map(|found| found.file);
    // A definition owns everything from where it writes its name up to the
    // next one, which is how an error is filed under it here.
    let mut starts: Vec<(u32, String, GlobalId)> = Vec::new();
    for defined in run.definitions() {
        if defined.module != module {
            continue;
        }
        let span = session
            .items(module)
            .get(defined.item.index as usize)
            .map(|item| item.name.span.start);
        if let Some(start) = span {
            starts.push((start, run.ctx().text_of(defined.name), defined.global));
        }
    }
    starts.sort_by_key(|(start, _, _)| *start);
    let mut found: BTreeMap<u32, String> = BTreeMap::new();
    for error in errors {
        if Some(error.loc.file) != file {
            continue;
        }
        let owner = starts
            .iter()
            .rev()
            .find(|(start, _, _)| *start <= error.loc.span.start);
        if let Some((start, _, _)) = owner {
            found
                .entry(*start)
                .or_insert_with(|| error.code.to_string());
        }
    }
    starts
        .iter()
        .map(|(start, name, global)| {
            let at = global.index() as usize;
            let erased = run.check_info().erased.get(at) == Some(&lus_core::check::Kind::Erased);
            let word = match erased {
                true => "erased",
                false => "not erased",
            };
            match found.get(start) {
                Some(code) => format!("  {name}: {word}, {code}"),
                None => format!("  {name}: {word}"),
            }
        })
        .collect()
}

#[test]
fn an_empty_match_on_an_erased_value_is_a_refutation() {
    // A `match` with no branch looks at nothing, so rule 5 of `lang.md` 1.3
    // lets it stand on an erased value whatever its type has. This is `nth`
    // of the prelude, which refutes a proof that no constructor fits.
    let out = main_file(
        "Le = type (m: Nat, n: Nat) {\n\
         \x20   LeRefl: Self(m, m),\n\
         \x20   LeStep(k: Nat, rest: Self(m, k)): Self(m, .succ(k)),\n\
         };\n\
         refute = function (n: Nat, impossible: Le(.succ(n), .zero), x: u64) -> u64 {\n\
         \x20   match impossible { }\n\
         };\n",
    );
    assert!(out.elaborated.is_empty(), "{:?}", out.elaborated);
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn a_loop_with_no_state_calls_itself_by_its_bare_name() {
    // `loop spin() unbounded` is the `Fix` itself, so the name standing alone
    // in the body is that loop called with no argument (`lang.md` 2.14) and
    // not the name used as a value.
    let out = main_file(
        "forever = function (x: u64) -> u64 {\n\
         \x20   loop spin() unbounded {\n\
         \x20       spin()\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.elaborated.is_empty(), "{:?}", out.elaborated);
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
fn an_error_of_a_pass_writes_a_term_under_the_names_of_its_binders() {
    // A pass hands over a term of the middle of a definition; the names of
    // the binders it stands under are the ones the source wrote.
    let out = main_file(
        "bad = function (n: Nat) -> Nat {\n\
         \x20   match n {\n\
         \x20       .zero { .zero }\n\
         \x20       .succ(n1) { self(.succ(n1)) }\n\
         \x20   }\n\
         };\n",
    );
    let error = only(&out);
    assert_eq!(error.code.to_string(), "LUS5001");
    let shown: Vec<String> = error
        .data
        .iter()
        .filter_map(|(key, value)| match value {
            Data::Str(text) => Some(format!("{key}: {text}")),
            _ => None,
        })
        .collect();
    // The call is shown as the source writes it (lang.md 2.8); the argument
    // is a term of the core, whose constructor may print with or without its
    // dot, and the name of the binder is what is asked.
    assert!(
        shown.iter().any(|entry| entry == "call: self(.succ(n1))"),
        "{shown:?}"
    );
    assert!(
        shown
            .iter()
            .any(|entry| entry.starts_with("argument: ") && entry.ends_with("succ(n1)")),
        "{shown:?}"
    );
}

#[test]
fn the_names_around_an_error_are_read_from_a_nested_tuple_type_at_once() {
    // A tuple type binds its fields and nothing stands under them, so the walk
    // for the names reads it once. Reading it as a body of its own binders
    // would read it again at every level, and three levels of nesting would
    // take longer than anyone waits.
    let out = main_file(
        "bad = function (n: Nat) -> Nat {\n\
         \x20   t: (a: (b: (c: Nat, d: Nat), e: Nat), f: Nat) = (((n, n), n), n);\n\
         \x20   self(.succ(n))\n\
         };\n",
    );
    let error = only(&out);
    assert_eq!(error.code.to_string(), "LUS5001");
    let shown: Vec<String> = error
        .data
        .iter()
        .filter_map(|(key, value)| match value {
            Data::Str(text) => Some(format!("{key}: {text}")),
            _ => None,
        })
        .collect();
    assert!(
        shown.iter().any(|entry| entry == "call: self(.succ(n))"),
        "{shown:?}"
    );
}

#[test]
fn a_loop_state_of_class_one_used_twice_is_refused() {
    // A state has the class of its type, whatever it was written with, and a
    // `Heap` is counted once in the body as anywhere else (`lang.md` 1.1 and
    // 2.14).
    for state in ["h", "k: Heap = h", "k = h"] {
        let used = state.split(':').next().unwrap_or(state);
        let used = used.split('=').next().unwrap_or(used).trim();
        let out = main_file(&format!(
            "pub extern Heap: 1 Type;\n\
             keep = function (a: Heap, b: Heap) -> (a: Heap, b: Heap) {{ (a, b) }};\n\
             bad = function (h: Heap) -> (a: Heap, b: Heap) {{\n\
             \x20   loop ({state}) unbounded {{ keep(a = {used}, b = {used}) }}\n\
             }};\n"
        ));
        let error = only(&out);
        assert_eq!(error.code.to_string(), "LUS4001", "{state}");
        assert!(
            error.message.contains(&format!("`{used}`")),
            "{}",
            error.message
        );
    }
}
