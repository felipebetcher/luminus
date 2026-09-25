//! Equal types: the casts of `lang.md` 3.4.
//!
//! A value of type `A` used where `B` is expected, with `A` and `B` the same
//! type former at arguments that differ, is wrapped in `cast` of the prelude
//! and the checker owes one equation for each differing argument. These tests
//! run against the real `std/`, so `Nat`, `add`, `sub`, `Eq` and `cast`
//! are the ones the library defines.

use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{ReportedHole, collect, dump, holes, load, top};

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

/// What one run left: the errors, the core of the file, and every hole the
/// checker looked at.
struct Out {
    diagnostics: Vec<Diagnostic>,
    dump: String,
    holes: Vec<ReportedHole>,
}

impl Out {
    /// The errors as `code message`, which is what a failing test shows.
    fn shown(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    }

    /// The whole run passed.
    fn is_clean(&self) -> bool {
        self.diagnostics.is_empty()
    }

    /// The goal of each hole, in the order they were found.
    fn goals(&self) -> Vec<String> {
        self.holes.iter().map(|hole| hole.goal.clone()).collect()
    }

    /// True when every hole the run met was decided.
    fn all_decided(&self) -> bool {
        !self.holes.is_empty() && self.holes.iter().all(ReportedHole::is_decided)
    }

    /// The only error of the run.
    fn only(&self) -> &Diagnostic {
        assert_eq!(
            self.diagnostics.len(),
            1,
            "expected one error, found {:?}",
            self.shown()
        );
        &self.diagnostics[0]
    }

    /// One data field of the only error, as text.
    fn field(&self, key: &str) -> String {
        let Some((_, value)) = self.only().data.iter().find(|(name, _)| *name == key) else {
            return String::new();
        };
        shown(value)
    }

    /// Every note of the only error, as text.
    fn notes(&self) -> Vec<String> {
        self.only()
            .notes
            .iter()
            .map(|note| note.message.clone())
            .collect()
    }

    /// The body of one definition as the dump writes it.
    fn body(&self, name: &str) -> String {
        let wanted = format!("{name} = ");
        self.dump
            .lines()
            .find_map(|line| line.strip_prefix(wanted.as_str()))
            .unwrap_or_default()
            .to_string()
    }
}

/// One data value as a test reads it.
fn shown(value: &Data) -> String {
    match value {
        Data::Str(text) => text.clone(),
        Data::List(items) => items.iter().map(shown).collect::<Vec<String>>().join(", "),
        Data::Map(entries) => entries
            .iter()
            .map(|(name, value)| format!("{name} = {}", shown(value)))
            .collect::<Vec<String>>()
            .join(", "),
    }
}

/// The two declarations every test below builds on: an indexed type whose two
/// indices are numbers, and a reader of it that names both.
const SPAN: &str = "\
Span = type Span(from: Nat, to: Nat) {
    span(* width: u64);
};

width_of = function (* c: Nat, * d: Nat, * s: Span(c, d)) -> u64 {
    s.width;
};
";

/// One source of a test, elaborated against the real library.
fn run(text: &str) -> Out {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_cast_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        let mut elaboration = top::elaborate(&session);
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        let dump = match session.module_by_name("one_cast_of_a_test") {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        let holes = holes::reported(elaboration.ctx_mut());
        Out {
            diagnostics,
            dump,
            holes,
        }
    })
}

/// The same with the two declarations of [`SPAN`] in front.
fn with_span(text: &str) -> Out {
    run(&format!("{SPAN}{text}"))
}

// ---- one position ------------------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_value_whose_index_differs_by_arithmetic_is_cast() {
    // `add(a, b)` against `add(b, a)` is linear arithmetic (`lang.md` 3.1).
    let out = with_span(
        "\
pub probe = function (* a: Nat, * b: Nat, * s: Span(add(a, b), b)) -> u64 {
    width_of(add(b, a), b, s);
};
",
    );
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(out.goals(), vec!["Eq(Nat, add(a, b), add(b, a))"]);
    assert!(out.all_decided(), "{:?}", out.goals());
    // The family of `lang.md` 3.4 replaces the one argument that differs and
    // keeps the ones after it.
    let body = out.body("probe");
    assert!(body.contains("cast(Nat, add(a, b), add(b, a)"), "{body}");
    assert!(
        body.contains("function (from: Nat) { Span(from, b); }"),
        "{body}"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_cast_is_taken_at_two_positions_left_to_right() {
    // Both indices differ, so there are two families and two equations, and
    // the second family already holds the first replacement (`lang.md` 3.4).
    let out = with_span(
        "\
pub probe = function (* a: Nat, * b: Nat, * s: Span(add(a, b), add(a, b))) -> u64 {
    width_of(add(b, a), add(b, a), s);
};
",
    );
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(
        out.goals(),
        vec![
            "Eq(Nat, add(a, b), add(b, a))",
            "Eq(Nat, add(a, b), add(b, a))",
        ]
    );
    assert!(out.all_decided(), "{:?}", out.goals());
    let body = out.body("probe");
    assert!(
        body.contains("function (from: Nat) { Span(from, add(a, b)); }"),
        "{body}"
    );
    assert!(
        body.contains("function (to: Nat) { Span(add(b, a), to); }"),
        "{body}"
    );
}

// ---- where 3.4 tries nothing -------------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn an_argument_of_type_type_takes_no_cast() {
    // `lang.md` 3.4: never for an argument of type `Type`. The error is the
    // ordinary mismatch, with no equation under it.
    let out = run("\
Box = type Box(T: Type) {
    boxed(* width: u64);
};

open_box = function (* T: Type, * b: Box(T)) -> u64 {
    b.width;
};

pub probe = function (* b: Box(Nat)) -> u64 {
    open_box(Unit, b);
};
");
    assert_eq!(out.only().code.to_string(), "LUS2001", "{:?}", out.shown());
    let notes = out.notes();
    assert!(
        notes
            .iter()
            .any(|note| note.contains("the argument that differs is a `Type`")),
        "{notes:?}"
    );
    assert!(out.goals().is_empty(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: E2"]
fn a_position_a_later_argument_depends_on_takes_no_cast() {
    // The family `function (x) { Room(x, ok); }` is no type, because the type
    // of `ok` mentions the position (`lang.md` 3.4), so the checker tries
    // nothing else and the program writes the `cast` itself.
    let out = run("\
axiom Room: function (n: Nat, ok: Le(n, n)) -> Type;
axiom room_of: function (* n: Nat, * ok: Le(n, n), * r: Room(n, ok)) -> u64;

pub probe = function (
    * a: Nat,
    * b: Nat,
    * one: Le(add(a, b), add(a, b)),
    * two: Le(add(b, a), add(b, a)),
    * r: Room(add(a, b), one),
) -> u64 {
    room_of(add(b, a), two, r);
};
");
    assert_eq!(out.only().code.to_string(), "LUS2001", "{:?}", out.shown());
    let notes = out.notes();
    assert!(
        notes
            .iter()
            .any(|note| note.contains("is no type by itself")
                && note.contains("write the `cast` and its `Family`")),
        "{notes:?}"
    );
    assert!(out.goals().is_empty(), "{:?}", out.goals());
}

#[test]
#[ignore = "LATER: E2"]
fn a_tuple_type_and_a_function_type_are_compared_as_they_are() {
    // `lang.md` 3.4: neither is a type former applied to arguments, so the
    // error is the ordinary mismatch.
    let tuple = run("\
pub probe = function (* a: u64) -> tuple (* one: u64, * two: Nat) {
    (a, a);
};
");
    assert_eq!(
        tuple.only().code.to_string(),
        "LUS2001",
        "{:?}",
        tuple.shown()
    );
    assert!(tuple.notes().is_empty(), "{:?}", tuple.notes());
    let function = run("\
axiom take: function (f: function (n: Nat) -> Nat) -> u64;

pub probe = function (* g: function (n: Nat) -> u64) -> u64 {
    take(g);
};
");
    assert_eq!(
        function.only().code.to_string(),
        "LUS2001",
        "{:?}",
        function.shown()
    );
    assert!(function.notes().is_empty(), "{:?}", function.notes());
}

// ---- an equation that does not hold ------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn an_equation_the_checker_refutes_is_the_mismatch_with_the_counterexample() {
    // `a` and `succ(a)` are never equal, so the cast fails and the error is
    // the ordinary LUS2001 with the equation and what LUS3001 shows.
    let out = with_span(
        "\
pub probe = function (* a: Nat, * s: Span(a, a)) -> u64 {
    width_of(succ(a), a, s);
};
",
    );
    assert_eq!(out.only().code.to_string(), "LUS2001", "{:?}", out.shown());
    // The data of LUS2001 stay what they are.
    assert!(
        out.field("expected").contains("Span(succ(a), a)"),
        "{}",
        out.field("expected")
    );
    assert!(
        out.field("found").contains("Span(a, a)"),
        "{}",
        out.field("found")
    );
    let notes = out.notes();
    assert!(
        notes.iter().any(
            |note| note.contains("the equation section 3.4 could not prove")
                && note.contains("Eq(Nat, a, succ(a))")
        ),
        "{notes:?}"
    );
    assert!(
        notes.iter().any(|note| note.starts_with("counterexample:")),
        "{notes:?}"
    );
}

// ---- the cast a later argument makes possible --------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_cast_waits_for_the_argument_that_fixes_the_type() {
    // The type of the first argument holds the unknown `n`, which the second
    // argument fixes. 3.4 runs only on two types that are fully known
    // (`lang.md` 3.4), so the cast waits for it.
    let out = run("\
axiom Room: function (n: Nat) -> Type;
axiom Tag: function (n: Nat) -> Type;
axiom probe: function (n: Nat, r: Room(add(n, zero)), t: Tag(n)) -> u64;

pub use_it = function (* a: Nat, * r: Room(a), * t: Tag(a)) -> u64 {
    probe(r, t);
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(out.goals(), vec!["Eq(Nat, a, add(a, 0))"]);
    assert!(out.all_decided(), "{:?}", out.goals());
    let body = out.body("use_it");
    assert!(body.contains("cast(Nat, a, add(a, 0)"), "{body}");
}

// ---- what a cast costs at runtime --------------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_cast_around_an_owned_value_is_one_use_of_it() {
    // The `value` parameter of `cast` is `1`, so the value inside a cast is
    // used exactly once and the usage pass is happy (`lang.md` 1.2 and 3.4).
    let out = with_span(
        "\
axiom Held: function (n: Nat) -> Type;
axiom hold: function (* n: Nat, 1 h: Held(n)) -> u64;

pub probe = function (* a: Nat, * b: Nat, 1 h: Held(add(a, b))) -> u64 {
    hold(add(b, a), h);
};
",
    );
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert!(out.body("probe").contains("cast("), "{}", out.body("probe"));
}

// ---- 3.4 runs on a value however it is written -------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_call_used_as_a_value_is_cast() {
    // `lang.md` 3.4 puts no condition on the form of the value: the whole call
    // is what the cast wraps, exactly as a name bound to it would be.
    let out = with_span(
        "\
make2 = function (* c: Nat, * d: Nat, * w: u64) -> Span(add(c, d), d) {
    span(w);
};

pub probe = function (* a: Nat, * b: Nat, * w: u64) -> u64 {
    width_of(add(b, a), b, make2(a, b, w));
};
",
    );
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(out.goals(), vec!["Eq(Nat, add(a, b), add(b, a))"]);
    assert!(out.all_decided(), "{:?}", out.goals());
    assert!(
        out.body("probe").contains("cast(Nat, add(a, b), add(b, a)"),
        "{}",
        out.body("probe")
    );
}

#[test]
#[ignore = "LATER: E2"]
fn a_match_used_as_a_value_is_cast() {
    // The motive says `Span(a, b)` and the place asks for `Span(b, a)`, so the
    // cast goes around the whole `match` (`lang.md` 3.4).
    let out = with_span(
        "\
pub probe = function (* a: Nat, * b: Nat, same: Eq(Nat, a, b), * s: Span(a, b)) -> u64 {
    width_of(b, a, match same as x return Span(a, b) { refl => s, });
};
",
    );
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(out.goals(), vec!["Eq(Nat, a, b)", "Eq(Nat, b, a)"]);
    assert!(out.all_decided(), "{:?}", out.goals());
    assert!(out.body("probe").contains("cast("), "{}", out.body("probe"));
}

#[test]
#[ignore = "LATER: E2"]
fn a_constructor_call_is_cast() {
    // `refl` gives `Eq(Nat, a, a)` where `Eq(Nat, a, b)` is asked for, and the
    // hypothesis makes the two indices equal (`lang.md` 3.2 and 3.4).
    let out = run("\
pub probe = function (* a: Nat, * b: Nat, same: Eq(Nat, a, b)) -> Eq(Nat, a, b) {
    refl;
};
");
    assert!(out.is_clean(), "{:#?}", out.shown());
    assert_eq!(out.goals(), vec!["Eq(Nat, a, b)"]);
    assert!(out.all_decided(), "{:?}", out.goals());
    assert!(out.body("probe").contains("cast("), "{}", out.body("probe"));
}

// ---- the first error of a definition -----------------------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_cast_that_stands_before_an_error_is_the_error() {
    // A definition gives the first error in it (`lang.md` section 8). The
    // verdict on a cast comes at the end of the definition, and the unknown
    // name on the next line must not take its place.
    let out = with_span(
        "\
pub probe = function (* a: Nat, * s: Span(a, a)) -> u64 {
    w = width_of(succ(a), a, s);
    no_such_name(w);
};
",
    );
    assert_eq!(out.only().code.to_string(), "LUS2001", "{:?}", out.shown());
    let notes = out.notes();
    assert!(
        notes.iter().any(
            |note| note.contains("the equation section 3.4 could not prove")
                && note.contains("Eq(Nat, a, succ(a))")
        ),
        "{notes:?}"
    );
    assert!(
        notes.iter().any(|note| note.starts_with("counterexample:")),
        "{notes:?}"
    );
}

#[test]
#[ignore = "LATER: E2"]
fn an_error_before_a_cast_is_the_error() {
    // The other way round: the unknown name stands first, so it is the one
    // error of the definition (`lang.md` section 8).
    let out = with_span(
        "\
pub probe = function (* a: Nat, * s: Span(a, a)) -> u64 {
    w = no_such_name(a);
    width_of(succ(a), a, s);
};
",
    );
    assert_eq!(out.only().code.to_string(), "LUS1004", "{:?}", out.shown());
}

// ---- nothing is owed where the checker tries nothing -------------------------

#[test]
#[ignore = "LATER: E2"]
fn a_later_position_that_takes_no_cast_leaves_no_equation_behind() {
    // The first index differs by arithmetic and the second is a `Type`, which
    // takes no cast (`lang.md` 3.4). The checker tries nothing else, so it
    // must not owe the equation of the first position either: a refuted one
    // would report a cast that was never made.
    let out = run("\
Box = type Box(n: Nat, T: Type) {
    boxed(* width: u64);
};

open_box = function (* n: Nat, * T: Type, * b: Box(n, T)) -> u64 {
    b.width;
};

pub probe = function (* a: Nat, * b: Box(succ(a), Nat)) -> u64 {
    open_box(a, u64, b);
};
");
    assert_eq!(out.only().code.to_string(), "LUS2001", "{:?}", out.shown());
    let notes = out.notes();
    assert!(
        notes
            .iter()
            .any(|note| note.contains("the argument that differs is a `Type`")),
        "{notes:?}"
    );
    assert!(out.goals().is_empty(), "{:?}", out.goals());
}
