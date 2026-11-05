//! Decided holes from source, beside the library, so that the reads go
//! through the real `memory` (`lang.md` 3.1):
//!
//! - two holes with one goal are one proof, whatever scope each was decided
//!   under;
//! - what a definition hands on holds no unknown of the elaborator: a solved
//!   one is replaced by its solution everywhere, and one nothing solved is
//!   LUS2002.

use lus_core::ids::{GlobalId, Lvl};
use lus_core::zonk::{has_unsolved_meta, zonk};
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

/// What a run of one source left: the errors of the elaborator and of the
/// passes, as code and message, and the definitions of the source whose type
/// or body still holds an unknown, solved or not.
struct Left {
    errors: Vec<(String, String)>,
    with_unknowns: Vec<String>,
}

/// Elaborates `text` beside the library and runs the passes over its core.
fn run(text: &str) -> Left {
    let text = text.to_string();
    lus_testkit::with_big_stack(move || {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/one_source_of_the_decided_holes.lus");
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
        let errors: Vec<(String, String)> = run
            .diagnostics()
            .iter()
            .chain(passes.iter())
            .filter(|diag| session.module_of_file(diag.loc.file) == module)
            .map(|diag| (diag.code.to_string(), diag.message.clone()))
            .collect();
        let globals: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| Some(defined.module) == module && !run.failed(defined.item))
            .map(|defined| defined.global)
            .collect();
        let mut with_unknowns = Vec::new();
        for global in globals {
            let ctx = run.ctx_mut();
            let Some(decl) = ctx.cx().signature().global(global).cloned() else {
                continue;
            };
            let name = ctx.text_of(decl.name);
            for term in [Some(decl.ty), decl.body].into_iter().flatten() {
                // A solved unknown comes back as its solution, so a term that
                // holds one is another term once it is written again.
                let open = has_unsolved_meta(ctx.cx(), term).is_some();
                let again = zonk(ctx.cx_mut(), Lvl(0), term);
                if open || again.ok() != Some(term) {
                    with_unknowns.push(name.clone());
                }
            }
        }
        with_unknowns.dedup();
        Left {
            errors,
            with_unknowns,
        }
    })
}

/// The cells of an array summed, as `examples/two_halves_sum_to_whole.lus` writes it: the
/// operators of the loop owe holes, and the read stands between them.
const SUM_OF: &str = "\
memory = std.memory;
(Pointer, Access) = std.memory;

sum_of = function (
    n: Natural,
    items: List(u64),
    values: Pointer(Array(u64, n)),
    long: length(items) == n,
    read: Access(values, items, part = _),
    count: u64,
    count_ok: count == n,
) -> (total: Option(u64), read) {
    loop (i: u64 = 0, total: u64 = 0) {
        .Yes = i < count else {
            .No { (total = .Some(value = total)) }
        };
        .Ok(value = (sum = next)) = add_checked(a = total, b = values[i]) else {
            .Error { (total = .None) }
        };
        self(i = i + 1, total = next)
    }
};
";

#[test]
fn a_loop_that_reads_and_adds_hands_on_no_unknown() {
    let left = run(SUM_OF);
    assert_eq!(left.errors, Vec::<(String, String)>::new());
    assert_eq!(left.with_unknowns, Vec::<String>::new());
}

/// One element read through the access to an array, as `get` of
/// `std/array_list.lus` reads it. The read decides its bound under the scope of the
/// result, and the `_` of `any_bound` is decided one line before, under a
/// scope with one name less: the two are one proof of `NaturalLess(natural(index),
/// length(items))`, and that is what closes `same`.
const GET: &str = "\
(Pointer, Access) = std.memory;

get = function (
    T: free Type,
    n: Natural,
    items: List(T),
    values: Pointer(Array(T, n)),
    long: length(items) == n,
    read: Access(values, items, part = _),
    index: u64,
    in_bounds: index < length(items),
    solid: Solid(T),
) -> (got: T, same: got == nth(items, index, in_bounds), read) {
    any_bound = element_ignores_bound_proof(items, index, in_bounds, _);
    (got = values[index])
};
";

#[test]
fn a_bound_a_read_decides_is_the_hole_of_a_lemma_stated_before_it() {
    let left = run(GET);
    assert_eq!(left.errors, Vec::<(String, String)>::new());
    assert_eq!(left.with_unknowns, Vec::<String>::new());
}

/// A division by a literal owes `NotZero(3)`, a function type: its parameter
/// is a hypothesis read after `small`, which the scope gives
/// (`lang.md` 3.1). The second writes one more name after `small`.
const UNDER_A_PARAMETER: &str = "\
public third = function (x: u16, small: natural(x) < 100) -> u16 { x / 3 };
public padded = function (x: u16, small: natural(x) < 100, pad: u16) -> u16 { x / 3 };
";

#[test]
fn a_goal_of_function_type_is_decided_under_its_parameters() {
    let left = run(UNDER_A_PARAMETER);
    assert_eq!(left.errors, Vec::<(String, String)>::new());
    assert_eq!(left.with_unknowns, Vec::<String>::new());
}

/// Goals of function type with hypotheses the checker makes of the scope: a
/// `Not(Equal)` between two integers, and an `Equal` between two that makes two
/// atoms equal. The parameter of the goal is read after them.
const MADE_BEFORE_THE_PARAMETER: &str = "\
public differ = function (x: u16, y: u16, d: u16, other: x != y, nz: natural(d) != 0) -> u16 {
    x / d
};
public equal = function (x: u16, y: u16, same: x == y, above: 0 < natural(y)) -> u16 { 7 / x };
kept: function (n: Natural, p: n < 3) -> n < 5 = _;
";

#[test]
fn the_hypotheses_the_checker_makes_come_before_the_parameters() {
    let left = run(MADE_BEFORE_THE_PARAMETER);
    assert_eq!(left.errors, Vec::<(String, String)>::new());
    assert_eq!(left.with_unknowns, Vec::<String>::new());
}

/// A goal of function type that its parameter does not give is refused with
/// a counterexample, as any goal is.
#[test]
fn a_goal_of_function_type_that_does_not_hold_is_refused() {
    let left = run("lost: function (n: Natural, p: n < 3) -> n < 2 = _;\n");
    let codes: Vec<&str> = left.errors.iter().map(|(code, _)| code.as_str()).collect();
    assert_eq!(codes, vec!["LUS3001"]);
}

/// A call of closed numbers is its number before any other rule
/// (`lang.md` 3.1): `floored_quotient(5, 0)` is no atom and `natural_total_quotient(7, 2)` no quotient.
#[test]
fn a_call_of_closed_numbers_is_decided_as_its_number() {
    let left = run("\
floor: int_floor(5, 0) == 0 = _;
quotient: div(7, 2) == 3 = _;
truncated: sub(3, 5) == 0 = _;
");
    assert_eq!(left.errors, Vec::<(String, String)>::new());
}

/// A call that no rule of 3.1 reads is read through its definition wherever
/// conversion reduces it, and is an atom only where it is stuck
/// (`lang.md` 3.1). By zero `floored_quotient` has no rule, and on `.NonNegative(y)` it
/// is `.NonNegative(natural_total_quotient(y, 0))`, which is `0`; by a divisor that is no literal it
/// is `.NonNegative` of the quotient. `length(.Prepend(x, l))` is one more than
/// `length(l)`. A function the table names is read through too: `modulo`
/// of `.Negative(p)` is a truncated `truncated_difference`, `natural_product(.Successor(a), b)` is `b` plus a
/// product, and `natural_total_remainder(a, .Successor(m))` is a truncated `truncated_difference` from `m`.
#[test]
fn a_call_no_rule_reads_is_read_through_its_definition_where_it_reduces() {
    let left = run("\
public by_zero = function (y: Natural) -> int_floor(.NonNeg(y), 0) == 0 { _ };
public by_a_term = function (y: Natural, m: Natural) -> int_floor(.NonNeg(y), .Successor(m)) == .NonNeg(div(y, .Successor(m))) { _ };
public one_more = function (x: u64, l: List(u64)) -> length(l) < length(.Prepend(x, l)) { _ };
public left_of_floor = function (p: Natural, m: Natural) -> int_mod(.Neg(p), m) <= m { _ };
public product = function (a: Natural, b: Natural) -> b <= .Successor(a) * b { _ };
public remainder = function (a: Natural, m: Natural) -> rem(a, .Successor(m)) < .Successor(m) { _ };
");
    assert_eq!(left.errors, Vec::<(String, String)>::new());
}

/// A call of a function the table names whose definition waits on an
/// argument that is no constructor is an atom: `floored_quotient(x, 0)` of a
/// variable says nothing of its number.
#[test]
fn a_call_that_is_stuck_is_an_atom() {
    let left = run("public stuck = function (x: Integer) -> int_floor(x, 0) == 0 { _ };\n");
    let codes: Vec<&str> = left.errors.iter().map(|(code, _)| code.as_str()).collect();
    assert_eq!(codes, vec!["LUS3001"]);
}

/// An `Equal` in scope between an integer and a literal says what the number
/// of the integer is (`lang.md` 3.1): the `yes` branch of `==` against a
/// literal knows it, by itself and through another `Equal` of the scope. On a
/// signed type it is `integer` that is known.
#[test]
fn an_integer_that_is_a_literal_has_the_number_of_the_literal() {
    let left = run("\
public direct = function (x: u64) -> u64 {
    match x == 5 {
        .Yes {
            shown: natural(x) == 5 = _;
            x
        }
        .No { x }
    }
};
public through = function (x: u64, y: ghost u64, was: x == y, n: Natural, taken: n == sub(y, 1)) -> u64 {
    match x == 1 {
        .Yes {
            shown: n == 0 = _;
            x
        }
        .No { x }
    }
};
public signed = function (x: i32 = _, same: x == -3) -> integer(x) < 0 { _ };
");
    assert_eq!(left.errors, Vec::<(String, String)>::new());
    assert_eq!(left.with_unknowns, Vec::<String>::new());
}
