//! Prophecies (`lang.md` 4.9), from source over the real `std/`: what the
//! checker accepts goes through the kernel, and each misuse is the error the
//! rules name.
//!
//! A `Prophecy` is a token with no part. It is used once: `resolve` takes it
//! and gives the one of the rest, and `end` takes it. `resolve` runs, with a
//! value in the program. A `Prophecy` is objective (`lang.md` 3.8), and an
//! access whose content holds one is not split by part (`lang.md` 3.7).

use lus_core::ids::GlobalId;
use lus_elab::{DiskFiles, Files, ReadError, collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The path the program of a test is read at.
const MAIN: &str = "main.lus";

/// The names of the library a test writes.
const NAMES: &str = "\
prophecy = std.prophecy;
invariant = std.invariant;
(Prophecy) = std.prophecy;
(Name) = std.logical;
(Pointer, Access) = std.memory;
(ThreadId, Bound, Below, Mask, Invariant, Stake) = std.invariant;
";

/// The files of the disk, and one program that is not on it.
struct WithMain {
    text: String,
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match path == MAIN {
            true => Ok(self.text.clone()),
            false => DiskFiles.read(path),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        match path == MAIN {
            true => Some(MAIN.to_string()),
            false => DiskFiles.identity(path),
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// What one program left: the code of each error of the checker, and what
/// the kernel refuses of the program's own definitions when there is none.
struct Out {
    codes: Vec<String>,
    text: String,
    kernel: Vec<String>,
}

/// Checks one program over `std/`, and then its definitions by the kernel.
fn run(text: &str) -> Out {
    let files = WithMain {
        text: format!("{NAMES}{text}"),
    };
    let std = repo_root().join("std");
    with_big_stack(move || {
        let roots = vec![("std".to_string(), std.to_string_lossy().into_owned())];
        let inputs = vec![MAIN.to_string()];
        let mut session = load(&files, &roots, &inputs);
        collect(&mut session);
        let phase_one: Vec<String> = session
            .diagnostics()
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
        let mut run = top::elaborate(&session);
        let mut diagnostics = run.diagnostics().to_vec();
        diagnostics.extend(passes::run(&mut run));
        let codes: Vec<String> = diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect();
        let text = diagnostics
            .iter()
            .map(|diag| diag.message.clone())
            .collect::<Vec<String>>()
            .join("\n");
        if !codes.is_empty() {
            return Out {
                codes,
                text,
                kernel: Vec::new(),
            };
        }
        let own: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| !session.name_of(declared.module).starts_with("std"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        assert!(!own.is_empty(), "the program declares nothing");
        let ctx = run.ctx();
        let cx = ctx.cx();
        let is_some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
        // Each definition named `main` is the `main` of its program
        // (`lang.md` 4.2).
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| ctx.text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let kernel = match lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &own,
            &is_some_value,
            &mains,
        ) {
            Ok(()) => Vec::new(),
            Err(refusals) => refusals
                .iter()
                .map(|refusal| format!("{:?}", refusal.why))
                .collect(),
        };
        Out {
            codes,
            text,
            kernel,
        }
    })
}

/// A program the checker and the kernel accept.
fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new());
}

/// A program with one error, of that code: its message.
fn refused(text: &str, code: &str) -> String {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    out.text
}

/// A prophecy is made, resolved once with a value the program computed, and
/// ended. The type of the function says that the list started with that
/// value.
#[test]
fn a_prophecy_is_made_resolved_and_ended() {
    accepted(
        "\
foresee = function (x: u64)
    -> (y: u64, future: List(u64), rest: List(u64), told: future == .Prepend(y, rest)) {
    (values = future) = prophecy.new(V = u64);
    y = x + 0;
    (rest = later, same = said) = prophecy.resolve(value = y);
    prophecy.end();
    (y, future = future, rest = later, told = said)
};
",
    );
}

/// Each `resolve` takes the `Prophecy` the one before it gave: two of them
/// resolve the first two values, and the list says both.
#[test]
fn two_resolves_in_a_row_take_the_next_two_values() {
    accepted(
        "\
two = function (x: u64, y: u64) -> (
    last: u64,
    future: List(u64),
    rest: List(u64),
    told: future == .Prepend(x, .Prepend(y, rest)),
) {
    (values = future) = prophecy.new(V = u64);
    (same = one) = prophecy.resolve(value = x);
    (rest = later, same = other) = prophecy.resolve(value = y);
    prophecy.end();
    .Reflexivity = other;
    (last = y, future = future, rest = later, told = one)
};
",
    );
}

/// What is said before the `resolve` of what the list starts with holds of
/// the value it is resolved with.
#[test]
fn what_was_said_of_the_first_value_holds_of_the_value_resolved() {
    accepted(
        "\
first = ghost function (values: List(u64)) -> u64 {
    match values {
        .Nil { 0 }
        .Prepend(head, _) { head }
    }
};

kept = function (values: List(u64) = _, got: u64 = _, rest: List(u64) = _, told: values == .Prepend(got, rest))
    -> first(values) == got {
    .Reflexivity = told;
    .Reflexivity
};

foresee = function (x: u64) -> (y: u64, will: ghost u64, same: will == y) {
    (values = future) = prophecy.new(V = u64);
    will: ghost u64 = first(future);
    (same = said) = prophecy.resolve(value = x);
    prophecy.end();
    (y = x, will = will, same = kept(said))
};
",
    );
}

/// One `Prophecy` given to two `resolve` is used twice (LUS4001).
#[test]
fn a_prophecy_resolved_twice_is_a_usage_error() {
    let shown = refused(
        "\
f = function (x: u64) -> (y: u64) {
    (prophecy = seer) = prophecy.new(V = u64);
    (prophecy = one) = prophecy.resolve(value = x, prophecy = seer);
    (prophecy = two) = prophecy.resolve(value = x, prophecy = seer);
    prophecy.end(prophecy = one);
    prophecy.end(prophecy = two);
    (y = x)
};
",
        "LUS4001",
    );
    assert!(shown.contains("`seer` is used more than once"), "{shown}");
}

/// A `Prophecy` left at the `}` is a leak (LUS4001): it is ended.
#[test]
fn a_prophecy_that_is_not_ended_is_a_leak() {
    let shown = refused(
        "\
f = function (x: u64) -> (y: u64) {
    (values = future) = prophecy.new(V = u64);
    (rest = later) = prophecy.resolve(value = x);
    (y = x)
};
",
        "LUS4001",
    );
    assert!(shown.contains("used 0 times"), "{shown}");
}

/// After `end` no `Prophecy` is in scope for a `resolve` (LUS4018).
#[test]
fn a_prophecy_that_ended_is_not_resolved() {
    let shown = refused(
        "\
f = function (x: u64) -> (y: u64) {
    (values = future) = prophecy.new(V = u64);
    prophecy.end();
    (rest = later) = prophecy.resolve(value = x);
    (y = x)
};
",
        "LUS4018",
    );
    assert!(shown.contains("went to `end`"), "{shown}");
}

/// `resolve` takes a value in the program: an erased binder is only
/// mentioned, and this is a use of it (LUS4001).
#[test]
fn a_prophecy_is_not_resolved_with_an_erased_binder() {
    refused(
        "\
f = function (x: ghost u64) -> (y: u64) {
    (values = future) = prophecy.new(V = u64);
    (rest = later) = prophecy.resolve(value = x);
    prophecy.end();
    (y = 1)
};
",
        "LUS4001",
    );
}

/// A value that reads the prophecy is erased, so the prophecy is not
/// resolved with what it says itself (LUS4002).
#[test]
fn a_prophecy_is_not_resolved_with_what_it_says() {
    refused(
        "\
first = ghost function (values: List(u64)) -> u64 {
    match values {
        .Nil { 0 }
        .Prepend(head, _) { head }
    }
};

f = function (x: u64) -> (y: u64) {
    (values = future) = prophecy.new(V = u64);
    (rest = later) = prophecy.resolve(value = first(future));
    prophecy.end();
    (y = x)
};
",
        "LUS4002",
    );
}

/// `resolve` runs, so it does not stand in a tracked function, where every
/// value is erased (LUS4021).
#[test]
fn a_tracked_function_does_not_resolve() {
    let shown = refused(
        "\
f = tracked function (x: u64, name: Name, values: List(u64), seer: Prophecy(name, values))
    -> (rest: List(u64), left: Prophecy(name, rest)) {
    (rest = later, prophecy = left) = prophecy.resolve(value = x, prophecy = seer);
    (rest = later, left = left)
};
",
        "LUS4021",
    );
    assert!(shown.contains("a call of `resolve`"), "{shown}");
}

/// A `Prophecy` has no part, so an access whose content holds one is not
/// split by part (LUS4019).
#[test]
fn an_access_that_holds_a_prophecy_is_not_split() {
    let shown = refused(
        "\
Seer = linear type (name: Name, values: List(u64)) { Seer(n: u64, sight: Prophecy(name, values)) };

half = tracked function (
    name: Name,
    values: List(u64),
    at: Pointer(Seer(name, values)),
    held: ghost Seer(name, values),
    piece: Access(at, held, 1/2),
) -> (piece) { };

both = tracked function (
    name: Name,
    values: List(u64),
    at: Pointer(Seer(name, values)),
    held: ghost Seer(name, values),
    access: Access(at, held),
) -> (access) {
    half(at);
};
",
        "LUS4019",
    );
    assert!(shown.contains("the content holds a `Prophecy`"), "{shown}");
}

/// A `Prophecy` is objective, so it is the content of an invariant that any
/// thread opens, as it is (`lang.md` 3.8).
#[test]
fn a_prophecy_is_the_content_of_an_atomic_invariant() {
    accepted(&kept_in(".Atomic"));
}

/// The content of a `.Local` invariant is any content: it holds a
/// `Prophecy`.
#[test]
fn a_prophecy_is_the_content_of_a_local_invariant() {
    accepted(&kept_in(".Local(thread)"));
}

/// A function that makes an invariant of that kind whose content is a
/// `Prophecy`.
fn kept_in(kind: &str) -> String {
    format!(
        "\
Inside = function (seer: Name, values: List(u64)) -> tracked Type {{
    (sight: Prophecy(seer, values))
}};

keep = tracked function (
    seer: Name,
    values: List(u64),
    thread: ThreadId,
    bound: Bound,
    above: Below(1, bound),
    sight: Prophecy(seer, values),
    mask: Mask(thread, bound),
) -> (name: Name, shared: Invariant(name, Inside(seer, values), {kind}, 1), stake: Stake(name, 1), mask) {{
    (name = made, handle = fact) = invariant.create(
        P = function (name) {{ Inside(seer, values) }},
        Left = function (name) {{ Stake(name, 1) }},
        Kept = (sight: Prophecy(seer, values)),
        kind = {kind},
        level = 1,
        above = above,
        fill = function () {{ }},
    );
    (name = made, shared = fact)
}};
"
    )
}
