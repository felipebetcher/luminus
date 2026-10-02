//! Memory where an address is a value (`lang.md` 2.10, 2.11 and 4.6), from
//! source: the literals of a `Part`, `.ref` and `.deref`, a local with an
//! address, a read and a write through an address, forgetting, a string
//! literal, and an access found by an address that is proved the one asked.
//!
//! Every test runs over one small library, written here under the paths the
//! checker knows its names by: `std.prelude`, `std.machine`, `std.memory`
//! and `std.effects`, each with the declarations of the library that the
//! programs need, as the library writes them.
//!
//! A program that passes leaves the dump of its core beside this file, and
//! a program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

mod elab_lib;

use std::path::PathBuf;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_testkit::{repo_root, snapshot};

/// The prelude, as the library writes it.
const PRELUDE: &str = "\
pub Unit = * type { pub Unit };
pub Empty = type { };
pub Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
pub Eq = type (T: Type, left: T, right: T) {
    pub Refl: Self(left, left),
};
pub sym = function (T: Type, a: T, b: T, eq: Eq(a, b)) -> Eq(b, a) {
    match eq {
        .Refl { .Refl }
    }
};
pub trans = function (T: Type, a: T, b: T, c: T, ab: Eq(a, b), bc: Eq(b, c)) -> Eq(a, c) {
    match bc {
        .Refl { ab }
    }
};
pub cong = function (
    A: Type,
    B: Type,
    f: 0 function (x: A) -> B,
    a: A,
    b: A,
    eq: Eq(a, b),
) -> Eq(f(a), f(b)) {
    match eq {
        .Refl { .Refl }
    }
};
pub cast = function (
    T: Type,
    from: 0 T,
    to: 0 T,
    Family: function (x: T) -> Type,
    value: Family(from),
    eq: Eq(from, to),
) -> Family(to) {
    match eq {
        .Refl { value }
    }
};
pub Option = type (T: Type) {
    pub None,
    pub Some(value: T),
};
pub Nat = type {
    pub Zero,
    pub Succ(pred: Self),
};
pub Content = 0 type (T: Type) {
    pub Uninit,
    pub Init(value: T),
};
pub Full = 0 type (T: Type, content: Content(T)) {
    pub Full(value: T): Self(.Init(value)),
};
";

/// The machine: `u64`, and a resource of one word.
const MACHINE: &str = "\
pub extern u64: * Type;
pub extern nat: function (x: u64) -> Nat;
";

/// `memory.lus`, as far as the programs go.
const MEMORY: &str = "\
pub extern Ref: function (T: Type) -> * Type;
pub extern Part: 0 Type;
pub extern Access: function (T: Type, at: Ref(T), content: Content(T), part: Part = 1)
    -> tracked Type;
pub extern Frozen: function (T: Type, at: Ref(T), content: Content(T)) -> 0 Type;
pub extern Shell: function (T: Type, at: Ref(T), content: Content(T), part: Part = 1)
    -> tracked Type;
pub extern read: function (
    T: * Type,
    at: Ref(T),
    content: Content(T),
    part: Part,
    full: Full(content),
    access: Access(at, content, part),
) -> (got: T, same: Eq(.Init(got), content), access);
pub extern move_out: function (
    T: 1 Type,
    at: Ref(T),
    content: Content(T),
    full: Full(content),
    access: Access(at, content),
) -> (got: T, same: Eq(.Init(got), content), access: Access(at, .Uninit));
pub extern write: function (T: 1 Type, at: Ref(T), access: Access(at, .Uninit), value: T)
    -> (access: Access(at, value));
pub extern set: function (
    T: * Type,
    at: Ref(T),
    content: Content(T),
    access: Access(at, content),
    value: T,
) -> (access: Access(at, value));
pub extern Region: 0 Type;
pub extern heap: Region;
pub extern Heap: tracked Type;
pub extern Alloc: function (T: Type, at: Ref(T), by: Region = heap, part: Part = 1)
    -> tracked Type;
pub extern alloc: function (T: 1 Type, state: Heap)
    -> (state, made: Option((at: Ref(T), access: Access(at, .Uninit), alloc: Alloc(at))));
pub extern free: function (
    T: 1 Type,
    state: Heap,
    at: Ref(T),
    access: Access(at, .Uninit),
    alloc: Alloc(at),
) -> (state);
pub extern forget: tracked function (
    T: * Type,
    at: Ref(T),
    content: Content(T),
    access: Access(at, content),
) -> (access: Access(at, .Uninit));
pub extern freeze: tracked function (
    T: Type,
    at: Ref(T),
    content: Content(T),
    part: Part,
    access: Access(at, content, part),
) -> Frozen(at, content);
";

/// `effects.lus`, as far as the programs go, and a resource of one word.
const EFFECTS: &str = "\
(Ref, Part, Access, Frozen) = std.memory;
pub extern Host: tracked Type;
pub extern Str: * Type;
pub extern puts: function (
    host: Host,
    text: Ref(Str),
    bytes: 0 Str,
    part: Part,
    read: Access(text, bytes, part),
) -> (host, read);
pub extern named: function (text: Ref(Str), bytes: 0 Str, frozen: Frozen(text, bytes)) -> u64;
pub extern Thread: 1 Type;
pub extern join: function (thread: Thread) -> u64;
";

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Ref, Part, Access, Alloc, Frozen, Heap) = std.memory;
(Host, Str, puts, named, Thread, join) = std.effects;
";

/// What one run left.
struct Out {
    /// The code of each error, the ones of the elaborator and then the ones
    /// of the passes over the core.
    codes: Vec<String>,
    /// The errors as a reader sees them, in the same order.
    text: String,
    /// The dump of the core of `main.lus`.
    dump: String,
}

/// Elaborates one file over the library and runs the passes over its core.
fn run(text: &str) -> Out {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/effects.lus", EFFECTS),
        ("main.lus", &main),
    ]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    Out {
        codes: diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect(),
        text: diagnostics
            .iter()
            .map(|diag| render_text(diag, &session.sources))
            .collect::<Vec<String>>()
            .join("\n"),
        dump,
    }
}

/// Where the snapshots of this file live.
fn snapshot_path(name: &str) -> PathBuf {
    repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots/elab_tokens_cells")
        .join(name)
}

/// A program that elaborates and that every pass accepts. Its core is the
/// snapshot `name.core`.
fn accepted(name: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.core")), &out.dump);
    out
}

/// A program with one error, of that code. What the error prints is the
/// snapshot `name.txt`.
fn refused(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.txt")), &out.text);
    out
}

// ---- what passes ----------------------------------------------------------------

/// A local whose `.ref` is taken is a cell of the frame from its binding
/// (`lang.md` 2.10): `mut x.ref.deref = 7;` writes through its address, the
/// read by name reads through the same access, and the cell ends at the `}`.
#[test]
fn a_local_with_an_address_is_written_through_it_and_read_by_name() {
    let out = accepted(
        "a_local_with_an_address_is_written_through_it_and_read_by_name",
        "pub demo = function () -> u64 {\n\
         \x20   x: u64 = 1;\n\
         \x20   p = x.ref;\n\
         \x20   mut p.deref = 7;\n\
         \x20   x\n\
         };\n",
    );
    assert!(out.dump.contains("cell("), "{}", out.dump);
    assert!(out.dump.contains("end("), "{}", out.dump);
}

/// Two locals are swapped through their addresses by a function that takes
/// two addresses and two accesses (`lang.md` 2.10). Each read of `swap`
/// finds its access by its address, and the caller gives each local its
/// own: the address chooses the candidate.
#[test]
fn two_locals_are_swapped_through_their_addresses() {
    let out = accepted(
        "two_locals_are_swapped_through_their_addresses",
        "pub swap = function (a: Ref(u64), b: Ref(u64), x: 0 u64, y: 0 u64, left: Access(a, x), right: Access(b, y))\n\
         \x20   -> (left: Access(a, y), right: Access(b, x)) {\n\
         \x20   first = a.deref;\n\
         \x20   second = b.deref;\n\
         \x20   mut a.deref = second;\n\
         \x20   mut b.deref = first;\n\
         };\n\
         pub demo = function () -> u64 {\n\
         \x20   one: u64 = 1;\n\
         \x20   two: u64 = 2;\n\
         \x20   swap(a = one.ref, b = two.ref);\n\
         \x20   one\n\
         };\n",
    );
    assert!(
        out.dump.contains("swap(one'1.ref, two'1.ref, 1, 2,"),
        "{}",
        out.dump
    );
}

/// `alloc` gives an address, its access, empty, and its `Alloc`; a write
/// fills the cell, a read copies the value out, and `free` takes the three
/// back (`lang.md` 2.10 and 4.2). `free` asks the cell `.Uninit` and it
/// holds a `u64`, of class `*`: the content is forgotten in front.
#[test]
fn a_cell_is_allocated_written_read_and_freed() {
    let out = accepted(
        "a_cell_is_allocated_written_read_and_freed",
        "pub demo = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = cell)) = memory.alloc(T = u64).made else {\n\
         \x20       .None { (got = 0) }\n\
         \x20   };\n\
         \x20   mut cell.deref = 7;\n\
         \x20   seven = cell.deref;\n\
         \x20   memory.free(at = cell);\n\
         \x20   (got = seven)\n\
         };\n",
    );
    assert!(
        out.dump.contains("= forget(u64, cell, Init(u64, 7),"),
        "{}",
        out.dump
    );
}

/// Reading is knowing (`lang.md` 2.10): the value a read binds is the
/// content read, by conversion, so `.Refl` proves that it is what was
/// written, with no lemma.
#[test]
fn a_value_read_is_the_content_by_conversion() {
    let out = accepted(
        "a_value_read_is_the_content_by_conversion",
        "pub known = function () -> (got: u64, same: Eq(got, 7)) {\n\
         \x20   x: u64 = 7;\n\
         \x20   p = x.ref;\n\
         \x20   value = p.deref;\n\
         \x20   (got = value, same = .Refl)\n\
         };\n",
    );
    assert!(out.dump.contains("(value, Refl(u64, 7))"), "{}", out.dump);
}

/// A write over a content of class `*` is a call of `set`, and a cell that
/// holds one is freed as it is: the search writes `forget` in front of the
/// `free` that asks it empty (`lang.md` 2.10).
#[test]
fn a_copyable_content_is_written_over_and_forgotten() {
    let out = accepted(
        "a_copyable_content_is_written_over_and_forgotten",
        "pub demo = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = cell)) = memory.alloc(T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   mut cell.deref = 7;\n\
         \x20   mut cell.deref = 8;\n\
         \x20   memory.free(at = cell);\n\
         };\n",
    );
    assert!(
        out.dump.contains("set(u64, cell, Init(u64, 7),"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("= forget(u64, cell, Init(u64, 8),"),
        "{}",
        out.dump
    );
}

/// A function gives the address of its local: only the address leaves, and
/// the cell ended at the `}` (`lang.md` 2.10).
#[test]
fn a_function_returns_the_address_of_its_local() {
    let out = accepted(
        "a_function_returns_the_address_of_its_local",
        "pub dangling = function () -> (at: Ref(u64)) {\n\
         \x20   x: u64 = 1;\n\
         \x20   (at = x.ref)\n\
         };\n",
    );
    assert!(
        out.dump.contains("end(x'1.frame, x'2.access); (x'1.ref)"),
        "{}",
        out.dump
    );
}

/// `1/2` where a `Part` is expected is one literal and no operator, so it
/// stands in a type (`lang.md` 2.11).
#[test]
fn a_part_literal_stands_in_a_signature() {
    let out = accepted(
        "a_part_literal_stands_in_a_signature",
        "pub half = function (at: Ref(u64), x: 0 u64, read: Access(at, x, 1/2)) -> (read) { };\n",
    );
    assert!(
        out.dump.contains("Access(u64, at, Init(u64, x), 1/2)"),
        "{}",
        out.dump
    );
}

/// A string literal is a `Ref(Str)`, and `Frozen(literal, bytes)` holds of
/// it (`lang.md` 2.11): the fact is in scope where the literal stands, and
/// a function that asks it finds it.
#[test]
fn a_string_literal_comes_with_its_frozen() {
    let out = accepted(
        "a_string_literal_comes_with_its_frozen",
        "pub text = function () -> u64 {\n\
         \x20   named(text = \"hello\")\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("Frozen(Str, \"hello\", Init(Str, \"hello\"))"),
        "{}",
        out.dump
    );
}

/// An access is found at an address that an `Eq` in scope proves the one
/// asked (`lang.md` 4.6): the token is cast along the proof, and cast back
/// where the result asks it at its own address.
#[test]
fn an_access_is_found_at_an_address_proved_the_same() {
    let out = accepted(
        "an_access_is_found_at_an_address_proved_the_same",
        "pub through = function (p: Ref(u64), q: Ref(u64), x: 0 u64, same: Eq(q, p), access: Access(p, x))\n\
         \x20   -> (got: u64, access: Access(p, x)) {\n\
         \x20   value = q.deref;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("cast(Ref(u64), p, q,"), "{}", out.dump);
    assert!(out.dump.contains("cast(Ref(u64), q, p,"), "{}", out.dump);
}

// ---- what is refused ------------------------------------------------------------

/// A `Ref` that outlives its cell is a word nobody can use (`lang.md`
/// 2.10): the access ended with the cell, so a read through the address a
/// function gave of its local finds none.
#[test]
fn the_address_of_a_local_that_ended_reads_nothing() {
    let out = refused(
        "the_address_of_a_local_that_ended_reads_nothing",
        "LUS4018",
        "pub dangling = function () -> (at: Ref(u64)) {\n\
         \x20   x: u64 = 1;\n\
         \x20   (at = x.ref)\n\
         };\n\
         pub caller = function () -> u64 {\n\
         \x20   (at = p) = dangling();\n\
         \x20   p.deref\n\
         };\n",
    );
    assert!(
        out.text.contains("no `memory.Access(p, _, _)` is in scope"),
        "{}",
        out.text
    );
}

/// A read through the `Frozen` of a string literal is a move of the
/// checker that is not built: `puts` asks an access that it gives back, and
/// only the fact is in scope (`lang.md` 4.6).
#[test]
fn a_read_through_the_frozen_of_a_literal_is_not_built() {
    let out = refused(
        "a_read_through_the_frozen_of_a_literal_is_not_built",
        "LUS9001",
        "pub say = function (host: Host) -> (host) {\n\
         \x20   puts(text = \"hello\");\n\
         };\n",
    );
    assert!(
        out.text.contains("reading through a `Frozen`"),
        "{}",
        out.text
    );
}

/// A read of a cell that nothing wrote is LUS4005 (`lang.md` 2.10).
#[test]
fn a_read_of_an_empty_cell_is_refused() {
    let out = refused(
        "a_read_of_an_empty_cell_is_refused",
        "LUS4005",
        "pub empty = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = cell)) = memory.alloc(T = u64).made else {\n\
         \x20       .None { (got = 0) }\n\
         \x20   };\n\
         \x20   seven = cell.deref;\n\
         \x20   memory.free(at = cell);\n\
         \x20   (got = seven)\n\
         };\n",
    );
    assert!(out.text.contains("`cell.deref` is uninit"), "{}", out.text);
}

/// After `free` there is no access to the cell: a read is LUS4018, and the
/// error says where the access went (`lang.md` 2.10 and 4.6).
#[test]
fn a_read_after_free_is_refused() {
    let out = refused(
        "a_read_after_free_is_refused",
        "LUS4018",
        "pub after = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = cell)) = memory.alloc(T = u64).made else {\n\
         \x20       .None { (got = 0) }\n\
         \x20   };\n\
         \x20   mut cell.deref = 7;\n\
         \x20   memory.free(at = cell);\n\
         \x20   seven = cell.deref;\n\
         \x20   (got = seven)\n\
         };\n",
    );
    assert!(
        out.text.contains("went to `free` at line 9"),
        "{}",
        out.text
    );
}

/// A second `free` finds no access either (LUS4018).
#[test]
fn a_double_free_is_refused() {
    let out = refused(
        "a_double_free_is_refused",
        "LUS4018",
        "pub twice = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = cell)) = memory.alloc(T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   memory.free(at = cell);\n\
         \x20   memory.free(at = cell);\n\
         };\n",
    );
    assert!(
        out.text.contains("went to `free` at line 8"),
        "{}",
        out.text
    );
}

/// An `Alloc` is used once: a cell that nothing frees leaves it at the `}`,
/// which the count refuses (LUS4001).
#[test]
fn an_alloc_left_at_the_end_is_refused() {
    let out = refused(
        "an_alloc_left_at_the_end_is_refused",
        "LUS4001",
        "pub left = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = cell)) = memory.alloc(T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   mut cell.deref = 7;\n\
         };\n",
    );
    assert!(out.text.contains("alloc` is a token"), "{}", out.text);
}

/// `.ref` of what is no place is LUS2038: a call has no address.
#[test]
fn the_address_of_a_call_is_refused() {
    let out = refused(
        "the_address_of_a_call_is_refused",
        "LUS2038",
        "pub call = function (thread: Thread) -> Ref(u64) {\n\
         \x20   join(thread).ref\n\
         };\n",
    );
    assert!(
        out.text.contains("keep the value in a variable first"),
        "{}",
        out.text
    );
}

/// A part written with a zero is LUS2039 (`lang.md` 2.11).
#[test]
fn a_part_written_with_a_zero_is_refused() {
    let out = refused(
        "a_part_written_with_a_zero_is_refused",
        "LUS2039",
        "pub zero = function (at: Ref(u64), x: 0 u64, read: Access(at, x, 0/2)) -> (read) { };\n",
    );
    assert!(out.text.contains("`0/2` is no part"), "{}", out.text);
}

/// Where no candidate is proved at the address that is asked and one is
/// not proved apart from it, the search stops with the two addresses and
/// the counterexample of the arithmetic (LUS4008, `lang.md` 4.6). `slot`
/// is a declared function of a test: an address that depends on a number.
#[test]
fn two_addresses_neither_the_same_nor_apart_are_refused() {
    let out = refused(
        "two_addresses_neither_the_same_nor_apart_are_refused",
        "LUS4008",
        "pub extern slot: function (base: Ref(u64), i: Nat) -> Ref(u64);\n\
         pub other = function (base: Ref(u64), i: u64, j: u64, x: 0 u64, access: Access(slot(base, i = nat(i)), x))\n\
         \x20   -> (got: u64, access: Access(slot(base, i = nat(i)), x)) {\n\
         \x20   q = slot(base, i = nat(j));\n\
         \x20   value = q.deref;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.text.contains("`nat(i) = 0`, `nat(j) = 1`"),
        "{}",
        out.text
    );
}

/// The cell of a local ends at the `}` of its scope, where its access has
/// to be whole and in scope (LUS4019, `lang.md` 2.10): `freeze` took it.
#[test]
fn the_end_of_a_local_whose_access_went_away_is_refused() {
    let out = refused(
        "the_end_of_a_local_whose_access_went_away_is_refused",
        "LUS4019",
        "pub gone = function () -> u64 {\n\
         \x20   x: u64 = 1;\n\
         \x20   memory.freeze(at = x.ref);\n\
         \x20   3\n\
         };\n",
    );
    assert!(
        out.text.contains("went to `freeze` at line 6"),
        "{}",
        out.text
    );
}

/// A write over a full content of class `1` would drop it (LUS4006,
/// `lang.md` 2.10).
#[test]
fn a_write_over_a_value_used_once_is_refused() {
    let out = refused(
        "a_write_over_a_value_used_once_is_refused",
        "LUS4006",
        "pub drop = function (cell: Ref(Thread), old: 0 Thread, access: Access(cell, old), thread: Thread)\n\
         \x20   -> (access: Access(cell, thread)) {\n\
         \x20   mut cell.deref = thread;\n\
         };\n",
    );
    assert!(out.text.contains("it cannot be dropped"), "{}", out.text);
}

/// A field step goes through a `Ref` (`lang.md` 2.10): `p.x` is the cell of
/// the field `x` inside the cell `p` points to, and its read asks the
/// access to that cell. The access to the record is cut by field, and
/// mended where the result asks it.
#[test]
fn a_field_through_an_address_is_read_through_a_cut() {
    let out = accepted(
        "a_field_through_an_address_is_read_through_a_cut",
        "Point = type { Point(x: u64, y: u64) };\n\
         get = function (p: Ref(Point), old: 0 Point, access: Access(p, old)) -> (got: u64, access) {\n\
         \x20   value = p.x;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("= cut(access)"), "{}", out.dump);
    assert!(
        out.dump.contains("= mend(Init(Point, old),"),
        "{}",
        out.dump
    );
}
