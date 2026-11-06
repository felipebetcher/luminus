//! Memory where an address is a value (`lang.md` 2.10, 2.11 and 4.6), from
//! source: the literals of a `Part`, `.pointer` and `.dereference`, a local with an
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

use crate::elab_lib;
use std::path::PathBuf;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_testkit::{repo_root, snapshot};

/// The prelude, as the library writes it.
const PRELUDE: &str = "\
public Unit = free type { public Unit };
public Empty = type { };
public Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
public Equal = type (T: Type = _, left: T, right: T) {
    public Reflexivity: Self(left, left),
};
public sym = function (T: Type = _, a: T = _, b: T = _, equal: a == b) -> b == a {
    match equal {
        .Reflexivity { .Reflexivity }
    }
};
public trans = function (T: Type = _, a: T = _, b: T = _, c: T = _, ab: a == b, bc: b == c) -> a == c {
    match bc {
        .Reflexivity { ab }
    }
};
public cong = function (
    A: Type = _,
    B: Type = _,
    f: ghost function (x: A) -> B,
    a: A = _,
    b: A = _,
    equal: a == b,
) -> f(a) == f(b) {
    match equal {
        .Reflexivity { .Reflexivity }
    }
};
public cast = function (
    T: Type,
    from: ghost T,
    to: ghost T,
    Family: function (x: T) -> Type,
    value: Family(from),
    equal: from == to,
) -> Family(to) {
    match equal {
        .Reflexivity { value }
    }
};
public Option = type (T: Type) {
    public None,
    public Some(value: T),
};
public Natural = type {
    public Zero,
    public Successor(predecessor: Self),
};
public List = ghost type (T: Type) {
    public Nil,
    public Prepend(head: T, tail: Self(T)),
};
public Content = ghost type (T: Type) {
    public Uninitialized,
    public Initialized(value: T),
};
public Trivial = ghost type { public Trivial };
public Filled = function (T: Type = _, value: T) -> ghost Type { Trivial };
public Full = ghost type (T: Type = _, content: Content(T)) {
    public Full(value: T = _, filled: Filled(value)): Self(.Initialized(value)),
};
";

/// The machine: `u64`, and a resource of one word.
const MACHINE: &str = crate::machine!(
    "\
public external natural: function (width: Width = _, x: MachineInteger(.Unsigned, width)) -> Natural;
"
);

/// `memory.lus`, as far as the programs go.
const MEMORY: &str = "\
public external Pointer: function (T: Type) -> free Type;
public Above = ghost type { Last(n: Natural), More(n: Natural, rest: Self) };
public Part = ghost type { Whole(n: Natural), Fraction(whole: Natural, rest: Above) };
public external Access: function (T: Type = _, at: Pointer(T), content: Content(T), part: Part = 1)
    -> tracked Type;
public external Frozen: function (T: Type = _, at: Pointer(T), content: Content(T)) -> ghost Type;
public Piece = ghost type { public Piece(T: tracked Type = _, token: ghost T) };
public external Shell: function (T: Type = _, at: Pointer(T), content: Content(T), part: Part = 1, taken: List(Piece) = .Nil)
    -> tracked Type;
public external read: function (
    T: free Type,
    at: Pointer(T),
    content: Content(T),
    part: Part,
    full: Full(content),
    access: Access(at, content, part),
) -> (got: T, same: .Initialized(got) == content, access);
public external move_out: function (
    T: linear Type,
    at: Pointer(T),
    content: Content(T),
    full: Full(content),
    access: Access(at, content),
) -> (got: T, same: .Initialized(got) == content, access: Access(at, .Uninitialized));
public external write: function (T: linear Type, at: Pointer(T), access: Access(at, .Uninitialized), value: T)
    -> (access: Access(at, value));
public external Region: ghost Type;
public external heap: Region;
public external Heap: tracked Type;
public external Allocation: function (T: Type = _, at: Pointer(T), by: Region = heap, part: Part = 1)
    -> tracked Type;
public external allocate: function (T: linear Type, state: Heap)
    -> (state, made: Option((at: Pointer(T), access: Access(at, .Uninitialized), allocation: Allocation(at))));
public external deallocate: function (
    T: linear Type,
    state: Heap,
    at: Pointer(T),
    access: Access(at, .Uninitialized),
    allocation: Allocation(at),
) -> (state);
public external forget: tracked function (
    T: free Type,
    at: Pointer(T),
    content: Content(T),
    access: Access(at, content),
) -> (access: Access(at, .Uninitialized));
public external freeze: tracked function (
    T: Type,
    at: Pointer(T),
    content: Content(T),
    part: Part,
    access: Access(at, content, part),
) -> Frozen(at, content);
";

/// `effects.lus`, as far as the programs go, and a resource of one word.
const EFFECTS: &str = "\
(Pointer, Part, Access, Frozen) = std.memory;
public external Host: tracked Type;
public external Text: free Type;
public external puts: function (
    host: Host,
    text: Pointer(Text),
    bytes: ghost Text,
    part: Part,
    read: Access(text, bytes, part),
) -> (host, read);
public external named: function (text: Pointer(Text), bytes: ghost Text, frozen: Frozen(text, bytes)) -> u64;
public external Thread: linear Type;
public external join: function (thread: Thread) -> u64;
";

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Pointer, Part, Access, Allocation, Frozen, Heap) = std.memory;
(Host, Text, puts, named, Thread, join) = std.effects;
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

/// A local whose `.pointer` is taken is a cell of the frame from its binding
/// (`lang.md` 2.10): `mutable x.pointer.dereference = 7;` writes through its address, the
/// read by name reads through the same access, and the cell ends at the `}`.
#[test]
fn a_local_with_an_address_is_written_through_it_and_read_by_name() {
    let out = accepted(
        "a_local_with_an_address_is_written_through_it_and_read_by_name",
        "public demo = function () -> u64 {\n\
         \x20   x: u64 = 1;\n\
         \x20   p = x.pointer;\n\
         \x20   mutable p.dereference = 7;\n\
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
        "public swap = function (a: Pointer(u64), b: Pointer(u64), x: ghost u64, y: ghost u64, left: Access(a, x), right: Access(b, y))\n\
         \x20   -> (left: Access(a, y), right: Access(b, x)) {\n\
         \x20   first = a.dereference;\n\
         \x20   second = b.dereference;\n\
         \x20   mutable a.dereference = second;\n\
         \x20   mutable b.dereference = first;\n\
         };\n\
         public demo = function () -> u64 {\n\
         \x20   one: u64 = 1;\n\
         \x20   two: u64 = 2;\n\
         \x20   swap(a = one.pointer, b = two.pointer);\n\
         \x20   one\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("swap(one'1.pointer, two'1.pointer, 1, 2,"),
        "{}",
        out.dump
    );
}

/// `allocate` gives an address, its access, empty, and its `Allocation`; a write
/// fills the cell, a read copies the value out, and `deallocate` takes the three
/// back (`lang.md` 2.10 and 4.2). `deallocate` asks the cell `.Uninitialized` and it
/// holds a `u64`, of class `free`: the content is forgotten in front.
#[test]
fn a_cell_is_allocated_written_read_and_freed() {
    let out = accepted(
        "a_cell_is_allocated_written_read_and_freed",
        "public demo = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = cell)) = memory.allocate(T = u64).made else {\n\
         \x20       .None { (got = 0) }\n\
         \x20   };\n\
         \x20   mutable cell.dereference = 7;\n\
         \x20   seven = cell.dereference;\n\
         \x20   memory.deallocate(at = cell);\n\
         \x20   (got = seven)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("= forget(u64, cell, Initialized(u64, 7),"),
        "{}",
        out.dump
    );
}

/// Reading is knowing (`lang.md` 2.10): the value a read binds is the
/// content read, by conversion, so `.Reflexivity` proves that it is what was
/// written, with no lemma.
#[test]
fn a_value_read_is_the_content_by_conversion() {
    let out = accepted(
        "a_value_read_is_the_content_by_conversion",
        "public known = function () -> (got: u64, same: got == 7) {\n\
         \x20   x: u64 = 7;\n\
         \x20   p = x.pointer;\n\
         \x20   value = p.dereference;\n\
         \x20   (got = value, same = .Reflexivity)\n\
         };\n",
    );
    assert!(
        out.dump.contains("(value, Reflexivity(u64, 7))"),
        "{}",
        out.dump
    );
}

/// A write over a content of class `free` is a call of `forget` then of
/// `write`, and a cell that holds one is freed as it is: the search writes
/// `forget` in front of the `deallocate` that asks it empty (`lang.md` 2.10).
#[test]
fn a_copyable_content_is_written_over_and_forgotten() {
    let out = accepted(
        "a_copyable_content_is_written_over_and_forgotten",
        "public demo = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = cell)) = memory.allocate(T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   mutable cell.dereference = 7;\n\
         \x20   mutable cell.dereference = 8;\n\
         \x20   memory.deallocate(at = cell);\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("= forget(u64, cell, Initialized(u64, 7),"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("= forget(u64, cell, Initialized(u64, 8),"),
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
        "public dangling = function () -> (at: Pointer(u64)) {\n\
         \x20   x: u64 = 1;\n\
         \x20   (at = x.pointer)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("end(x'1.frame, x'2.access); (x'1.pointer)"),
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
        "public half = function (at: Pointer(u64), x: ghost u64, read: Access(at, x, 1/2)) -> (read) { };\n",
    );
    assert!(
        out.dump
            .contains("Access(u64, at, Initialized(u64, x), 1/2)"),
        "{}",
        out.dump
    );
}

/// A string literal is a `Pointer(Text)`, and `Frozen(literal, bytes)` holds of
/// it (`lang.md` 2.11): the fact is in scope where the literal stands, and
/// a function that asks it finds it.
#[test]
fn a_string_literal_comes_with_its_frozen() {
    let out = accepted(
        "a_string_literal_comes_with_its_frozen",
        "public text = function () -> u64 {\n\
         \x20   named(text = \"hello\")\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("Frozen(Text, \"hello\", Init(Str, \"hello\"))"),
        "{}",
        out.dump
    );
}

/// An access is found at an address that an `Equal` in scope proves the one
/// asked (`lang.md` 4.6): the token is cast along the proof, and cast back
/// where the result asks it at its own address.
#[test]
fn an_access_is_found_at_an_address_proved_the_same() {
    let out = accepted(
        "an_access_is_found_at_an_address_proved_the_same",
        "public through = function (p: Pointer(u64), q: Pointer(u64), x: ghost u64, same: Equal(q, p), access: Access(p, x))\n\
         \x20   -> (got: u64, access: Access(p, x)) {\n\
         \x20   value = q.dereference;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.dump.contains("cast(Pointer(u64), p, q,"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("cast(Pointer(u64), q, p,"),
        "{}",
        out.dump
    );
}

// ---- what is refused ------------------------------------------------------------

/// A `Pointer` that outlives its cell is a word nobody can use (`lang.md`
/// 2.10): the access ended with the cell, so a read through the address a
/// function gave of its local finds none.
#[test]
fn the_address_of_a_local_that_ended_reads_nothing() {
    let out = refused(
        "the_address_of_a_local_that_ended_reads_nothing",
        "LUS4018",
        "public dangling = function () -> (at: Pointer(u64)) {\n\
         \x20   x: u64 = 1;\n\
         \x20   (at = x.pointer)\n\
         };\n\
         public caller = function () -> u64 {\n\
         \x20   (at = p) = dangling();\n\
         \x20   p.dereference\n\
         };\n",
    );
    assert!(
        out.text.contains("no `Access(p, _, _)` is in scope"),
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
        "public empty = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = cell)) = memory.allocate(T = u64).made else {\n\
         \x20       .None { (got = 0) }\n\
         \x20   };\n\
         \x20   seven = cell.dereference;\n\
         \x20   memory.deallocate(at = cell);\n\
         \x20   (got = seven)\n\
         };\n",
    );
    assert!(
        out.text.contains("`cell.dereference` is uninit"),
        "{}",
        out.text
    );
}

/// After `deallocate` there is no access to the cell: a read is LUS4018, and the
/// error says where the access went (`lang.md` 2.10 and 4.6).
#[test]
fn a_read_after_free_is_refused() {
    let out = refused(
        "a_read_after_free_is_refused",
        "LUS4018",
        "public after = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = cell)) = memory.allocate(T = u64).made else {\n\
         \x20       .None { (got = 0) }\n\
         \x20   };\n\
         \x20   mutable cell.dereference = 7;\n\
         \x20   memory.deallocate(at = cell);\n\
         \x20   seven = cell.dereference;\n\
         \x20   (got = seven)\n\
         };\n",
    );
    assert!(
        out.text.contains("went to `deallocate` at line 9"),
        "{}",
        out.text
    );
}

/// A second `deallocate` finds no access either (LUS4018).
#[test]
fn a_double_free_is_refused() {
    let out = refused(
        "a_double_free_is_refused",
        "LUS4018",
        "public twice = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = cell)) = memory.allocate(T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   memory.deallocate(at = cell);\n\
         \x20   memory.deallocate(at = cell);\n\
         };\n",
    );
    assert!(
        out.text.contains("went to `deallocate` at line 8"),
        "{}",
        out.text
    );
}

/// An `Allocation` is used once: a cell that nothing frees leaves it at the `}`,
/// which the count refuses (LUS4001).
#[test]
fn an_alloc_left_at_the_end_is_refused() {
    let out = refused(
        "an_alloc_left_at_the_end_is_refused",
        "LUS4001",
        "public left = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = cell)) = memory.allocate(T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   mutable cell.dereference = 7;\n\
         };\n",
    );
    assert!(out.text.contains("allocation` is a token"), "{}", out.text);
}

/// `.pointer` of what is no place is LUS2038: a call has no address.
#[test]
fn the_address_of_a_call_is_refused() {
    let out = refused(
        "the_address_of_a_call_is_refused",
        "LUS2038",
        "public call = function (thread: Thread) -> Pointer(u64) {\n\
         \x20   join(thread).pointer\n\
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
        "public zero = function (at: Pointer(u64), x: ghost u64, read: Access(at, x, 0/2)) -> (read) { };\n",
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
        "public external slot: function (base: Pointer(u64), i: Natural) -> Pointer(u64);\n\
         public other = function (base: Pointer(u64), i: u64, j: u64, x: ghost u64, access: Access(slot(base, i = i), x))\n\
         \x20   -> (got: u64, access: Access(slot(base, i = i), x)) {\n\
         \x20   q = slot(base, i = j);\n\
         \x20   value = q.dereference;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(
        out.text.contains("`natural(i) = 0`, `natural(j) = 1`"),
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
        "public gone = function () -> u64 {\n\
         \x20   x: u64 = 1;\n\
         \x20   memory.freeze(at = x.pointer);\n\
         \x20   3\n\
         };\n",
    );
    assert!(
        out.text.contains("went to `freeze` at line 6"),
        "{}",
        out.text
    );
}

/// A write over a full content of class `linear` would drop it (LUS4006,
/// `lang.md` 2.10).
#[test]
fn a_write_over_a_value_used_once_is_refused() {
    let out = refused(
        "a_write_over_a_value_used_once_is_refused",
        "LUS4006",
        "public drop = function (cell: Pointer(Thread), old: ghost Thread, access: Access(cell, old), thread: Thread)\n\
         \x20   -> (access: Access(cell, thread)) {\n\
         \x20   mutable cell.dereference = thread;\n\
         };\n",
    );
    assert!(out.text.contains("it cannot be dropped"), "{}", out.text);
}

/// A field step goes through a `Pointer` (`lang.md` 2.10): `p.x` is the cell of
/// the field `x` inside the cell `p` points to, and its read asks the
/// access to that cell. The access to the record is cut by field, and
/// mended where the result asks it.
#[test]
fn a_field_through_an_address_is_read_through_a_cut() {
    let out = accepted(
        "a_field_through_an_address_is_read_through_a_cut",
        "Point = type { Point(x: u64, y: u64) };\n\
         get = function (p: Pointer(Point), old: ghost Point, access: Access(p, old)) -> (got: u64, access) {\n\
         \x20   value = p.x;\n\
         \x20   (got = value)\n\
         };\n",
    );
    assert!(out.dump.contains("= cut(access)"), "{}", out.dump);
    assert!(
        out.dump.contains("= mend(Initialized(Point, old),"),
        "{}",
        out.dump
    );
}
