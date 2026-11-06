//! The type of some value of a type former (`lang.md` 2.3, 2.4 and 2.13),
//! from source: a former written with its erased value parameters left out,
//! a value packed where one is expected, and a path, a pattern and a
//! constructor that go through to the value. With it, the class of a
//! projection to a field whose type is a marked sort (rule 2 of `lang.md`
//! 1.3), an erased function that names an address in a type, and a state of
//! a loop and a parameter of a function that calls itself as locals with an
//! address (`lang.md` 2.10).
//!
//! Every test runs over one small library, written here under the paths the
//! checker knows its names by: `std.prelude`, `std.machine`, `std.memory`
//! and `std.shelf`, a module of types with parameters to leave out.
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
public Option = type (T: Type) {
    public None,
    public Some(value: T),
};
public Decision = free type (P: ghost Type) {
    public Yes(proof: P),
    public No(refutation: Not(P)),
};
public Natural = type {
    public Zero,
    public Successor(predecessor: Self),
};
public List = ghost type (T: Type) {
    public Nil,
    public Prepend(head: T, tail: Self(T)),
};
public length = function (T: Type = _, items: List(T)) -> Natural {
    match items {
        .Nil { .Zero }
        .Prepend(_, tail) { .Successor(self(tail)) }
    }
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

/// The machine: `u64`, its number, and the comparison a `match` runs.
const MACHINE: &str = crate::machine!(
    "\
public external natural: function (width: Width = _, x: MachineInteger(.Unsigned, width)) -> Natural;
public external equal: function (a: u64, b: u64) -> Decision(a == b);
"
);

/// `memory.lus`, as far as the programs go. `at_cell` is an erased function
/// that takes an address and gives one: it names an address in a type.
const MEMORY: &str = "\
public external Pointer: function (T: Type) -> free Type;
public Above = ghost type { Last(n: Natural), More(n: Natural, rest: Self) };
public Part = ghost type { Whole(n: Natural), Fraction(whole: Natural, rest: Above) };
public external Access: function (T: Type = _, at: Pointer(T), content: Content(T), part: Part = 1)
    -> tracked Type;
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
public external forget: tracked function (
    T: free Type,
    at: Pointer(T),
    content: Content(T),
    access: Access(at, content),
) -> (access: Access(at, .Uninitialized));
public external Region: ghost Type;
public external heap: Region;
public external at_cell: ghost function (T: linear Type = _, at: Pointer(T), i: Natural) -> Pointer(T);
";

/// A module of types with parameters to leave out.
///
/// `Shelf` is a record over the list of what it holds: `T` is found from
/// `items`, `items` is the one positional parameter, and `id` has a default.
/// `Rack` names its keeper: `id` is found from the type of `K`, which has a
/// default. `Tagged` has a field that says which `items` it is of. `Pool`
/// has no parameter to leave out, and `Stack` no parameter that is a type.
///
/// `Keeper` is a trait with a state: `State` is a field whose type is a
/// marked sort, so `K.State` is a token type where `K` is a key.
const SHELF: &str = "\
(Region, heap) = std.memory;
public Shelf = type (T: free Type = _, items: List(T), id: Region = heap) {
    public Shelf(count: u64, length_ok: count == length(items)),
};
public Keeper = free type (id: Region) {
    public Keeper(State: tracked Type, touch: function (state: State, x: u64) -> (state, got: u64)),
};
public external Plain: tracked Type;
public external plain_touch: function (state: Plain, x: u64) -> (state, got: u64);
public plain: Keeper(heap) = .Keeper(touch = plain_touch);
public external other: Region;
public external Odd: tracked Type;
public external odd_touch: function (state: Odd, x: u64) -> (state, got: u64);
public odd: Keeper(other) = .Keeper(touch = odd_touch);
public Rack = type (T: free Type = _, items: List(T), id: Region = _, K: Keeper(id) = plain) {
    public Rack(count: u64),
};
public Seen = ghost type (T: Type = _, items: List(T)) { public Seen };
public Tagged = type (T: free Type = _, items: List(T)) {
    public Tagged(first: u64, seen: Seen(items)),
};
public Pool = type (id: Region = heap) { public Pool(size: u64) };
public Stack = type (items: List(u64), id: Region = heap) { public Stack(depth: u64) };
public Pair = type (a: Natural, b: Natural) { public Pair(sum: u64) };
public Wrap = type (T: Type, n: Natural) { public Wrap(inside: u64) };
public external stir: function (id: Region, K: constant Keeper(id), state: K.State, x: u64)
    -> (state, got: u64);
";

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Pointer, Part, Access, Region, heap, at_cell) = std.memory;
(Shelf, Keeper, Rack, Seen, Tagged, Pool, Stack, Pair, Wrap, stir, odd) = std.shelf;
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
        ("lib/shelf.lus", SHELF),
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
        .join("compiler/crates/lus_elab/tests/snapshots/elab_some_types")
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

/// `Shelf(T = T)` is the type of some `Shelf` of `T`: the tuple type of its
/// `items`, written `ghost`, and of the value. A `Shelf(items)` given where it
/// is expected is packed, with `items` read off its type.
#[test]
fn a_value_of_the_full_type_is_packed_where_the_some_type_is_expected() {
    let out = accepted(
        "a_value_of_the_full_type_is_packed_where_the_some_type_is_expected",
        "public count = function (T: free Type = _, held: ghost Shelf(T = T)) -> Natural {\n\
         \x20   length(held.items)\n\
         };\n\
         public demo = function (items: List(u64) = _, shelf: ghost Shelf(items)) -> Natural {\n\
         \x20   count(shelf)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("held: ghost (items: ghost List(T), self: Shelf(T, items, heap))"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("count(u64, (items, shelf))"),
        "{}",
        out.dump
    );
}

/// A parameter left out is reached by its name, as a field is: `held.items`
/// is the first field of the tuple.
#[test]
fn a_parameter_left_out_is_reached_by_its_name() {
    let out = accepted(
        "a_parameter_left_out_is_reached_by_its_name",
        "public same = function (T: free Type = _, held: ghost Shelf(T = T))\n\
         \x20   -> held.count == length(held.items) {\n\
         \x20   held.length_ok\n\
         };\n",
    );
    assert!(out.dump.contains("length(T, held.items)"), "{}", out.dump);
}

/// A path on a some-type goes through to the value: `held.count` is the `count`
/// of the `Shelf`.
#[test]
fn a_path_goes_through_a_some_type_to_the_value() {
    let out = accepted(
        "a_path_goes_through_a_some_type_to_the_value",
        "public len_of = function (held: Shelf(T = u64)) -> u64 {\n\
         \x20   held.count\n\
         };\n",
    );
    assert!(out.dump.contains("{ held.self.count; }"), "{}", out.dump);
}

/// A constructor pattern on a some-type takes the value apart.
#[test]
fn a_pattern_goes_through_a_some_type_to_the_value() {
    let out = accepted(
        "a_pattern_goes_through_a_some_type_to_the_value",
        "public len_of = function (held: Shelf(T = u64)) -> u64 {\n\
         \x20   .Shelf(count) = held;\n\
         \x20   count\n\
         };\n",
    );
    assert!(out.dump.contains("match held.self as"), "{}", out.dump);
}

/// A constructor where a some-type is expected builds the value and packs
/// it: `seen` says which `items` the value is of, and that is what the
/// tuple holds for the parameter left out.
#[test]
fn a_constructor_goes_through_a_some_type_and_is_packed() {
    let out = accepted(
        "a_constructor_goes_through_a_some_type_and_is_packed",
        "public tagged = function (items: List(u64), seen: Seen(items)) -> Tagged(T = u64) {\n\
         \x20   .Tagged(first = 1, seen = seen)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("{ (items, Tagged(u64, items, 1, seen)); }"),
        "{}",
        out.dump
    );
}

/// A parameter with a default takes it: in `Shelf(T = u64)`, `id` is
/// `heap`. Written by name, it is what is written.
#[test]
fn a_parameter_with_a_default_takes_it() {
    let out = accepted(
        "a_parameter_with_a_default_takes_it",
        "public at_home = function (held: ghost Shelf(T = u64)) -> Natural {\n\
         \x20   length(held.items)\n\
         };\n\
         public away = function (r: Region = _, held: ghost Shelf(T = u64, id = r)) -> Natural {\n\
         \x20   length(held.items)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("held: ghost (items: ghost List(u64), self: Shelf(u64, items, heap))"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("held: ghost (items: ghost List(u64), self: Shelf(u64, items, r))"),
        "{}",
        out.dump
    );
}

/// An implicit parameter that a written one fixes is found, as in any call,
/// and is not packed: in `Rack(T = u64, K = odd)`, `id` is `other`, read
/// off the type of `odd`, and the tuple leaves `items` out and nothing
/// else.
#[test]
fn an_implicit_parameter_that_a_written_one_fixes_is_not_packed() {
    let out = accepted(
        "an_implicit_parameter_that_a_written_one_fixes_is_not_packed",
        "public count = function (held: ghost Rack(T = u64, K = odd)) -> Natural {\n\
         \x20   length(held.items)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("held: ghost (items: ghost List(u64), self: Rack(u64, items, other, odd))"),
        "{}",
        out.dump
    );
}

/// A some-type is a type like any other, so one stands as the argument of
/// another: a `Shelf` of `Shelf`.
#[test]
fn a_some_type_of_a_some_type() {
    let out = accepted(
        "a_some_type_of_a_some_type",
        "public outer = function (held: ghost Shelf(T = Shelf(T = u64))) -> Natural {\n\
         \x20   length(held.items)\n\
         };\n",
    );
    assert!(
        out.dump.contains(
            "self: Shelf((items'1: ghost List(u64), self: Shelf(u64, items'1, heap)), items, heap)"
        ),
        "{}",
        out.dump
    );
}

/// `v.pointer` has the type `Pointer` of the type of `v` with its erased value
/// parameters left out (`lang.md` 2.10): the cell of `shelf` is a cell of
/// `Shelf(T = u64)`, written with `shelf` packed, and its address is given
/// where a `Pointer(Shelf(T = u64))` is asked. The access found says which
/// `Shelf` the cell holds.
#[test]
fn the_address_of_a_local_is_a_ref_of_its_some_type() {
    let out = accepted(
        "the_address_of_a_local_is_a_ref_of_its_some_type",
        "public external peek: function (\n\
         \x20   vector: Pointer(Shelf(T = u64)),\n\
         \x20   held: ghost Shelf(T = u64),\n\
         \x20   part: Part,\n\
         \x20   read: Access(vector, held, part),\n\
         ) -> (count: u64, read);\n\
         public demo = function (items: List(u64), shelf: Shelf(items)) -> u64 {\n\
         \x20   (count = seen) = peek(vector = shelf.pointer);\n\
         \x20   seen\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("= cell((items'1: ghost List(u64), self: Shelf(u64, items'1, heap)));"),
        "{}",
        out.dump
    );
}

/// A local with an address read by its name is the value its cell holds
/// (`lang.md` 2.10): the cell of `shelf` holds a value of `Shelf(T = u64)`,
/// and the read gives the `Shelf` of it, at the `items` the cell has then.
/// Given where the some-type is asked, it is packed again.
#[test]
fn a_local_read_by_its_name_is_the_value_its_cell_holds() {
    let out = accepted(
        "a_local_read_by_its_name_is_the_value_its_cell_holds",
        "public external peek: function (\n\
         \x20   vector: Pointer(Shelf(T = u64)),\n\
         \x20   held: ghost Shelf(T = u64),\n\
         \x20   part: Part,\n\
         \x20   read: Access(vector, held, part),\n\
         ) -> (count: u64, read);\n\
         public demo = function (items: List(u64), shelf: Shelf(items)) -> Shelf(T = u64) {\n\
         \x20   (count = seen) = peek(vector = shelf.pointer);\n\
         \x20   shelf\n\
         };\n",
    );
    assert!(out.dump.contains("= shelf.got.self;"), "{}", out.dump);
}

/// A bare former where a type is expected is the type of some value of it:
/// `Stack` is a `Stack` of any `items`. With no parameter to leave out it
/// is the type itself: `Pool` is `Pool(heap)`.
#[test]
fn a_bare_former_is_a_type() {
    let out = accepted(
        "a_bare_former_is_a_type",
        "public depth_of = function (stack: Stack) -> u64 {\n\
         \x20   stack.depth\n\
         };\n\
         public size_of = function (pool: Pool) -> u64 {\n\
         \x20   pool.size\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("stack: (items: ghost List(u64), self: Stack(items, heap))"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("pool: Pool(heap)"), "{}", out.dump);
}

/// A projection to a field whose type is a marked sort has the class that
/// sort says (rule 2 of `lang.md` 1.3): `K.State`, with `State: tracked
/// Type` a field of the key `K`, is a token type. So `state` is found at a
/// call that leaves it out, and comes back with no name.
#[test]
fn a_state_of_a_key_is_found_at_a_call() {
    let out = accepted(
        "a_state_of_a_key_is_found_at_a_call",
        "public twice = function (id: Region, K: constant Keeper(id), state: K.State, x: u64)\n\
         \x20   -> (state, got: u64) {\n\
         \x20   (got = once) = stir(x, K = K);\n\
         \x20   (got = again) = stir(x = once, K = K);\n\
         \x20   (got = again)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("roles twice(id implicit, K implicit, state found, x named)"),
        "{}",
        out.dump
    );
}

/// A token whose type is a field of a key is of no former: it is no
/// candidate for a request for an `Access`, whatever the request leaves
/// open, so the read finds the one access in scope.
#[test]
fn a_state_of_a_key_answers_no_request_for_an_access() {
    let out = accepted(
        "a_state_of_a_key_answers_no_request_for_an_access",
        "public look = function (\n\
         \x20   id: Region,\n\
         \x20   K: constant Keeper(id),\n\
         \x20   state: K.State,\n\
         \x20   at: Pointer(u64),\n\
         \x20   old: ghost u64,\n\
         \x20   access: Access(at, old),\n\
         ) -> (state, got: u64, access) {\n\
         \x20   got = at.dereference;\n\
         \x20   (got)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("= read(u64, at, Initialized(u64, old), 1,"),
        "{}",
        out.dump
    );
}

/// An erased function that takes an address and gives one is no error
/// where an address is a value: it names an address in a type, and is
/// mentioned in erased positions only (`lang.md` 1.2 and 2.10).
#[test]
fn an_erased_function_gives_an_address() {
    let out = accepted(
        "an_erased_function_gives_an_address",
        "public external first: function (T: linear Type, at: Pointer(T))\n\
         \x20   -> (cell: Pointer(T), same: Equal(cell, at_cell(at, 0)));\n\
         public same_cell = function (at: Pointer(u64)) -> (cell: Pointer(u64), same: Equal(cell, at_cell(at, 0))) {\n\
         \x20   first(at)\n\
         };\n",
    );
    assert!(out.dump.contains("at_cell(u64, at, 0)"), "{}", out.dump);
}

/// A state of a loop whose address the body takes is a cell from the start
/// of each turn, as a parameter is (`lang.md` 2.10): its access is in scope
/// with no name, and the cell ends before the turn gives its value.
#[test]
fn a_state_of_a_loop_is_a_local_with_an_address() {
    let out = accepted(
        "a_state_of_a_loop_is_a_local_with_an_address",
        "public seven = function (at: Pointer(u64), old: ghost u64, access: Access(at, old))\n\
         \x20   -> (access: Access(at, 7)) {\n\
         \x20   mutable at.dereference = 7;\n\
         };\n\
         public demo = function (start: u64) -> u64 {\n\
         \x20   loop (count: u64 = start, accessible: u64 = 0) {\n\
         \x20       seven(at = accessible.pointer);\n\
         \x20       match equal(a = count, b = 0) {\n\
         \x20           .Yes { accessible }\n\
         \x20           .No { accessible }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(out.dump.contains("end(accessible"), "{}", out.dump);
}

/// A parameter of a function that calls itself is a cell too, in each
/// call: the cell ends before the call in tail position is made.
#[test]
fn a_parameter_of_a_function_that_calls_itself_is_a_local_with_an_address() {
    let out = accepted(
        "a_parameter_of_a_function_that_calls_itself_is_a_local_with_an_address",
        "public seven = function (at: Pointer(u64), old: ghost u64, access: Access(at, old))\n\
         \x20   -> (access: Access(at, 7)) {\n\
         \x20   mutable at.dereference = 7;\n\
         };\n\
         public Steps = type { public Done, public More(step: u64, rest: Self) };\n\
         public down = function (steps: Steps, x: u64) -> u64 {\n\
         \x20   go = function (left: Steps, y: u64) -> u64 {\n\
         \x20       seven(at = y.pointer);\n\
         \x20       match left {\n\
         \x20           .Done { y }\n\
         \x20           .More(step, rest) { self(left = rest, y = step) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   go(left = steps, y = x)\n\
         };\n",
    );
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
}

// ---- what is refused ----------------------------------------------------------------

/// A parameter left out is reached by its name, as a field is, so a `type`
/// whose parameter and field share a name is refused where it is declared.
#[test]
fn a_parameter_and_a_field_of_one_name_are_refused() {
    let out = refused(
        "a_parameter_and_a_field_of_one_name_are_refused",
        "LUS2037",
        "public Clash = type (count: Natural) { public Clash(count: u64) };\n",
    );
    assert!(
        out.text
            .contains("`count` is a parameter of `Clash` and a field of `.Clash`"),
        "{}",
        out.text
    );
}

/// A former leaves out every positional parameter or none: one written
/// beside one left out is a wrong count.
#[test]
fn a_positional_argument_beside_a_parameter_left_out_is_refused() {
    let out = refused(
        "a_positional_argument_beside_a_parameter_left_out_is_refused",
        "LUS2008",
        "public half = function (pair: Pair(1)) -> u64 {\n\
         \x20   pair.sum\n\
         };\n",
    );
    assert!(
        out.text.contains("this call takes 2 arguments and got 1"),
        "{}",
        out.text
    );
}

/// A name that is neither a parameter left out nor a field of the value is
/// no field, and the error lists both.
#[test]
fn a_field_that_a_some_type_does_not_have_is_refused() {
    let out = refused(
        "a_field_that_a_some_type_does_not_have_is_refused",
        "LUS2011",
        "public lost = function (held: ghost Shelf(T = u64)) -> Natural {\n\
         \x20   length(held.nothing)\n\
         };\n",
    );
    assert!(
        out.text
            .contains("this value has no field `nothing`: its type is `Shelf(T = u64)`"),
        "{}",
        out.text
    );
    assert!(
        out.text.contains("fields: items, count, length_ok"),
        "{}",
        out.text
    );
}

/// Only an erased parameter is left out: a parameter in the program, the
/// named binder of a function that runs, is always written.
#[test]
fn a_parameter_in_the_program_is_not_left_out() {
    let out = refused(
        "a_parameter_in_the_program_is_not_left_out",
        "LUS2020",
        "public runs = function (n: u64) -> u64 { n };\n\
         public calls = function () -> u64 {\n\
         \x20   runs()\n\
         };\n",
    );
    assert!(out.text.contains("missing `n = ...`"), "{}", out.text);
}

/// A parameter that is a type is written: `Wrap` takes its `T` by
/// position, so written with no positional argument it is a wrong count,
/// and bare it is no type.
#[test]
fn a_parameter_that_is_a_type_is_not_left_out() {
    let out = refused(
        "a_parameter_that_is_a_type_is_not_left_out",
        "LUS2008",
        "public inside = function (wrap: Wrap()) -> u64 {\n\
         \x20   wrap.inside\n\
         };\n",
    );
    assert!(
        out.text.contains("this call takes 2 arguments and got 0"),
        "{}",
        out.text
    );
    let out = refused(
        "a_bare_former_with_a_type_to_write_is_no_type",
        "LUS2001",
        "public inside = function (wrap: Wrap) -> u64 {\n\
         \x20   0\n\
         };\n",
    );
    assert!(out.text.contains("expected `Type`"), "{}", out.text);
}

/// The parameter that is a type written by name leaves the others out:
/// `Wrap(T = u64)` is a `Wrap` of `u64` of some `n`, a `Wrap(u64, n)` is
/// packed into it, and its `n` is reached by its name. With every positional
/// parameter written by name nothing is left out, and a positional
/// parameter is written by position (`lang.md` 2.3).
#[test]
fn a_parameter_that_is_a_type_written_by_name_leaves_the_others_out() {
    accepted(
        "a_parameter_that_is_a_type_written_by_name_leaves_the_others_out",
        "public inside = function (wrap: Wrap(T = u64)) -> u64 {\n\
         \x20   wrap.inside\n\
         };\n\
         public which = function (wrap: ghost Wrap(T = u64)) -> Natural { wrap.n };\n\
         public packed = function (n: Natural, wrap: Wrap(u64, n)) -> u64 {\n\
         \x20   inside(wrap)\n\
         };\n",
    );
    let out = refused(
        "every_positional_parameter_written_by_name_is_refused",
        "LUS2020",
        "public inside = function (wrap: Wrap(T = u64, n = .Zero)) -> u64 {\n\
         \x20   wrap.inside\n\
         };\n",
    );
    assert!(
        out.text.contains("takes its arguments by position"),
        "{}",
        out.text
    );
}

/// A value of another type is not packed: the mismatch writes the
/// some-type as the source writes it.
#[test]
fn a_value_of_another_former_is_not_packed() {
    let out = refused(
        "a_value_of_another_former_is_not_packed",
        "LUS2001",
        "public wrong = function (items: List(u64), stack: Stack(items)) -> Shelf(T = u64) {\n\
         \x20   stack\n\
         };\n",
    );
    assert!(
        out.text
            .contains("expected `Shelf(T = u64)`, found `Stack(items)`"),
        "{}",
        out.text
    );
}

/// A tuple type written by hand is a record whatever its marks: no field of
/// the source is named `self`, so `(k: ghost u64, v: Point)` is no some-type
/// (`lang.md` 2.13). In a cell its field `v` is field 1, with a cell and an
/// address of its own, and the fields of `v` are reached from there.
#[test]
fn a_tuple_with_an_erased_field_written_by_hand_is_a_record() {
    let out = accepted(
        "a_tuple_with_an_erased_field_written_by_hand_is_a_record",
        "public Point = type { public Point(x: u64, y: u64) };\n\
         public demo = function (p: Pointer((k: ghost u64, v: Point))) -> u64 {\n\
         \x20   whole: Pointer(Point) = p.v.pointer;\n\
         \x20   second: Pointer(u64) = p.v.y.pointer;\n\
         \x20   0\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("p.v.pointer: Pointer(Point) = p.v.pointer;"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("p.v.y.pointer: Pointer(u64) = p.v.pointer.y.pointer;"),
        "{}",
        out.dump
    );
}

/// The cell of a field whose type names another field has a some-type,
/// with the field as its value (`lang.md` 2.10): the address of `data` is a
/// `Pointer` of `Rows` at some `capacity`.
#[test]
fn the_cell_of_a_field_that_names_another_is_of_a_some_type() {
    let out = accepted(
        "the_cell_of_a_field_that_names_another_is_of_a_some_type",
        "public Rows = type (n: u64) { public Rows(count: u64) };\n\
         public Buf = type { public Buf(capacity: u64, data: Rows(capacity)) };\n\
         public demo = function (p: Pointer(Buf)) -> u64 {\n\
         \x20   a = p.data.pointer;\n\
         \x20   0\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("a: Pointer((capacity: ghost u64, self: Rows(capacity))) = p.data.pointer;"),
        "{}",
        out.dump
    );
}

/// A variable that a branch of a `match` binds is a local with an address
/// where its body takes `.pointer` of it (`lang.md` 2.10): its cell is made at
/// the start of the body, written with the value, and ends with the branch.
#[test]
fn a_variable_of_a_branch_is_a_local_with_an_address() {
    let out = run("public demo = function (found: Option(u64)) -> u64 {\n\
         \x20   match found {\n\
         \x20       .None { 0 }\n\
         \x20       .Some(value) {\n\
         \x20           at = value.pointer;\n\
         \x20           value\n\
         \x20       }\n\
         \x20   }\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(
        out.dump.contains("at: Pointer(u64) = value'1.pointer;"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("= end(value'1.frame, "), "{}", out.dump);
}

/// So is a parameter of a lambda, from the start of its body.
#[test]
fn a_parameter_of_a_lambda_is_a_local_with_an_address() {
    let out = run("public demo = function (x: u64) -> u64 {\n\
         \x20   f = function (y: u64) -> u64 {\n\
         \x20       at = y.pointer;\n\
         \x20       y\n\
         \x20   };\n\
         \x20   f(y = x)\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(
        out.dump.contains("at: Pointer(u64) = y'1.pointer;"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("= end(y'1.frame, "), "{}", out.dump);
}

/// A constructor that goes through a some-type has to say which value it
/// builds: with nothing that fixes the parameter left out, it is not found,
/// and the error names it and says to write the full type.
#[test]
fn a_constructor_that_fixes_no_parameter_left_out_is_refused() {
    let out = refused(
        "a_constructor_that_fixes_no_parameter_left_out_is_refused",
        "LUS2002",
        "public empty = function () -> Stack {\n\
         \x20   .Stack(depth = 0)\n\
         };\n",
    );
    assert!(
        out.text
            .contains("cannot infer `items`; write `Stack(...)`"),
        "{}",
        out.text
    );
}
