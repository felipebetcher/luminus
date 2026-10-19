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
pub Option = type (T: Type) {
    pub None,
    pub Some(value: T),
};
pub Dec = * type (P: 0 Type) {
    pub Yes(proof: P),
    pub No(refutation: Not(P)),
};
pub Nat = type {
    pub Zero,
    pub Succ(pred: Self),
};
pub List = 0 type (T: Type) {
    pub Nil,
    pub Cons(head: T, tail: Self(T)),
};
pub length = function (T: Type, items: List(T)) -> Nat {
    match items {
        .Nil { .Zero }
        .Cons(_, tail) { .Succ(self(tail)) }
    }
};
pub Content = 0 type (T: Type) {
    pub Uninit,
    pub Init(value: T),
};
pub extern Filled: function (T: Type, value: T) -> 0 Type;
pub Full = 0 type (T: Type, content: Content(T)) {
    pub Full(value: T, filled: Filled(value)): Self(.Init(value)),
};
";

/// The machine: `u64`, its number, and the comparison a `match` runs.
const MACHINE: &str = crate::machine!(
    "\
pub extern nat: function (width: Width, x: Integer(.Unsigned, width)) -> Nat;
pub extern equal: function (a: u64, b: u64) -> Dec(Eq(a, b));
"
);

/// `memory.lus`, as far as the programs go. `at_cell` is an erased function
/// that takes an address and gives one: it names an address in a type.
const MEMORY: &str = "\
pub extern Ref: function (T: Type) -> * Type;
pub extern Part: 0 Type;
pub extern Access: function (T: Type, at: Ref(T), content: Content(T), part: Part = 1)
    -> tracked Type;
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
pub extern at_cell: 0 function (T: 1 Type, at: Ref(T), i: Nat) -> Ref(T);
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
pub Shelf = type (T: * Type, items: List(T), id: Region = heap) {
    pub Shelf(len: u64, len_ok: Eq(nat(len), length(items))),
};
pub Keeper = * type (id: Region) {
    pub Keeper(State: tracked Type, touch: function (state: State, x: u64) -> (state, got: u64)),
};
pub extern Plain: tracked Type;
pub extern plain_touch: function (state: Plain, x: u64) -> (state, got: u64);
pub plain: Keeper(heap) = .Keeper(touch = plain_touch);
pub extern other: Region;
pub extern Odd: tracked Type;
pub extern odd_touch: function (state: Odd, x: u64) -> (state, got: u64);
pub odd: Keeper(other) = .Keeper(touch = odd_touch);
pub Rack = type (T: * Type, items: List(T), id: Region, K: Keeper(id) = plain) {
    pub Rack(len: u64),
};
pub Seen = 0 type (T: Type, items: List(T)) { pub Seen };
pub Tagged = type (T: * Type, items: List(T)) {
    pub Tagged(first: u64, seen: Seen(items)),
};
pub Pool = type (id: Region = heap) { pub Pool(size: u64) };
pub Stack = type (items: List(u64), id: Region = heap) { pub Stack(depth: u64) };
pub Pair = type (a: Nat, b: Nat) { pub Pair(sum: u64) };
pub Wrap = type (T: Type, n: Nat) { pub Wrap(inside: u64) };
pub extern stir: function (id: Region, K: const Keeper(id), state: K.State, x: u64)
    -> (state, got: u64);
";

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Ref, Part, Access, Region, heap, at_cell) = std.memory;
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
/// `items`, written `0`, and of the value. A `Shelf(items)` given where it
/// is expected is packed, with `items` read off its type.
#[test]
fn a_value_of_the_full_type_is_packed_where_the_some_type_is_expected() {
    let out = accepted(
        "a_value_of_the_full_type_is_packed_where_the_some_type_is_expected",
        "pub count = function (T: * Type, held: 0 Shelf(T = T)) -> Nat {\n\
         \x20   length(held.items)\n\
         };\n\
         pub demo = function (items: List(u64), shelf: 0 Shelf(items)) -> Nat {\n\
         \x20   count(shelf)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("held: 0 (items: 0 List(T), self: Shelf(T, items, heap))"),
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
        "pub same = function (T: * Type, held: 0 Shelf(T = T))\n\
         \x20   -> Eq(nat(held.len), length(held.items)) {\n\
         \x20   held.len_ok\n\
         };\n",
    );
    assert!(out.dump.contains("length(T, held.items)"), "{}", out.dump);
}

/// A path on a some-type goes through to the value: `held.len` is the `len`
/// of the `Shelf`.
#[test]
fn a_path_goes_through_a_some_type_to_the_value() {
    let out = accepted(
        "a_path_goes_through_a_some_type_to_the_value",
        "pub len_of = function (held: Shelf(T = u64)) -> u64 {\n\
         \x20   held.len\n\
         };\n",
    );
    assert!(out.dump.contains("{ held.self.len; }"), "{}", out.dump);
}

/// A constructor pattern on a some-type takes the value apart.
#[test]
fn a_pattern_goes_through_a_some_type_to_the_value() {
    let out = accepted(
        "a_pattern_goes_through_a_some_type_to_the_value",
        "pub len_of = function (held: Shelf(T = u64)) -> u64 {\n\
         \x20   .Shelf(len) = held;\n\
         \x20   len\n\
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
        "pub tagged = function (items: List(u64), seen: Seen(items)) -> Tagged(T = u64) {\n\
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

/// A constructor where a some-type is expected that nothing fixes a
/// parameter of is "cannot infer" by the name of that parameter, and says
/// to write the full type (`lang.md` 2.3 and section 8).
#[test]
fn a_parameter_that_nothing_fixes_is_named_where_it_cannot_be_inferred() {
    let out = refused(
        "a_parameter_that_nothing_fixes_is_named_where_it_cannot_be_inferred",
        "LUS2002",
        "pub any = function () -> Pair {\n\
         \x20   .Pair(sum = 1)\n\
         };\n",
    );
    assert!(
        out.text.contains("cannot infer `a`; write `Pair(...)`"),
        "{}",
        out.text
    );
}

/// A parameter with a default takes it: in `Shelf(T = u64)`, `id` is
/// `heap`. Written by name, it is what is written.
#[test]
fn a_parameter_with_a_default_takes_it() {
    let out = accepted(
        "a_parameter_with_a_default_takes_it",
        "pub at_home = function (held: 0 Shelf(T = u64)) -> Nat {\n\
         \x20   length(held.items)\n\
         };\n\
         pub away = function (r: Region, held: 0 Shelf(T = u64, id = r)) -> Nat {\n\
         \x20   length(held.items)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("held: 0 (items: 0 List(u64), self: Shelf(u64, items, heap))"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("held: 0 (items: 0 List(u64), self: Shelf(u64, items, r))"),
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
        "pub count = function (held: 0 Rack(T = u64, K = odd)) -> Nat {\n\
         \x20   length(held.items)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("held: 0 (items: 0 List(u64), self: Rack(u64, items, other, odd))"),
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
        "pub outer = function (held: 0 Shelf(T = Shelf(T = u64))) -> Nat {\n\
         \x20   length(held.items)\n\
         };\n",
    );
    assert!(
        out.dump.contains(
            "self: Shelf((items'1: 0 List(u64), self: Shelf(u64, items'1, heap)), items, heap)"
        ),
        "{}",
        out.dump
    );
}

/// `v.ref` has the type `Ref` of the type of `v` with its erased value
/// parameters left out (`lang.md` 2.10): the cell of `shelf` is a cell of
/// `Shelf(T = u64)`, written with `shelf` packed, and its address is given
/// where a `Ref(Shelf(T = u64))` is asked. The access found says which
/// `Shelf` the cell holds.
#[test]
fn the_address_of_a_local_is_a_ref_of_its_some_type() {
    let out = accepted(
        "the_address_of_a_local_is_a_ref_of_its_some_type",
        "pub extern peek: function (\n\
         \x20   vector: Ref(Shelf(T = u64)),\n\
         \x20   held: 0 Shelf(T = u64),\n\
         \x20   part: Part,\n\
         \x20   read: Access(vector, held, part),\n\
         ) -> (count: u64, read);\n\
         pub demo = function (items: List(u64), shelf: Shelf(items)) -> u64 {\n\
         \x20   (count = seen) = peek(vector = shelf.ref);\n\
         \x20   seen\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("= cell((items'1: 0 List(u64), self: Shelf(u64, items'1, heap)));"),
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
        "pub extern peek: function (\n\
         \x20   vector: Ref(Shelf(T = u64)),\n\
         \x20   held: 0 Shelf(T = u64),\n\
         \x20   part: Part,\n\
         \x20   read: Access(vector, held, part),\n\
         ) -> (count: u64, read);\n\
         pub demo = function (items: List(u64), shelf: Shelf(items)) -> Shelf(T = u64) {\n\
         \x20   (count = seen) = peek(vector = shelf.ref);\n\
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
        "pub depth_of = function (stack: Stack) -> u64 {\n\
         \x20   stack.depth\n\
         };\n\
         pub size_of = function (pool: Pool) -> u64 {\n\
         \x20   pool.size\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("stack: (items: 0 List(u64), self: Stack(items, heap))"),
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
        "pub twice = function (id: Region, K: const Keeper(id), state: K.State, x: u64)\n\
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
        "pub look = function (\n\
         \x20   id: Region,\n\
         \x20   K: const Keeper(id),\n\
         \x20   state: K.State,\n\
         \x20   at: Ref(u64),\n\
         \x20   old: 0 u64,\n\
         \x20   access: Access(at, old),\n\
         ) -> (state, got: u64, access) {\n\
         \x20   got = at.deref;\n\
         \x20   (got)\n\
         };\n",
    );
    assert!(
        out.dump.contains("= read(u64, at, Init(u64, old), 1,"),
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
        "pub extern first: function (T: 1 Type, at: Ref(T))\n\
         \x20   -> (cell: Ref(T), same: Eq(cell, at_cell(at, 0)));\n\
         pub same_cell = function (at: Ref(u64)) -> (cell: Ref(u64), same: Eq(cell, at_cell(at, 0))) {\n\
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
        "pub seven = function (at: Ref(u64), old: 0 u64, access: Access(at, old))\n\
         \x20   -> (access: Access(at, 7)) {\n\
         \x20   mut at.deref = 7;\n\
         };\n\
         pub demo = function (start: u64) -> u64 {\n\
         \x20   loop (count: u64 = start, acc: u64 = 0) {\n\
         \x20       seven(at = acc.ref);\n\
         \x20       match equal(a = count, b = 0) {\n\
         \x20           .Yes { acc }\n\
         \x20           .No { acc }\n\
         \x20       }\n\
         \x20   }\n\
         };\n",
    );
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(out.dump.contains("end(acc"), "{}", out.dump);
}

/// A parameter of a function that calls itself is a cell too, in each
/// call: the cell ends before the call in tail position is made.
#[test]
fn a_parameter_of_a_function_that_calls_itself_is_a_local_with_an_address() {
    let out = accepted(
        "a_parameter_of_a_function_that_calls_itself_is_a_local_with_an_address",
        "pub seven = function (at: Ref(u64), old: 0 u64, access: Access(at, old))\n\
         \x20   -> (access: Access(at, 7)) {\n\
         \x20   mut at.deref = 7;\n\
         };\n\
         pub Steps = type { pub Done, pub More(step: u64, rest: Self) };\n\
         pub down = function (steps: Steps, x: u64) -> u64 {\n\
         \x20   go = function (left: Steps, y: u64) -> u64 {\n\
         \x20       seven(at = y.ref);\n\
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
        "pub Clash = type (len: Nat) { pub Clash(len: u64) };\n",
    );
    assert!(
        out.text
            .contains("`len` is a parameter of `Clash` and a field of `.Clash`"),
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
        "pub half = function (pair: Pair(1)) -> u64 {\n\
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
        "pub lost = function (held: 0 Shelf(T = u64)) -> Nat {\n\
         \x20   length(held.nothing)\n\
         };\n",
    );
    assert!(
        out.text
            .contains("this value has no field `nothing`: its type is `shelf.Shelf(T = u64)`"),
        "{}",
        out.text
    );
    assert!(
        out.text.contains("fields: items, len, len_ok"),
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
        "pub runs = function (n: u64) -> u64 { n };\n\
         pub calls = function () -> u64 {\n\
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
        "pub inside = function (wrap: Wrap()) -> u64 {\n\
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
        "pub inside = function (wrap: Wrap) -> u64 {\n\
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
        "pub inside = function (wrap: Wrap(T = u64)) -> u64 {\n\
         \x20   wrap.inside\n\
         };\n\
         pub which = function (wrap: 0 Wrap(T = u64)) -> Nat { wrap.n };\n\
         pub packed = function (n: Nat, wrap: Wrap(u64, n)) -> u64 {\n\
         \x20   inside(wrap)\n\
         };\n",
    );
    let out = refused(
        "every_positional_parameter_written_by_name_is_refused",
        "LUS2020",
        "pub inside = function (wrap: Wrap(T = u64, n = .Zero)) -> u64 {\n\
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
        "pub wrong = function (items: List(u64), stack: Stack(items)) -> Shelf(T = u64) {\n\
         \x20   stack\n\
         };\n",
    );
    assert!(
        out.text
            .contains("expected `shelf.Shelf(T = u64)`, found `shelf.Stack(items)`"),
        "{}",
        out.text
    );
}

/// A tuple type written by hand is a record whatever its marks: no field of
/// the source is named `self`, so `(k: 0 u64, v: Point)` is no some-type
/// (`lang.md` 2.13). In a cell its field `v` is field 1, with a cell and an
/// address of its own, and the fields of `v` are reached from there.
#[test]
fn a_tuple_with_an_erased_field_written_by_hand_is_a_record() {
    let out = accepted(
        "a_tuple_with_an_erased_field_written_by_hand_is_a_record",
        "pub Point = type { pub Point(x: u64, y: u64) };\n\
         pub demo = function (p: Ref((k: 0 u64, v: Point))) -> u64 {\n\
         \x20   whole: Ref(Point) = p.v.ref;\n\
         \x20   second: Ref(u64) = p.v.y.ref;\n\
         \x20   0\n\
         };\n",
    );
    assert!(
        out.dump.contains("p.v.ref: Ref(Point) = p.v.ref;"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("p.v.y.ref: Ref(u64) = p.v.ref.y.ref;"),
        "{}",
        out.dump
    );
}

/// The cell of a field whose type names another field has a some-type,
/// with the field as its value (`lang.md` 2.10): the address of `data` is a
/// `Ref` of `Rows` at some `cap`.
#[test]
fn the_cell_of_a_field_that_names_another_is_of_a_some_type() {
    let out = accepted(
        "the_cell_of_a_field_that_names_another_is_of_a_some_type",
        "pub Rows = type (n: u64) { pub Rows(count: u64) };\n\
         pub Buf = type { pub Buf(cap: u64, data: Rows(cap)) };\n\
         pub demo = function (p: Ref(Buf)) -> u64 {\n\
         \x20   a = p.data.ref;\n\
         \x20   0\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("a: Ref((cap: 0 u64, self: Rows(cap))) = p.data.ref;"),
        "{}",
        out.dump
    );
}

/// A variable that a branch of a `match` binds is a local with an address
/// where its body takes `.ref` of it (`lang.md` 2.10): its cell is made at
/// the start of the body, written with the value, and ends with the branch.
#[test]
fn a_variable_of_a_branch_is_a_local_with_an_address() {
    let out = run("pub demo = function (found: Option(u64)) -> u64 {\n\
         \x20   match found {\n\
         \x20       .None { 0 }\n\
         \x20       .Some(value) {\n\
         \x20           at = value.ref;\n\
         \x20           value\n\
         \x20       }\n\
         \x20   }\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(
        out.dump.contains("at: Ref(u64) = value'1.ref;"),
        "{}",
        out.dump
    );
    assert!(out.dump.contains("= end(value'1.frame, "), "{}", out.dump);
}

/// So is a parameter of a lambda, from the start of its body.
#[test]
fn a_parameter_of_a_lambda_is_a_local_with_an_address() {
    let out = run("pub demo = function (x: u64) -> u64 {\n\
         \x20   f = function (y: u64) -> u64 {\n\
         \x20       at = y.ref;\n\
         \x20       y\n\
         \x20   };\n\
         \x20   f(y = x)\n\
         };\n");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert!(out.dump.contains("= cell(u64);"), "{}", out.dump);
    assert!(out.dump.contains("at: Ref(u64) = y'1.ref;"), "{}", out.dump);
    assert!(out.dump.contains("= end(y'1.frame, "), "{}", out.dump);
}

/// A constructor that goes through a some-type has to say which value it
/// builds: with nothing that fixes the parameter left out, it is not found.
#[test]
fn a_constructor_that_fixes_no_parameter_left_out_is_refused() {
    let out = refused(
        "a_constructor_that_fixes_no_parameter_left_out_is_refused",
        "LUS2002",
        "pub empty = function () -> Stack {\n\
         \x20   .Stack(depth = 0)\n\
         };\n",
    );
    assert!(out.text.contains("cannot"), "{}", out.text);
}
