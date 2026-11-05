//! What unification finds that a call leaves out (`lang.md` 2.3), from
//! source: the items of a signature under `contents`, the family of a
//! result that is called with a binder, and a token with a part that a
//! branch leaves (`lang.md` 2.6).
//!
//! Each program is elaborated, checked by the passes over its core and
//! then by the kernel.

use crate::std_lib;
use std_lib::{Out, run};

/// A program that every checker accepts.
fn passes(text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    out
}

/// A function over the full cells of an array, whose `items` no call
/// writes. The fact `long` stands before the access, so the unknown is met
/// under `length` first, where nothing finds it.
const FIRST: &str = "\
public first = function (n: Natural, items: List(u64), values: Pointer(Array(u64, n)), long: length(items) == n,
                      read: Access(values, items, part = _), seed: u64) -> (total: u64, read) {
    (total = seed)
};
";

/// `contents(x)` against `contents(y)` gives `x` as `y` (`lang.md` 2.3):
/// the content asked is `contents(items)` with `items` unknown, and the
/// access that answers holds `contents` of a list in scope.
#[test]
fn the_items_under_contents_are_found_from_the_access_that_answers() {
    let out = passes(&format!(
        "{FIRST}\
         public over = function (values: Pointer(Array(u64, 4)), items: List(u64), long: length(items) == 4,\n\
         \x20                    read: Access(values, items), seed: u64) -> (total: u64, read) {{\n\
         \x20   (total) = first(values, seed);\n\
         \x20   (total)\n\
         }};\n"
    ));
    assert!(out.dump.contains("first(4, items, values,"), "{}", out.dump);
}

/// The same through a record taken apart with its access left out: the
/// field that holds the items has no name of the source, and it is found
/// all the same.
#[test]
fn the_items_are_found_from_an_access_that_has_no_name() {
    passes(&format!(
        "{FIRST}\
         public Half = (values: Pointer(Array(u64, 4)), items: List(u64), long: length(items) == 4,\n\
         \x20           read: Access(values, items));\n\
         public over = function (state: Half, seed: u64)\n\
         \x20   -> (total: u64, read: Access(state.values, state.items)) {{\n\
         \x20   (values) = state;\n\
         \x20   (total) = first(values, seed);\n\
         \x20   (total)\n\
         }};\n"
    ));
}

/// `contents(x)` against a list whose cells are all `.Initialized` gives `x` as
/// the list of their values (`lang.md` 2.3): the content of a local array
/// is that list.
#[test]
fn the_items_are_the_values_of_the_full_cells_of_a_local_array() {
    let out = passes(&format!(
        "{FIRST}\
         public local = function (a: u64, b: u64) -> (total: u64) {{\n\
         \x20   data: Array(u64, 2) = [a, b];\n\
         \x20   (total) = first(values = data.pointer, seed = a);\n\
         \x20   (total)\n\
         }};\n"
    ));
    assert!(out.dump.contains("first(2, [a, b],"), "{}", out.dump);
}

/// An unknown applied to distinct bound variables is solved (`lang.md`
/// 2.3). `R` is a family over the state, and the result of `run` is
/// `R(state)` under the binder `state`: the family is the function of
/// `state` that the function given has for its result.
#[test]
fn a_family_called_with_a_binder_is_found_from_the_function_given() {
    let out = passes(
        "public external launch: function (S: Type, R: function (state: S) -> Type, state: S,\n\
         \x20                            run: function (state: S) -> R(state)) -> R(state);\n\
         public Twice = function (n: u64) -> Type { (a: u64, same: a == n) };\n\
         public twice = function (n: u64) -> Twice(n) { (a = n, same = .Reflexivity) };\n\
         public both = function (k: u64) -> Twice(k) { launch(state = k, run = twice) };\n",
    );
    assert!(
        out.dump
            .contains("launch(u64, function (state: u64) { Twice(state); }, k, twice)"),
        "{}",
        out.dump
    );
}

/// A token that a branch makes leaves it when its type names nothing of
/// the branch (`lang.md` 2.6). The part of an access is a number, which
/// names nothing.
#[test]
fn an_access_with_a_part_that_a_branch_makes_leaves_the_branch() {
    passes(
        "public Side = free type { public Left, public Right };\n\
         public external move_to: function (n: Natural, from: Pointer(Array(u64, n)), to: Pointer(Array(u64, n)),\n\
         \x20                             cells: ghost Array(u64, n), access: Access(from, cells))\n\
         \x20   -> (access: Access(to, cells));\n\
         public pick = function (n: Natural, a: Pointer(Array(u64, n)), b: Pointer(Array(u64, n)), cells: ghost Array(u64, n),\n\
         \x20                    access: Access(a, cells), flag: Side, seed: u64)\n\
         \x20   -> (got: u64, access: Access(b, cells)) {\n\
         \x20   k: u64 = match flag {\n\
         \x20       .Left {\n\
         \x20           (access = moved) = move_to(from = a, to = b);\n\
         \x20           seed\n\
         \x20       }\n\
         \x20       .Right {\n\
         \x20           (access = moved) = move_to(from = a, to = b);\n\
         \x20           seed\n\
         \x20       }\n\
         \x20   };\n\
         \x20   (got = k)\n\
         };\n",
    );
}
