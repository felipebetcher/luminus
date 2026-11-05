//! A form that stands for a name of the library, in a run whose library
//! lacks that name: LUS1004 names it and the module it is of (`lang.md`
//! section 8). The small library of `elab_lib` has no `List`, no `Ref` and
//! no `cast`.

use crate::elab_lib;
use elab_lib::{Out, PRELUDE, as_written, files, main};

/// The run reports one LUS1004, for `name` of `module`.
fn lacks(out: &Out, name: &str, module: &str) {
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec![name.to_string()]);
    assert_eq!(out.field("where"), vec![module.to_string()]);
}

#[test]
fn a_list_literal_needs_the_list_of_the_prelude() {
    let out = main("pub f = function (n: Nat) -> Nat { [n; n] };\n");
    lacks(&out, "List", "prelude");
}

#[test]
fn the_step_ref_needs_the_ref_of_memory() {
    let out = main("pub f = function (x: Nat) -> Nat {\n    p = x.ref;\n    x\n};\n");
    lacks(&out, "Ref", "memory");
}

/// The library has `Array` and no `Ref`.
#[test]
fn a_write_through_an_index_needs_the_ref_of_memory() {
    let prelude =
        format!("{PRELUDE}pub extern Array: function (T: linear Type, n: Nat) -> linear Type;\n");
    let out = files(&[
        ("lib/prelude.lus", &prelude),
        (
            "main.lus",
            "pub f = function (a: Array(Nat, 2), i: u64, n: Nat) -> Nat {\n    mut a[i] = n;\n    n\n};\n",
        ),
    ]);
    lacks(&out, "Ref", "memory");
}

/// The token `t` is at `a`, and the call asks one at `b`: `same` proves the
/// two the one argument, and the cast that says so is `cast` of the
/// prelude, which this library does not declare (`lang.md` 4.6).
#[test]
fn a_token_found_by_a_proof_of_its_argument_needs_the_cast_of_the_prelude() {
    let out = as_written(&[
        (
            "lib/prelude.lus",
            "pub Unit = ghost type { pub Unit };\n\
             pub Equal = type (T: Type, left: T, right: T) {\n\
             \x20   pub Refl: Self(left, left),\n\
             };\n\
             pub Nat = type {\n\
             \x20   pub Zero,\n\
             \x20   pub Succ(pred: Self),\n\
             };\n",
        ),
        ("lib/machine.lus", ""),
        (
            "main.lus",
            "pub extern Tok: function (n: Nat) -> tracked Type;\n\
             pub extern spend: function (n: Nat, t: Tok(n)) -> Unit;\n\
             pub f = function (a: Nat, b: Nat, same: a == b, t: Tok(a)) -> Unit {\n\
             \x20   spend(n = b)\n\
             };\n",
        ),
    ]);
    lacks(&out, "cast", "prelude");
}
