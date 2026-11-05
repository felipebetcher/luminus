//! A form that stands for a name of the library, in a run whose library
//! lacks that name: LUS1004 names it and the module it is of (`lang.md`
//! section 8). The small library of `elab_lib` has no `List`, no `Pointer` and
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
    let out = main("public f = function (n: Natural) -> Natural { [n; n] };\n");
    lacks(&out, "List", "prelude");
}

#[test]
fn the_step_ref_needs_the_ref_of_memory() {
    let out =
        main("public f = function (x: Natural) -> Natural {\n    p = x.pointer;\n    x\n};\n");
    lacks(&out, "Pointer", "memory");
}

/// The library has `Array` and no `Pointer`.
#[test]
fn a_write_through_an_index_needs_the_ref_of_memory() {
    let prelude = format!(
        "{PRELUDE}public external Array: function (T: linear Type, n: Natural) -> linear Type;\n"
    );
    let out = files(&[
        ("lib/prelude.lus", &prelude),
        (
            "main.lus",
            "public f = function (a: Array(Natural, 2), i: u64, n: Natural) -> Natural {\n    mutable a[i] = n;\n    n\n};\n",
        ),
    ]);
    lacks(&out, "Pointer", "memory");
}

/// The token `t` is at `a`, and the call asks one at `b`: `same` proves the
/// two the one argument, and the cast that says so is `cast` of the
/// prelude, which this library does not declare (`lang.md` 4.6).
#[test]
fn a_token_found_by_a_proof_of_its_argument_needs_the_cast_of_the_prelude() {
    let out = as_written(&[
        (
            "lib/prelude.lus",
            "public Unit = ghost type { public Unit };\n\
             public Equal = type (T: Type = _, left: T, right: T) {\n\
             \x20   public Reflexivity: Self(left, left),\n\
             };\n\
             public Natural = type {\n\
             \x20   public Zero,\n\
             \x20   public Successor(predecessor: Self),\n\
             };\n",
        ),
        ("lib/machine.lus", ""),
        (
            "main.lus",
            "public external Tok: function (n: Natural) -> tracked Type;\n\
             public external spend: function (n: Natural, t: Tok(n)) -> Unit;\n\
             public f = function (a: Natural, b: Natural, same: a == b, t: Tok(a)) -> Unit {\n\
             \x20   spend(n = b)\n\
             };\n",
        ),
    ]);
    lacks(&out, "cast", "prelude");
}
