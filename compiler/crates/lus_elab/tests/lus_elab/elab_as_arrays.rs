//! The name of an `as` is taken out of the body of its branch: each use of
//! it is the value it names (`lang.md` 2.6). The body may hold the array
//! type and the array literals of `lang.md` 2.10, and they are rewritten as
//! any other term. The program is written over `std/` as it is.

use crate::std_lib;
use std_lib::run_main;

/// A branch under an `as` name holds `Array(T, n)`, `[a, b]` and `[e; n]`,
/// and the name is used inside both literals.
#[test]
fn a_branch_under_an_as_name_holds_array_literals() {
    let out = run_main(
        "(Host, exit, Exited) = std.effects;\n\
         \n\
         pick = function (o: Option(u64)) -> u64 {\n\
         \x20   match o {\n\
         \x20       .Some as whole {\n\
         \x20           xs: Array(u64, 2) = [1, 2];\n\
         \x20           ys: Array(Option(u64), 3) = [whole; 3];\n\
         \x20           zs: Array(Option(u64), 2) = [whole, .None];\n\
         \x20           xs[0]\n\
         \x20       }\n\
         \x20       .None { 0 }\n\
         \x20   }\n\
         };\n\
         \n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   inputs: Array(u64, 2) = [1, 2];\n\
         \x20   i = inputs[0];\n\
         \x20   exit(status = pick(o = .Some(value = i)))\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    // `whole` is gone, and each literal holds the value it named.
    assert!(
        out.dump
            .contains("ys: Array(Option(u64), 3) = [Some(u64, o.value); 3];"),
        "{}",
        out.dump
    );
    assert!(
        out.dump
            .contains("zs: Array(Option(u64), 2) = [Some(u64, o.value), None(u64)];"),
        "{}",
        out.dump
    );
}
