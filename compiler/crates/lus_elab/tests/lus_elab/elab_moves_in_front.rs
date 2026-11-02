//! A move put in front of its statement (`lang.md` 4.6), from source: the
//! request that asks it goes on under it, and the statement is not
//! elaborated again.

use crate::std_lib::run;

/// A record of two words.
const POINT: &str = "\
pub Point = type { Point(x: u64, y: u64) };
";

/// A read of `p.x` asks the access to the cell of `x`, which only a cut of
/// the access to `p` gives: the cut is put in front of `value = p.x;` and
/// the read goes on under it. The mend that the result asks reads a content
/// the statement solved, so it is written as the statement is elaborated
/// again under it: one rewind at the most.
#[test]
fn a_cut_by_field_is_put_in_front_of_its_statement() {
    let base = run(POINT);
    let out = run(&format!(
        "{POINT}\
         pub get = function (p: Ref(Point), old: 0 Point, access: Access(p, old)) -> (got: u64, access) {{\n\
         \x20   value = p.x;\n\
         \x20   (got = value)\n\
         }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    assert!(out.dump.contains("cut("), "{}", out.dump);
    assert!(out.dump.contains("mend("), "{}", out.dump);
    let put = out.counts.moves_in_front - base.counts.moves_in_front;
    let rewound = (out.counts.moves - out.counts.moves_in_front)
        - (base.counts.moves - base.counts.moves_in_front);
    assert!(put >= 1, "{:?}", out.counts);
    assert!(rewound <= 1, "{:?}", out.counts);
}
