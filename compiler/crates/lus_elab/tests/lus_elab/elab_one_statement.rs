//! What one statement asks of a cell and of the tokens it gives back
//! (`lang.md` 2.10 and 4.6): a move that the end of the statement asks is
//! written after the parts bound in front of it, a cell that holds a value
//! used once cannot be emptied, and a proof that a cell is full that a call
//! leaves out is decided once the token it asks is found.

use crate::std_lib;
use std_lib::run;

fn accepted(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_read_of_a_field_and_the_whole_in_one_statement_cut_and_mend_once() {
    accepted(
        "pub Pair = free type { pub Pair(a: u64, b: u64) };\n\
         pub peek = function (at: Ref(u64), access: Access(at, .Init(1))) -> (got: u64, access) { (got = 1) };\n\
         pub both = function (p: Ref(Pair), whole: Access(p, .Init(.Pair(a = 1, b = 2)))) -> (whole, got: u64) {\n\
         \x20   (got = peek(at = p.a.ref).got)\n\
         };\n",
    );
}

/// A call bound in front, and a call used as a statement, are named by
/// their text in the source, laid out in one form: no comment, no line
/// break, no space inside the parentheses and no comma before a closing
/// one (`lang.md` 2.7). The core term of the call would write the token it
/// found by the name of the call before it.
#[test]
fn a_call_with_no_name_is_named_by_its_text_in_one_form() {
    let out = run(
        "pub extern peek: function (at: Ref(u64), held: ghost u64, access: Access(at, held))\n\
         \x20   -> (got: u64, access);\n\
         pub extern double: function (n: u64) -> u64;\n\
         pub bound = function (at: Ref(u64), access: Access(at, .Init(1))) -> (access, got: u64) {\n\
         \x20   (got = double(n = peek(\n\
         \x20       at, // the cell\n\
         \x20   ).got))\n\
         };\n\
         pub statement = function (at: Ref(u64), access: Access(at, .Init(1))) -> (access) {\n\
         \x20   peek( at ,\n\
         \x20   );\n\
         };\n",
    );
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
    for function in ["bound", "statement"] {
        let body = out
            .dump
            .lines()
            .find(|line| line.starts_with(&format!("{function} = ")))
            .unwrap_or_default();
        assert!(body.contains("{ peek(at): "), "{body}");
        assert!(!body.contains("peek( "), "{body}");
    }
}

#[test]
fn a_register_and_the_whole_device_in_one_statement() {
    accepted(
        "device = std.device;\n\
         Device = std.device.Device;\n\
         pub Block = free type { pub Block(status: u64, data: u64) };\n\
         pub extern BLOCK: Ref(Block);\n\
         pub both = function (whole: Device(BLOCK)) -> (whole, got: u64) {\n\
         \x20   (got = device.read(at = BLOCK.status.ref).got)\n\
         };\n",
    );
}

/// Two calls bound in front of one statement, one at a field and one at the
/// whole record, in either order. Each is a statement of its own
/// (`lang.md` 2.7), so the move the second asks is written after the first:
/// the mend after the read of the field, the cut after the read of the
/// whole. In front of the whole statement the mend would undo the cut, and
/// the two would be written in turn until the limit of moves.
#[test]
fn a_call_at_a_field_and_a_call_at_the_whole_are_bound_in_turn() {
    accepted(
        "pub Pair = free type { pub Pair(a: u64, b: u64) };\n\
         pub peek = function (at: Ref(u64), x: Content(u64), access: Access(at, x, part = _))\n\
         \x20   -> (got: u64, access) { (got = 1) };\n\
         pub peek_all = function (at: Ref(Pair), x: Content(Pair), access: Access(at, x, part = _))\n\
         \x20   -> (got: u64, access) { (got = 2) };\n\
         pub field_first = function (p: Ref(Pair), whole: Access(p, .Init(_)))\n\
         \x20   -> (one: u64, all: u64, whole) {\n\
         \x20   (one = peek(at = p.a.ref).got, all = peek_all(at = p).got)\n\
         };\n\
         pub whole_first = function (p: Ref(Pair), whole: Access(p, .Init(_)))\n\
         \x20   -> (all: u64, one: u64, whole) {\n\
         \x20   (all = peek_all(at = p).got, one = peek(at = p.a.ref).got)\n\
         };\n",
    );
}

/// The same for a `Device`: a register of a block and the whole block,
/// read in one statement in either order (`lang.md` 4.2 and 4.6).
#[test]
fn a_register_and_the_whole_block_are_read_in_turn() {
    accepted(
        "device = std.device;\n\
         Device = std.device.Device;\n\
         pub Block = free type { pub Block(status: u32, data: u32) };\n\
         pub extern BLOCK: Ref(Block);\n\
         pub field_first = function (held: Device(BLOCK)) -> (one: u32, all: Block, held) {\n\
         \x20   (one = device.read(at = BLOCK.status.ref).got, all = device.read(at = BLOCK).got)\n\
         };\n\
         pub whole_first = function (held: Device(BLOCK)) -> (all: Block, one: u32, held) {\n\
         \x20   (all = device.read(at = BLOCK).got, one = device.read(at = BLOCK.status.ref).got)\n\
         };\n",
    );
}

#[test]
fn a_cell_that_holds_a_value_used_once_cannot_be_freed() {
    let out = run("pub Rec = linear type { pub Rec(item: u64, t: Heap) };\n\
         pub f = function (cell: Ref(Rec), access: Access(cell, .Uninit), alloc: Alloc(cell), heap: Heap, t: Heap)\n\
         \x20   -> (heap: Heap) {\n\
         \x20   mut cell.deref = .Rec(item = 1, t = t);\n\
         \x20   memory.deallocate(at = cell);\n\
         };\n");
    assert_eq!(out.codes, vec!["LUS4006".to_string()], "{}", out.text);
    assert!(out.text.contains("it cannot be freed"), "{}", out.text);
}

#[test]
fn move_out_after_a_write_finds_the_cell_full() {
    accepted(
        "(open_heap, close_heap) = std.effects;\n\
         main = function (host: Host(.Nil)) -> (host: Host(_)) {\n\
         \x20   open_heap();\n\
         \x20   match memory.allocate(T = u64).made {\n\
         \x20       .Some(value = (at)) {\n\
         \x20           mut at.deref = 1000;\n\
         \x20           (got = moved) = memory.move_out(at);\n\
         \x20           memory.deallocate(at);\n\
         \x20           close_heap();\n\
         \x20       }\n\
         \x20       .None { close_heap(); }\n\
         \x20   };\n\
         };\n",
    );
}

/// The argument of a binder written `ghost` is only mentioned: no read is bound
/// in front for it, and a path there goes through no address (`lang.md`
/// 2.10).
#[test]
fn a_read_in_an_argument_for_an_erased_binder_is_no_read() {
    let out = run(
        "pub extern need: function (x: u64, v: ghost u64, same: Eq(v, x)) -> u64;\n\
         pub demo = function (p: Ref(u64), c: u64, a: Access(p, c)) -> (got: u64, a) {\n\
         \x20   r = need(x = c, v = p.deref);\n\
         \x20   (got = r)\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS2011".to_string()], "{}", out.text);
}
