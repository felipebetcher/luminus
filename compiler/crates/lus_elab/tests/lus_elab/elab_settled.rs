//! Programs at the edges of the moves of the checker, of marks and
//! defaults, of local functions and of the paths of control, each run from
//! source over the library, through the passes over the core and the
//! kernel, with what `lang.md` makes of it.

use crate::std_lib;
use std_lib::{Out, run};

/// A run with no error, which the kernel accepts too.
fn clean(text: &str) {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

/// The codes of a run, in order.
fn codes(text: &str) -> Out {
    run(text)
}

// ---- the moves of the checker (`lang.md` 2.10 and 4.6) ---------------------------

/// A cell of an array whose length is not closed, written and then
/// forgotten before the free, at a literal index and at one that runs.
#[test]
fn a_cell_of_an_array_of_a_length_not_closed_is_forgotten_before_the_free() {
    clean(
        "public block = function (state: Heap, count: u64, more: 0 < natural(count)) -> (state) {\n\
         \x20   .Some(value = (at = buffer)) = memory.allocate_array(count, T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   mutable buffer[0] = 10;\n\
         \x20   memory.deallocate_array(at = buffer);\n\
         };\n\
         public block2 = function (state: Heap, count: u64, i: u64, inside: natural(i) < natural(count)) -> (state) {\n\
         \x20   .Some(value = (at = buffer)) = memory.allocate_array(count, T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   mutable buffer[i] = 10;\n\
         \x20   memory.deallocate_array(at = buffer);\n\
         };\n",
    );
}

/// Half of an `Allocation` asked of a whole one is split off, and joined back
/// before the free.
#[test]
fn half_of_an_alloc_is_split_and_joined_before_the_free() {
    clean(
        "public external hold: function (at: Pointer(u64), allocation: Allocation(at, part = memory.part_half(1))) -> (allocation);\n\
         public two_halves_sum_to_whole = function (state: Heap) -> (state) {\n\
         \x20   .Some(value = (at = cell)) = memory.allocate(T = u64).made else {\n\
         \x20       .None { }\n\
         \x20   };\n\
         \x20   hold(at = cell);\n\
         \x20   memory.deallocate(at = cell);\n\
         };\n",
    );
}

/// Three requests of one access in one call split it into three, and two
/// requests of an access at a part that is a variable halve it: each is
/// joined back where the whole is asked.
#[test]
fn requests_of_one_access_in_one_call_split_it_and_join_it() {
    clean(
        "public external three: function (at: Pointer(u64), old: Content(u64),\n\
         \x20   a: Access(at, old, part = _), b: Access(at, old, part = _), c: Access(at, old, part = _))\n\
         \x20   -> (a, b, c);\n\
         public demo = function (p: Pointer(u64), v: Content(u64), access: Access(p, v)) -> (access: Access(p, v)) {\n\
         \x20   three(at = p);\n\
         };\n\
         public external two: function (at: Pointer(u64), old: Content(u64),\n\
         \x20   a: Access(at, old, part = _), b: Access(at, old, part = _))\n\
         \x20   -> (a, b);\n\
         public halved = function (p: Pointer(u64), v: Content(u64), q: Part, access: Access(p, v, q)) -> (access: Access(p, v, q)) {\n\
         \x20   two(at = p);\n\
         };\n",
    );
}

/// A read through a `Frozen`, of the cell and of a field of it.
#[test]
fn a_cell_and_a_field_are_read_through_a_frozen() {
    clean(
        "public demo = function (p: Pointer(u64), v: u64, pinned: Frozen(p, v)) -> (got: u64, same: got == v) {\n\
         \x20   x = p.dereference;\n\
         \x20   (got = x, same = .Reflexivity)\n\
         };\n\
         public Pair = type { public Pair(left: u64, right: u64) };\n\
         public demo2 = function (p: Pointer(Pair), v: Pair, pinned: Frozen(p, v)) -> u64 {\n\
         \x20   p.right\n\
         };\n",
    );
}

// ---- marks and defaults (`lang.md` 1.2 and 2.3) ------------------------------------

/// A request that waits for the end of its statement is answered before the
/// default of a binder its type names is put in, and a binder whose type
/// becomes `Unit` only when the request is answered is built.
#[test]
fn a_request_that_waits_is_answered_before_a_default_and_a_unit_is_built() {
    clean(
        "public external Tok: tracked Type;\n\
         public external Pending: function (P: tracked Type) -> tracked Type;\n\
         public external take: function (P: tracked Type, pending: Pending(P)) -> P;\n\
         public external give: function (Q: tracked Type = Unit, t: Q) -> u64;\n\
         public demo = function (waiting: Pending(Tok)) -> u64 {\n\
         \x20   give(t = take())\n\
         };\n\
         public external settle: function (P: tracked Type, pending: Pending(P), held: tracked P) -> u64;\n\
         public unit = function (waiting: Pending(Unit)) -> u64 {\n\
         \x20   settle()\n\
         };\n\
         public external settle_out: function (P: tracked Type, pending: Pending(P), held: tracked P) -> (got: u64, out: P);\n\
         public external give_any: function (Q: tracked Type, t: Q) -> u64;\n\
         public later = function (waiting: Pending(Unit)) -> u64 {\n\
         \x20   give_any(t = settle_out().out)\n\
         };\n",
    );
}

/// A request whose type holds an open argument of its own call is answered
/// at the call, by the token it finds: with two tokens that answer, it is
/// LUS4020 even where the rest of the statement would fix the argument
/// (`lang.md` 4.6).
#[test]
fn a_request_with_an_open_argument_of_its_call_is_answered_at_the_call() {
    let out = codes(
        "public external Tok: tracked Type;\n\
         public external Tok2: tracked Type;\n\
         public external Pending: function (P: tracked Type) -> tracked Type;\n\
         public external take: function (P: tracked Type = Unit, pending: Pending(P)) -> (got: P);\n\
         public external give: function (t: Tok) -> u64;\n\
         public demo = function (waiting: Pending(Tok), other: Pending(Tok2)) -> (got: u64, other) {\n\
         \x20   r = give(t = take().got);\n\
         \x20   (got = r)\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS4020"], "{}", out.text);
}

/// A request that waits for the end of its statement finds a token that is
/// a field of a value held `tracked`, which the search opens.
#[test]
fn a_request_that_waits_finds_a_token_the_search_opens() {
    clean(
        "public external Tok: tracked Type;\n\
         public external Pending: function (P: tracked Type) -> tracked Type;\n\
         public external take: function (P: tracked Type, pending: Pending(P)) -> P;\n\
         public external give: function (Q: tracked Type = Unit, t: Q) -> u64;\n\
         public Box = tracked type { public Box(waiting: Pending(Tok), n: u64) };\n\
         public demo = function (b: Box) -> u64 {\n\
         \x20   give(t = take())\n\
         };\n",
    );
}

// ---- functions in a body (`lang.md` 2.5 and 2.8) ---------------------------------

/// A local erased function and a local tracked function that call
/// themselves are each of the kind their mark says.
#[test]
fn local_functions_that_call_themselves_keep_their_mark() {
    clean(
        "public external Pending: function (n: Natural) -> tracked Type;\n\
         public external step: tracked function (n: Natural, p: Pending(.Successor(n))) -> (p: Pending(n));\n\
         public demo = function (n: Natural) -> u64 {\n\
         \x20   zero = ghost function (m: Natural) -> u64 {\n\
         \x20       match m { .Zero { 0 } .Successor(k) { self(k) } }\n\
         \x20   };\n\
         \x20   same: zero(n) == zero(n) = .Reflexivity;\n\
         \x20   7\n\
         };\n\
         public demo2 = tracked function (n: Natural, p: Pending(n)) -> (p: Pending(.Zero)) {\n\
         \x20   down = tracked function (m: Natural, q: Pending(m)) -> (q: Pending(.Zero)) {\n\
         \x20       match m {\n\
         \x20           .Zero { (q) }\n\
         \x20           .Successor(k) { step(n = k, p = q); self(m = k) }\n\
         \x20       }\n\
         \x20   };\n\
         \x20   down(m = n, q = p)\n\
         };\n",
    );
}

/// A call through a function value that is not known, inside an
/// expression, is bound in front of its statement: one that takes a token,
/// and one that is given a code address that is not closed.
#[test]
fn a_call_through_a_function_value_inside_an_expression_is_bound_in_front() {
    clean(
        "public demo = function (state: Heap, f: function (state: Heap) -> (state, got: u64)) -> (state, got: u64) {\n\
         \x20   r = add_wrap(a = f().got, b = 1).sum;\n\
         \x20   (got = r)\n\
         };\n\
         public demo2 = function (x: u64, f: function (x: u64) -> u64) -> u64 {\n\
         \x20   add_wrap(a = f(x), b = 1).sum\n\
         };\n",
    );
}

/// A function whose only action is a call through a field of a key, and
/// whose type shows no value used once, is an action: a call of it inside
/// an argument is bound in front of its statement, and two calls of it are
/// two values (rule 6 of `lang.md` 1.3). A plain block statement that uses
/// a token leaves it to the statement after.
#[test]
fn a_call_through_a_field_of_a_key_makes_an_action() {
    clean(
        "public Handle = linear type { Handle(fd: u64) };\n\
         public external open: function (x: u64) -> Handle;\n\
         public external close: function (h: Handle) -> u64;\n\
         public Ops = free type { public Ops(open: function (x: u64) -> Handle, close: function (h: Handle) -> u64) };\n\
         public ops: Ops = .Ops(open, close);\n\
         public f = function (x: u64, k: constant Ops) -> u64 { k.close(h = k.open(x)) };\n\
         public g = function (x: u64) -> u64 { add_wrap(a = f(x, k = ops), b = 1).sum };\n\
         public block = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) {\n\
         \x20   { puts(text = \"a\"); };\n\
         \x20   puts(text = \"b\");\n\
         };\n",
    );
}

/// A `free` field of a value held `tracked` is held at `ghost` where a pattern
/// binds it (`lang.md` 2.4): it is not in the program.
#[test]
fn a_copyable_field_of_a_tracked_value_is_not_in_the_program() {
    let out = codes(
        "public Box = tracked type { public Box(t: Host(.Nil), n: u64) };\n\
         public field = function (b: Box) -> (got: u64, b: Box) {\n\
         \x20   .Box(n, t = held) = b;\n\
         \x20   (got = n, b = .Box(n, t = held))\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS4001"], "{}", out.text);
}

// ---- goals and constants (`lang.md` 3.1 and 2.15) --------------------------------

/// A local whose type holds an unknown does not stop a goal after it from
/// being decided where it stands.
#[test]
fn a_local_whose_type_holds_an_unknown_leaves_later_goals_decided() {
    clean(
        "public size_of = function (T: Type, items: ghost List(T), x: u64) -> u64 { x };\n\
         public block = function (state: Heap) -> (state, got: u64) {\n\
         \x20   .Some(value = (at = buffer)) = memory.allocate_array(count = 4, T = u64).made else {\n\
         \x20       .None { (got = 10) }\n\
         \x20   };\n\
         \x20   empty = List.Nil;\n\
         \x20   mutable buffer[1] = 10;\n\
         \x20   first = buffer[1];\n\
         \x20   memory.deallocate_array(at = buffer);\n\
         \x20   r = size_of(x = first, T = u64, items = empty);\n\
         \x20   (got = r)\n\
         };\n",
    );
}

/// A binding of type `constant T` given a term that is no value form: one that
/// mentions a variable of the program is LUS2030, and a closed one that is
/// stuck is LUS2029.
#[test]
fn a_constant_given_what_the_checker_cannot_compute_says_why() {
    let out = codes(
        "public demo = function (x: u64) -> u64 {\n\
         \x20   k: constant u64 = add_wrap(a = x, b = 1).sum;\n\
         \x20   k\n\
         };\n\
         public external input: function () -> u64;\n\
         public demo2 = function (x: u64) -> u64 {\n\
         \x20   k: constant u64 = input();\n\
         \x20   k\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS2030", "LUS2029"], "{}", out.text);
}

/// A proof taken apart that says a list is written out gives its length to
/// the arithmetic.
#[test]
fn the_length_of_a_list_a_proof_writes_out_is_decided() {
    clean(
        "public four = function (items: List(u64) = _, a: u64 = _, is: items == [a, a, a, a]) -> length(items) == 4 {\n\
         \x20   .Reflexivity = is;\n\
         \x20   _\n\
         };\n",
    );
}

// ---- paths of control (`lang.md` 2.6 and 4.6) -------------------------------------

/// A pattern binding over a `match` whose other branch never returns, and
/// the same `match` bound to a name: the token the branch did not take is
/// there after it.
#[test]
fn a_binding_over_a_match_with_a_branch_that_never_returns_keeps_the_token() {
    clean(
        "effects = std.effects;\n\
         public pair = function (x: u64) -> (left: u64, right: u64) { (left = x, right = x) };\n\
         public external halt: function (done: List(Event), host: Host(done)) -> Empty;\n\
         public p1 = function (done: List(Event), host: Host(done), c: u64) -> (host: Host(append(_, done)), got: u64) {\n\
         \x20   (left = a) = match c == 0 { .Yes { pair(x = c) } .No { match halt() { } } };\n\
         \x20   puts(text = \"x\");\n\
         \x20   (got = a)\n\
         };\n\
         pub p2 = function (done: List(Event), host: Host(done), c: u64) -> (host: Host(append(_, done)), got: u64) {\n\
         \x20   v = match c == 0 { .Yes { pair(x = c) } .No { match halt() { } } };\n\
         \x20   puts(text = \"x\");\n\
         \x20   (got = v.left)\n\
         };\n",
    );
}

/// A `match` whose every branch never returns, as the last expression of a
/// body, a branch that ends in a call that gives `Empty`, and a token that
/// only a branch that never returns used: the token is in hand after the
/// last two.
#[test]
fn branches_that_never_return_leave_the_tokens_after_the_match() {
    clean(
        "effects = std.effects;\n\
         public external Tok: tracked Type;\n\
         public external use_tok: function (t: Tok) -> u64;\n\
         public external halt: function (done: List(Event), host: Host(done)) -> Empty;\n\
         public never = function (done: List(Event), host: Host(done), c: u64) -> (host: Host(append(_, done)), got: u64) {\n\
         \x20   puts(text = \"b\");\n\
         \x20   match c == 0 {\n\
         \x20       .Yes { match halt() { } }\n\
         \x20       .No { match halt() { } }\n\
         \x20   }\n\
         };\n\
         pub bare = function (done: List(Event), host: Host(done), c: u64) -> (host: Host(append(_, done)), got: u64) {\n\
         \x20   v: u64 = match c == 0 {\n\
         \x20       .Yes { c }\n\
         \x20       .No { match halt() { } }\n\
         \x20   };\n\
         \x20   puts(text = \"b\");\n\
         \x20   (got = v)\n\
         };\n\
         pub only = function (done: List(Event), host: Host(done), c: u64, t: Tok) -> (host: Host(append(_, done)), got: u64) {\n\
         \x20   match c == 0 {\n\
         \x20       .Yes { use_tok(); match halt() { } }\n\
         \x20       .No { }\n\
         \x20   };\n\
         \x20   r = use_tok();\n\
         \x20   (got = r)\n\
         };\n",
    );
}

/// A `match` whose every branch never returns never returns itself, as a
/// `match` with no branch does: the tokens its branches took are owed to no
/// one, and none is in hand after it (`lang.md` 2.6). So a call after it that
/// asks the `Host` both branches took finds none (LUS4018), as after a bare
/// `match halt() { }`.
#[test]
fn no_token_a_match_that_never_returns_took_is_in_hand_after_it() {
    let out = codes(
        "effects = std.effects;\n\
         public external halt: function (done: List(Event), host: Host(done)) -> Empty;\n\
         public never = function (done: List(Event), host: Host(done), c: u64) -> (host: Host(append(_, done)), got: u64) {\n\
         \x20   match c == 0 {\n\
         \x20       .Yes { match halt() { } }\n\
         \x20       .No { match halt() { } }\n\
         \x20   };\n\
         \x20   puts(text = \"b\");\n\
         \x20   (got = c)\n\
         };\n\
         pub bare = function (done: List(Event), host: Host(done), c: u64) -> (host: Host(append(_, done)), got: u64) {\n\
         \x20   v: u64 = match halt() { };\n\
         \x20   puts(text = \"b\");\n\
         \x20   (got = v)\n\
         };\n",
    );
    assert_eq!(out.codes, vec!["LUS4018", "LUS4018"], "{}", out.text);
}

/// A `tracked` field left out of a pattern under `as` stays in the value
/// the name holds (`lang.md` 2.6): the search finds it there, and not a
/// second time by the path of the value taken apart; used through the name
/// and by itself it is used twice.
#[test]
fn a_tracked_field_left_out_under_as_is_in_the_value_the_name_holds() {
    let lib = "public external Tok: tracked Type;\n\
               public external use_tok: function (t: Tok) -> u64;\n\
               public Box = tracked type { public Box(t: Tok, n: u64) };\n\
               public external drop_box: tracked function (b: Box);\n";
    clean(&format!(
        "{lib}public whole_given = function (b: Box) -> u64 {{\n\
         \x20   .Box(n) as whole = b;\n\
         \x20   drop_box(b = whole);\n\
         \x20   0\n\
         }};\n\
         public found = function (b: Box) -> u64 {{\n\
         \x20   .Box(n) as whole = b;\n\
         \x20   use_tok()\n\
         }};\n"
    ));
    let out = codes(&format!(
        "{lib}public twice = function (b: Box) -> u64 {{\n\
         \x20   .Box(n) as whole = b;\n\
         \x20   r = use_tok();\n\
         \x20   drop_box(b = whole);\n\
         \x20   r\n\
         }};\n"
    ));
    assert_eq!(out.codes, vec!["LUS4001"], "{}", out.text);
}

/// Two branches of which one uses a token and the other leaves it are one
/// error whatever their order (LUS4023).
#[test]
fn branches_that_leave_different_tokens_are_one_error_in_either_order() {
    let lib = "public external Tok: tracked Type;\n\
               public external use_tok: function (t: Tok) -> u64;\n";
    for (first, second) in [("use_tok()", "0"), ("0", "use_tok()")] {
        let out = codes(&format!(
            "{lib}public p = function (c: Bool, t: Tok) -> u64 {{\n\
             \x20   match c {{\n\
             \x20       .Yes {{ {first} }}\n\
             \x20       .No {{ {second} }}\n\
             \x20   }}\n\
             }};\n"
        ));
        assert_eq!(out.codes, vec!["LUS4023"], "{}", out.text);
    }
}
