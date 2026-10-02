//! The kernel on programs written as source: each is elaborated over a
//! small library, the passes over the core accept it, and the kernel is
//! asked about every definition. What the kernel says of a term depends on
//! what the elaborator writes for it, so these are the rules of `lang.md`
//! read on the terms a program really gives: a some-type (2.3), a call that
//! is a term or is none (rule 6 of 1.3), a local with an address (2.10).

use lus_core::ids::GlobalId;
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

/// The prelude, as far as the programs go.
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
pub add = function (a: Nat, b: Nat) -> Nat {
    match a {
        .Zero { b }
        .Succ(a1) { .Succ(self(a1, b)) }
    }
};
pub sub = function (a: Nat, b: Nat) -> Nat {
    match b {
        .Zero { a }
        .Succ(b1) {
            match a {
                .Zero { .Zero }
                .Succ(a1) { self(a1, b1) }
            }
        }
    }
};
pub Le = type (m: Nat, n: Nat) {
    pub LeRefl: Self(m, m),
    pub LeStep(k: Nat, rest: Self(m, k)): Self(m, .Succ(k)),
};
pub Lt = function (m: Nat, n: Nat) -> Type {
    Le(.Succ(m), n)
};
pub half = function (n: Nat) -> Nat {
    match n {
        .Zero { .Zero }
        .Succ(m) {
            match m {
                .Zero { .Zero }
                .Succ(k) { .Succ(self(k)) }
            }
        }
    }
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
pub replicate = function (T: Type, count: Nat, item: T) -> List(T) {
    match count {
        .Zero { .Nil }
        .Succ(rest) { .Cons(item, self(rest, item)) }
    }
};
pub Content = 0 type (T: Type) {
    pub Uninit,
    pub Init(value: T),
};
pub Full = 0 type (T: Type, content: Content(T)) {
    pub Full(value: T): Self(.Init(value)),
};
pub extern Array: function (T: 1 Type, n: Nat) -> 1 Type;
";

/// The machine: `u64`, its number, the comparison a `match` runs, and the
/// half an operator stands for.
const MACHINE: &str = "\
pub extern u64: * Type;
pub extern nat: function (x: u64) -> Nat;
pub extern eq_u64: function (a: u64, b: u64) -> Dec(Eq(a, b));
pub extern half_u64: function (x: u64) -> (h: u64, eq: Eq(nat(h), half(nat(x))));
pub pow2_64: Nat = 18446744073709551616;
pub extern u64_bound: function (x: u64) -> Lt(nat(x), pow2_64);
pub extern nat_inj: function (a: u64, b: u64, same: Eq(nat(a), nat(b))) -> Eq(a, b);
pub extern sub_u64: function (a: u64, b: u64, no_underflow: Le(nat(b), nat(a)))
    -> (diff: u64, eq: Eq(nat(diff), sub(nat(a), nat(b))));
";

/// `memory.lus`, as far as the programs go.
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
pub extern Heap: tracked Type;
pub extern alloc: function (T: 1 Type, state: Heap)
    -> (state, made: Option((at: Ref(T), access: Access(at, .Uninit))));
pub extern free: function (T: 1 Type, state: Heap, at: Ref(T), access: Access(at, .Uninit))
    -> (state);
pub Allocator = * type (id: Region) {
    pub Allocator(
        State: tracked Type,
        alloc: function (T: 1 Type, state: State)
            -> (state, made: Option((at: Ref(T), access: Access(at, .Uninit)))),
        free: function (T: 1 Type, state: State, at: Ref(T), access: Access(at, .Uninit))
            -> (state),
    ),
};
pub malloc: Allocator(heap) = .Allocator(alloc, free);
";

/// A module of types with parameters to leave out, and of keepers: a trait
/// whose operation takes a token, with two instances.
const SHELF: &str = "\
(Region, heap) = std.memory;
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
pub Point = type { pub Point(x: u64, y: u64) };
";

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Ref, Part, Access, Region, heap) = std.memory;
(Keeper, Rack, Point, odd, plain) = std.shelf;
";

/// The files of a test, in memory.
struct Memory {
    map: MemoryFiles,
}

impl Files for Memory {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match self.map.get(path) {
            Some(text) => Ok(text.to_string()),
            None => Err(ReadError::NotFound),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        self.map.get(path)?;
        Some(memory_files::plain(path))
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let dir = memory_files::plain(dir);
        let prefix = if dir.is_empty() {
            String::new()
        } else {
            format!("{dir}/")
        };
        let below: Vec<&str> = self
            .map
            .paths()
            .filter_map(|path| path.strip_prefix(prefix.as_str()))
            .collect();
        if below.is_empty() {
            return None;
        }
        let mut found: Vec<String> = below
            .into_iter()
            .filter(|rest| rest.ends_with(".lus"))
            .map(str::to_string)
            .collect();
        found.sort();
        Some(found)
    }
}

/// What the kernel says of `main.lus` holding `text` over the library: the
/// definitions it refuses, each by its name with the reason. The elaborator
/// and the passes over the core accept the program, or the test stops.
fn kernel_says(text: &str) -> Vec<(String, Why)> {
    let main = format!("{NAMES}{text}");
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/shelf.lus", SHELF),
        ("main.lus", &main),
    ]);
    let roots = vec![("std".to_string(), "lib".to_string())];
    let inputs = vec!["main.lus".to_string()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&Memory { map }, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let mut diagnostics = session.diagnostics().to_vec();
        diagnostics.extend(run.diagnostics().iter().cloned());
        diagnostics.extend(lus_elab::passes::run(&mut run));
        let shown: Vec<String> = diagnostics
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(shown.is_empty(), "{}", shown.join("\n"));
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| ctx.text_of(name) == "self";
        let answer = lus_kernel::check_named(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
        );
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .map(|refusal| {
                let name = cx
                    .signature()
                    .global(refusal.global)
                    .map_or_else(String::new, |decl| ctx.text_of(decl.name));
                (name, refusal.why)
            })
            .collect()
    })
}

/// The instances of the library. The table of actions the checker gives
/// lists each as an action, and the kernel refuses that entry.
const INSTANCES: [&str; 3] = ["malloc", "plain", "odd"];

/// What the kernel refuses of the program, beside the entries of the
/// instances of the library in the table of actions.
fn beside_the_instances(text: &str) -> Vec<(String, Why)> {
    kernel_says(text)
        .into_iter()
        .filter(|(name, why)| {
            !(INSTANCES.contains(&name.as_str()) && matches!(why, Why::Actions(_)))
        })
        .collect()
}

/// The kernel accepts every definition of the program, the table of
/// actions of the instances apart.
#[track_caller]
fn accepted(text: &str) {
    assert_eq!(beside_the_instances(text), Vec::new());
}

// ---- an action is not a term ----------------------------------------------------

#[test]
#[ignore = "rule 6 of 1.3, 2.15, 4.7: an instance has no binder, a result that is not used \
            once, and a body that calls nothing, so it is no action; the checker lists \
            `malloc`, `plain` and `odd` in the table of actions"]
fn an_instance_listed_as_an_action_is_where_the_checkers_differ() {
    assert_eq!(kernel_says(""), Vec::new());
}

#[test]
fn the_kernel_refuses_the_entry_of_an_instance_in_the_table_of_actions() {
    // `.Keeper(touch = odd_touch)` is a constructor applied to the name of
    // an action. It calls nothing, so the definition is no action (rule 6
    // of `lang.md` 1.3), and an entry that says it is one is refused.
    let refused: Vec<String> = kernel_says("")
        .into_iter()
        .filter(|(_, why)| matches!(why, Why::Actions(_)))
        .map(|(name, _)| name)
        .collect();
    assert_eq!(refused, INSTANCES);
}

#[test]
fn a_type_applied_to_an_instance_that_holds_actions_stands_in_a_type() {
    // A type former is a callee of class `0`: no binder of it is in the
    // program, so no argument of it is a code address the call could run,
    // and the call is a term whatever its arguments hold (rule 6 of
    // `lang.md` 1.3, 2.3, 2.5). `odd` holds `odd_touch`, which takes a
    // token.
    accepted(
        "pub count = function (held: 0 Rack(T = u64, K = odd)) -> Nat {\n\
         \x20   length(held.items)\n\
         };\n",
    );
}

#[test]
#[ignore = "1.2, rule 6 of 1.3: every binder of an erased function is held at `0`, so a call \
            of one is a term whatever its arguments hold; the checker refuses `Kept(odd)` in \
            a type (LUS4021)"]
fn an_erased_function_given_an_instance_is_where_the_checkers_differ() {
    accepted(
        "pub Kept = function (id: Region, K: Keeper(id)) -> 0 Type { Eq(K, K) };\n\
         pub kept = function (same: Kept(odd)) -> Nat { .Zero };\n",
    );
}

#[test]
#[ignore = "4.7: `State` of `malloc` is `Heap`, by conversion; the checker lists `malloc` as an \
            action, so it never unfolds, and refuses the projection in a type (LUS4021)"]
fn the_state_of_an_instance_is_where_the_checkers_differ() {
    assert_eq!(
        kernel_says("pub same: Eq(memory.malloc.State, memory.Heap) = .Refl;\n"),
        Vec::new()
    );
}

// ---- a local with an address ------------------------------------------------------

#[test]
fn a_local_with_an_address_is_read_beside_an_operator_in_a_branch() {
    // `x` is a cell, so its read is a call of `read`, bound in front of
    // the statement with its equation taken apart, as `.Refl = same;` does
    // (`lang.md` 2.7, 2.10). The operator is bound after it, and the proof
    // it owes stands in the branch of that equation: there the value read
    // is the content, by conversion (2.6).
    accepted(
        "pub extern pass: function (v: u64, w: u64) -> u64;\n\
         pub extern touch: function (at: Ref(u64), old: 0 u64, access: Access(at, old))\n\
         \x20   -> (access: Access(at, old));\n\
         pub demo = function (n: u64, x: u64) -> u64 {\n\
         \x20   touch(at = x.ref);\n\
         \x20   match eq_u64(a = n, b = 0) {\n\
         \x20       .Yes { 0 }\n\
         \x20       .No { pass(v = x, w = n - 1) }\n\
         \x20   }\n\
         };\n",
    );
}

// ---- a some-type ------------------------------------------------------------------

#[test]
fn a_local_of_a_some_type_is_a_cell_of_it() {
    // `shelf.ref` is a `Ref(Shelf(T = u64))`: the cell holds some `Shelf`,
    // the tuple of its `items`, erased, and of the value, named `self`
    // (`lang.md` 2.3, 2.10).
    accepted(
        "pub Shelf = type (T: * Type, items: List(T)) {\n\
         \x20   pub Shelf(len: u64, len_ok: Eq(nat(len), length(items))),\n\
         };\n\
         pub extern peek: function (\n\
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
}

#[test]
#[ignore = "2.3, 2.10: the cell type of a dependent field is a some-type, with its value in \
            `self`; the checker names the value by the field, `(cap: 0 u64, data: ..)`, \
            which is a record"]
fn the_address_of_a_dependent_field_is_where_the_checkers_differ() {
    accepted(
        "pub Buf = type { pub Buf(cap: u64, data: Ref(Array(u64, nat(cap)))) };\n\
         pub demo = function (p: Ref(Buf)) -> u64 {\n\
         \x20   a = p.data.ref;\n\
         \x20   0\n\
         };\n",
    );
}

// ---- an array in an erased position -----------------------------------------------

#[test]
fn a_repeat_of_a_count_that_is_no_number_is_the_content_of_an_array_of_that_length() {
    // `[.Uninit; n]` is a list of `n` contents, whatever `n` is, so it is
    // the content of an `Array(T, n)` (`lang.md` 2.10, 2.11). It is a call
    // of `replicate`, whose body waits on `n`.
    accepted(
        "pub extern fresh: function (T: 1 Type, n: Nat)\n\
         \x20   -> (at: Ref(Array(T, n)), access: Access(at, [.Uninit; n]));\n",
    );
}

#[test]
fn a_list_of_a_length_nothing_decides_is_no_content_of_an_array() {
    // An `Array(T, n)` in an erased position is a list of contents of
    // length `n` (`lang.md` 2.10): a list whose length nothing decides
    // equal to `n` is not one.
    assert_eq!(
        beside_the_instances(
            "pub extern stale: function (T: 1 Type, n: Nat, at: Ref(Array(T, n)),\n\
             \x20   cells: List(Content(T)), access: Access(at, cells)) -> (access);\n",
        ),
        vec![("stale".to_string(), Why::Mismatch)]
    );
}
