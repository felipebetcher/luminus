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
pub absurd = function (T: Type, e: Empty) -> T { match e { } };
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
pub sym = function (T: Type, a: T, b: T, eq: Eq(a, b)) -> Eq(b, a) {
    match eq {
        .Refl { .Refl }
    }
};
pub trans = function (T: Type, a: T, b: T, c: T, ab: Eq(a, b), bc: Eq(b, c)) -> Eq(a, c) {
    match bc {
        .Refl { ab }
    }
};
pub cast = function (
    T: Type,
    from: 0 T,
    to: 0 T,
    Family: function (x: T) -> Type,
    value: Family(from),
    eq: Eq(from, to),
) -> Family(to) {
    match eq {
        .Refl { value }
    }
};
pub cong = function (A: Type, B: Type, f: 0 function (x: A) -> B, a: A, b: A, eq: Eq(a, b))
    -> Eq(f(a), f(b)) {
    match eq {
        .Refl { .Refl }
    }
};
pub le_of_succ_le = function (m: Nat, n: Nat, le: Le(.Succ(m), n)) -> Le(m, n) {
    match le {
        .LeRefl { .LeStep(.LeRefl) }
        .LeStep(rest) { .LeStep(self(rest)) }
    }
};
pub le_pred_both = function (m: Nat, n: Nat, le: Le(.Succ(m), .Succ(n))) -> Le(m, n) {
    match le {
        .LeRefl { .LeRefl }
        .LeStep(rest) { le_of_succ_le(rest) }
    }
};
pub lt_pred = function (a: Nat, b: Nat, lt: Lt(.Succ(a), .Succ(b))) -> Lt(a, b) {
    le_pred_both(lt)
};
eq_succ = 0 function (a: Nat, b: Nat, known: Dec(Eq(a, b))) -> Dec(Eq(Nat.Succ(a), Nat.Succ(b))) {
    match known {
        .Yes(proof = same) { .Yes }
        .No(refutation = differ) { .No(refutation = function (same) { absurd() }) }
    }
};
pub eq_nat = 0 function (a: Nat, b: Nat) -> Dec(Eq(a, b)) {
    match a {
        .Zero {
            match b {
                .Zero { .Yes(proof = .Refl) }
                .Succ(b1) { .No(refutation = function (same) { absurd() }) }
            }
        }
        .Succ(a1) {
            match b {
                .Zero { .No(refutation = function (same) { absurd() }) }
                .Succ(b1) { eq_succ(self(a = a1, b = b1)) }
            }
        }
    }
};
pub append = function (T: Type, left: List(T), right: List(T)) -> List(T) {
    match left {
        .Nil { right }
        .Cons(head, tail) { .Cons(head, self(tail, right)) }
    }
};
pub take = function (T: Type, count: Nat, items: List(T)) -> List(T) {
    match count {
        .Zero { .Nil }
        .Succ(count1) {
            match items {
                .Nil { .Nil }
                .Cons(head, tail) { .Cons(head, self(count1, tail)) }
            }
        }
    }
};
pub drop = function (T: Type, count: Nat, items: List(T)) -> List(T) {
    match count {
        .Zero { items }
        .Succ(count1) {
            match items {
                .Nil { .Nil }
                .Cons(_, tail) { self(count1, tail) }
            }
        }
    }
};
pub set_nth = function (T: Type, items: List(T), i: Nat, value: T) -> List(T) {
    match items {
        .Nil { .Nil }
        .Cons(head, tail) {
            match i {
                .Zero { .Cons(value, tail) }
                .Succ(i1) { .Cons(head, self(tail, i1, value)) }
            }
        }
    }
};
pub nth = 0 function (
    T: Type,
    items: List(T),
    index: Nat,
    in_bounds: Lt(index, length(items)),
) -> T {
    match items {
        .Nil { match in_bounds { } }
        .Cons(head, tail) {
            match index {
                .Zero { head }
                .Succ(index1) { self(tail, index1, lt_pred(_, _, in_bounds)) }
            }
        }
    }
};
pub length_append = function (T: Type, left: List(T), right: List(T))
    -> Eq(length(append(left, right)), add(length(left), length(right))) {
    match left {
        .Nil { .Refl }
        .Cons(_, tail) { cong(function (n) { .Succ(n) }, self(tail, right)) }
    }
};
pub length_replicate = function (T: Type, count: Nat, item: T)
    -> Eq(length(replicate(count, item)), count) {
    match count {
        .Zero { .Refl }
        .Succ(count1) { cong(function (n) { .Succ(n) }, self(item, count = count1)) }
    }
};
pub length_take = function (T: Type, items: List(T), count: Nat, fits: Le(count, length(items)))
    -> Eq(length(take(count, items)), count) {
    match count {
        .Zero { .Refl }
        .Succ(count1) {
            match items {
                .Nil { match fits { } }
                .Cons(_, tail) {
                    cong(function (n) { .Succ(n) }, self(tail, le_pred_both(fits)))
                }
            }
        }
    }
};
pub length_take_any = function (T: Type, items: List(T), count: Nat)
    -> Eq(length(take(count, items)), sub(length(items), sub(length(items), count))) {
    match count {
        .Zero { _ }
        .Succ(count1) {
            match items {
                .Nil { .Refl }
                .Cons(_, tail) {
                    shorter = self(tail, count1);
                    _
                }
            }
        }
    }
};
pub length_drop = function (T: Type, items: List(T), count: Nat)
    -> Eq(length(drop(count, items)), sub(length(items), count)) {
    match count {
        .Zero { .Refl }
        .Succ(count1) {
            match items {
                .Nil { .Refl }
                .Cons(_, tail) { self(tail, count1) }
            }
        }
    }
};
pub length_set_nth = function (T: Type, items: List(T), i: Nat, value: T)
    -> Eq(length(set_nth(items, i, value)), length(items)) {
    match items {
        .Nil { .Refl }
        .Cons(_, tail) {
            match i {
                .Zero { .Refl }
                .Succ(i1) { cong(function (n) { .Succ(n) }, self(tail, i1, value)) }
            }
        }
    }
};
pub Content = 0 type (T: Type) {
    pub Uninit,
    pub Init(value: T),
};
pub contents = function (T: Type, items: List(T)) -> List(Content(T)) {
    match items {
        .Nil { .Nil }
        .Cons(head, tail) { .Cons(.Init(head), self(tail)) }
    }
};
pub content_at = function (T: Type, c: List(Content(T)), i: Nat) -> Content(T) {
    match c {
        .Nil { .Uninit }
        .Cons(head, tail) {
            match i {
                .Zero { head }
                .Succ(i1) { self(tail, i1) }
            }
        }
    }
};
pub update = function (T: Type, c: List(Content(T)), i: Nat, value: Content(T))
    -> List(Content(T)) {
    match c {
        .Nil { .Nil }
        .Cons(head, tail) {
            match i {
                .Zero { .Cons(value, tail) }
                .Succ(i1) { .Cons(head, self(tail, i1, value)) }
            }
        }
    }
};
pub content_at_update_same = function (
    T: Type,
    c: List(Content(T)),
    i: Nat,
    value: Content(T),
    in_range: Lt(i, length(c)),
) -> Eq(content_at(update(c, i, value), i), value) {
    match c {
        .Nil { match in_range { } }
        .Cons(_, tail) {
            match i {
                .Zero { .Refl }
                .Succ(i1) { self(tail, i1, lt_pred(_, _, in_range)) }
            }
        }
    }
};
pub content_at_update_other = function (
    T: Type,
    c: List(Content(T)),
    i: Nat,
    j: Nat,
    value: Content(T),
    other: Not(Eq(i, j)),
) -> Eq(content_at(update(c, i, value), j), content_at(c, j)) {
    match c {
        .Nil { .Refl }
        .Cons(_, tail) {
            match i {
                .Zero {
                    match j {
                        .Zero { match other(.Refl) { } }
                        .Succ(j1) { .Refl }
                    }
                }
                .Succ(i1) {
                    match j {
                        .Zero { .Refl }
                        .Succ(j1) { self(tail, i1, j1, value, _) }
                    }
                }
            }
        }
    }
};
pub content_at_append_left = function (
    T: Type,
    left: List(Content(T)),
    right: List(Content(T)),
    i: Nat,
    in_left: Lt(i, length(left)),
) -> Eq(content_at(append(left, right), i), content_at(left, i)) {
    match left {
        .Nil { match in_left { } }
        .Cons(_, tail) {
            match i {
                .Zero { .Refl }
                .Succ(i1) { self(tail, right, i1, lt_pred(_, _, in_left)) }
            }
        }
    }
};
pub content_at_append_right = function (
    T: Type,
    left: List(Content(T)),
    right: List(Content(T)),
    i: Nat,
    past: Le(length(left), i),
) -> Eq(content_at(append(left, right), i), content_at(right, sub(i, length(left)))) {
    match left {
        .Nil { .Refl }
        .Cons(_, tail) {
            match i {
                .Zero { match past { } }
                .Succ(i1) { self(tail, right, le_pred_both(past)) }
            }
        }
    }
};
pub content_at_replicate = function (T: Type, n: Nat, value: Content(T), i: Nat, in_range: Lt(i, n))
    -> Eq(content_at(replicate(n, value), i), value) {
    match n {
        .Zero { match in_range { } }
        .Succ(n1) {
            match i {
                .Zero { .Refl }
                .Succ(i1) { self(n1, i1, lt_pred(_, _, in_range)) }
            }
        }
    }
};
pub content_at_contents = function (T: Type, items: List(T), i: Nat, in_bounds: Lt(i, length(items)))
    -> Eq(content_at(contents(items), i), .Init(nth(items, i, in_bounds))) {
    match items {
        .Nil { match in_bounds { } }
        .Cons(_, tail) {
            match i {
                .Zero { .Refl }
                .Succ(i1) { self(tail, i1, lt_pred(_, _, in_bounds)) }
            }
        }
    }
};
pub content_at_take = function (T: Type, c: List(Content(T)), n: Nat, i: Nat, in_range: Lt(i, n))
    -> Eq(content_at(take(n, c), i), content_at(c, i)) {
    match n {
        .Zero { match in_range { } }
        .Succ(n1) {
            match c {
                .Nil { .Refl }
                .Cons(_, tail) {
                    match i {
                        .Zero { .Refl }
                        .Succ(i1) { self(tail, n1, i1, lt_pred(_, _, in_range)) }
                    }
                }
            }
        }
    }
};
pub content_at_drop = function (T: Type, c: List(Content(T)), n: Nat, i: Nat)
    -> Eq(content_at(drop(n, c), i), content_at(c, add(n, i))) {
    match n {
        .Zero { .Refl }
        .Succ(n1) {
            match c {
                .Nil { .Refl }
                .Cons(_, tail) { self(tail, n1, i) }
            }
        }
    }
};
pub length_update = function (T: Type, c: List(Content(T)), i: Nat, value: Content(T))
    -> Eq(length(update(c, i, value)), length(c)) {
    match c {
        .Nil { .Refl }
        .Cons(_, tail) {
            match i {
                .Zero { .Refl }
                .Succ(i1) { cong(function (n) { .Succ(n) }, self(tail, i1, value)) }
            }
        }
    }
};
pub length_contents = function (T: Type, items: List(T))
    -> Eq(length(contents(items)), length(items)) {
    match items {
        .Nil { .Refl }
        .Cons(_, tail) { cong(function (n) { .Succ(n) }, self(tail)) }
    }
};
pub cons_same = function (T: Type, head: T, a: List(T), b: List(T), same: Eq(a, b))
    -> Eq(List.Cons(head, a), List.Cons(head, b)) {
    match same {
        .Refl { .Refl }
    }
};
pub set_nth_append = function (
    T: Type,
    items: List(T),
    spare: List(Content(T)),
    i: Nat,
    value: T,
    in_range: Lt(i, length(items)),
) -> Eq(
    update(append(contents(items), spare), i, .Init(value)),
    append(contents(set_nth(items, i, value)), spare),
) {
    match items {
        .Nil { match in_range { } }
        .Cons(head, tail) {
            match i {
                .Zero { .Refl }
                .Succ(i1) {
                    cons_same(
                        self(tail, spare, i1, value, lt_pred(_, _, in_range)),
                        head = .Init(head),
                    )
                }
            }
        }
    }
};
pub Trivial = 0 type { pub Trivial };
pub Filled = function (T: Type, value: T) -> 0 Type { Trivial };
pub Full = 0 type (T: Type, content: Content(T)) {
    pub Full(value: T, filled: Filled(value)): Self(.Init(value)),
};
pub extern Array: function (T: 1 Type, n: Nat) -> 1 Type;
";

/// The machine, as far as the programs go: the integer types as
/// `machine.lus` declares them, and the number of a `u64`.
const MACHINE: &str = "\
pub Sign = 0 type { pub Unsigned, pub Signed };
pub Width = 0 type { pub W8, pub W16, pub W32, pub W64 };
pub extern Integer: function (sign: Sign, width: Width) -> * Type;
pub u64 = Integer(.Unsigned, .W64);
pub extern nat: function (width: Width, x: Integer(.Unsigned, width)) -> Nat;
";

/// `memory.lus`, as far as the programs go.
const MEMORY: &str = "\
pub extern Ref: function (T: Type) -> * Type;
pub Above = 0 type {
    Last(n: Nat),
    More(n: Nat, rest: Self),
};
pub Part = 0 type {
    Whole(n: Nat),
    Frac(whole: Nat, rest: Above),
};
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
pub extern forget: tracked function (
    T: * Type,
    at: Ref(T),
    content: Content(T),
    access: Access(at, content),
) -> (access: Access(at, .Uninit));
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
    kernel_says_over(PRELUDE, text)
}

/// [`kernel_says`], over a library whose prelude is `prelude`.
fn kernel_says_over(prelude: &str, text: &str) -> Vec<(String, Why)> {
    match judged_over(prelude, text) {
        Ok(refused) => refused,
        Err(shown) => panic!("{}", shown.join("\n")),
    }
}

/// What the kernel refuses of the program, or what the elaborator and the
/// passes over the core report of it, when they report anything: each
/// error as its code and its message.
fn judged_over(prelude: &str, text: &str) -> Result<Vec<(String, Why)>, Vec<String>> {
    let main = format!("{NAMES}{text}");
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", prelude),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        ("lib/shelf.lus", SHELF),
        ("main.lus", &main),
    ]);
    judged(map, false)
}

/// What the kernel says of the definitions of `main.lus` holding `text`
/// over the library of the repository, as [`kernel_says`] does over the
/// small one. The library is checked on its own, so what the kernel says of
/// it is left out here.
fn kernel_says_over_the_library(text: &str) -> Vec<(String, Why)> {
    kernel_says_over_the_library_as(text, false)
}

/// The same, where the elaborator writes no proof of a trace it finds, with
/// `bare`: each trace then stands by conversion alone.
fn kernel_says_over_the_library_as(text: &str, bare: bool) -> Vec<(String, Why)> {
    let std = lus_testkit::repo_root().join("std");
    let mut map = MemoryFiles::new();
    let listed = std::fs::read_dir(&std).unwrap_or_else(|error| panic!("{error}"));
    for entry in listed {
        let path = entry.unwrap_or_else(|error| panic!("{error}")).path();
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        if name.ends_with(".lus") {
            let read = std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{error}"));
            map.insert(&format!("lib/{name}"), &read);
        }
    }
    map.insert("main.lus", text);
    match judged_as(map, true, bare) {
        Ok(refused) => refused,
        Err(shown) => panic!("{}", shown.join("\n")),
    }
}

/// What the kernel refuses of `main.lus` over the library under `lib`, or
/// what the elaborator and the passes over the core report. With `own`,
/// only the refusals of the definitions of `main.lus` are kept.
fn judged(map: MemoryFiles, own: bool) -> Result<Vec<(String, Why)>, Vec<String>> {
    judged_as(map, own, false)
}

/// The same, where the elaborator writes no proof of a trace it finds,
/// with `bare` ([`lus_elab::trace::without_proofs`]).
fn judged_as(map: MemoryFiles, own: bool, bare: bool) -> Result<Vec<(String, Why)>, Vec<String>> {
    let roots = vec![("std".to_string(), "lib".to_string())];
    let inputs = vec!["main.lus".to_string()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&Memory { map }, &roots, &inputs);
        collect(&mut session);
        let mut run = match bare {
            true => lus_elab::trace::without_proofs(|| lus_elab::elaborate(&session)),
            false => lus_elab::elaborate(&session),
        };
        let mut diagnostics = session.diagnostics().to_vec();
        diagnostics.extend(run.diagnostics().iter().cloned());
        diagnostics.extend(lus_elab::passes::run(&mut run));
        let shown: Vec<String> = diagnostics
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        if !shown.is_empty() {
            return Err(shown);
        }
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let owned: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| session.path_of(declared.module).ends_with("main.lus"))
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| ctx.text_of(name) == "self";
        // Each definition named `main` is the `main` of its program
        // (`lang.md` 4.2).
        let mains: Vec<GlobalId> = run
            .definitions()
            .iter()
            .filter(|defined| ctx.text_of(defined.name) == "main")
            .map(|defined| defined.global)
            .collect();
        let answer = lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &mains,
        );
        Ok(answer
            .err()
            .unwrap_or_default()
            .iter()
            .filter(|refusal| !own || owned.contains(&refusal.global))
            .map(|refusal| {
                let name = cx
                    .signature()
                    .global(refusal.global)
                    .map_or_else(String::new, |decl| ctx.text_of(decl.name));
                (name, refusal.why)
            })
            .collect())
    })
}

/// The kernel accepts every definition of the program.
#[track_caller]
fn accepted(text: &str) {
    assert_eq!(kernel_says(text), Vec::new());
}

// ---- an action is not a term ----------------------------------------------------

#[test]
fn the_kernel_lists_no_instance_as_an_action() {
    // An instance is a constructor applied to the names of functions: it
    // calls nothing, so it is no action (rule 6 of `lang.md` 1.3), and both
    // checkers accept the library.
    assert_eq!(kernel_says(""), Vec::new());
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
fn an_erased_function_is_given_an_instance_that_holds_actions() {
    // The instance is a term (rule 6 of `lang.md` 1.3), so it stands where
    // nothing runs.
    accepted(
        "pub Kept = function (id: Region, K: Keeper(id)) -> 0 Type { Eq(K, K) };\n\
         pub kept = function (same: Kept(odd)) -> Nat { .Zero };\n",
    );
}

#[test]
fn an_erased_function_states_a_fact_of_a_call_through_its_parameter() {
    // An erased function holds every binder at `0` (`lang.md` 1.2), and a
    // call through a function value held at `0` is a term (rule 6 of 1.3),
    // so its result type speaks of the call, and of a call given the value.
    accepted(
        "pub h = function (k: function (x: Nat) -> Nat) -> Nat { a = k(.Zero); a };\n\
         pub through = function (k: function (x: Nat) -> Nat) -> Eq(k(.Zero), k(.Zero)) {\n\
         \x20   .Refl\n\
         };\n\
         pub given = function (k: function (x: Nat) -> Nat) -> Eq(h(k), h(k)) { .Refl };\n",
    );
}

#[test]
fn one_binding_of_a_call_through_a_parameter_is_one_value() {
    // The call is no term, so its binding names a new value (rule 6 of
    // `lang.md` 1.3, 2.7): the name is equal to itself, and a block that
    // binds the call gives a new value of its own.
    accepted(
        "pub once = function (k: function (x: Nat) -> Nat) -> Nat {\n\
         \x20   a = k(.Zero);\n\
         \x20   same: Eq(a, a) = .Refl;\n\
         \x20   b = { c = k(.Zero); c };\n\
         \x20   again: Eq(b, b) = .Refl;\n\
         \x20   b\n\
         };\n",
    );
}

#[test]
fn the_state_of_an_instance_is_the_type_it_was_given() {
    // A field of an instance computes to what the constructor was given
    // (`lang.md` 2.4).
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
    let refused = kernel_says_over_the_library(
        "(Ref, Access) = std.memory;\n\
         pub extern pass: function (v: u64, w: u64) -> u64;\n\
         pub extern touch: function (at: Ref(u64), old: 0 u64, access: Access(at, old))\n\
         \x20   -> (access: Access(at, old));\n\
         pub demo = function (n: u64, x: u64) -> u64 {\n\
         \x20   touch(at = x.ref);\n\
         \x20   match eq(a = n, b = 0) {\n\
         \x20       .Yes { 0 }\n\
         \x20       .No { pass(v = x, w = n - 1) }\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_match_whose_branch_binds_a_call_is_bound_to_a_new_value() {
    // The `match` statement moves the `Host`, so it is bound in front of the
    // block, and the result reads the `Host` off that binding. Its branch
    // binds a local with an address and a call that is no term, so the
    // binding is a new value (`lang.md` 2.7): every read of it is one value,
    // even where `mode` is known and the `match` could be unfolded.
    let refused = kernel_says_over_the_library(
        "(Host) = std.effects;\n\
         effects = std.effects;\n\
         (Ref, Access) = std.memory;\n\
         pub extern take: function (\n\
         \x20   done: List(effects.Event),\n\
         \x20   host: Host(done),\n\
         \x20   at: Ref(u64),\n\
         \x20   old: 0 u64,\n\
         \x20   access: Access(at, old),\n\
         ) -> (host: Host(append(_, done)), access: Access(at, old));\n\
         pub Mode = * type { pub Off, pub On };\n\
         pub mode: Mode = .On;\n\
         pub demo = function (done: List(effects.Event), host: Host(done))\n\
         \x20   -> (host: Host(append(_, done))) {\n\
         \x20   match mode {\n\
         \x20       .Off { }\n\
         \x20       .On {\n\
         \x20           count: u64 = 0;\n\
         \x20           take(at = count.ref);\n\
         \x20       }\n\
         \x20   };\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_local_array_holds_the_contents_of_its_literal() {
    // The cell of a local array is written with its value, so its access
    // says the cell holds that value. An array in an erased position is
    // the list of the contents of its cells (`lang.md` 2.10), and the cells
    // of `[seed, 1, 2]` are full: the content is `contents([seed, 1, 2])`.
    accepted(
        "pub demo = function (seed: u64) -> u64 {\n\
         \x20   numbers: Array(u64, 3) = [seed, 1, 2];\n\
         \x20   seed\n\
         };\n",
    );
    // The cells of `[seed; 4]` are full too: the content is
    // `[.Init(seed); 4]`.
    accepted(
        "pub demo = function (seed: u64) -> u64 {\n\
         \x20   numbers: Array(u64, 4) = [seed; 4];\n\
         \x20   seed\n\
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
fn the_address_of_a_dependent_field_is_taken_alike_by_both_checkers() {
    accepted(
        "pub Buf = type { pub Buf(cap: u64, data: Ref(Array(u64, nat(cap)))) };\n\
         pub demo = function (p: Ref(Buf)) -> u64 {\n\
         \x20   a = p.data.ref;\n\
         \x20   0\n\
         };\n",
    );
}

#[test]
fn a_read_through_the_address_of_a_dependent_field_is_accepted() {
    // The cell of `data` is a some-type of `cap` and the field, `(cap: 0
    // u64, self: Ref(Array(u64, nat(cap))))`, and its read asks it full.
    // Its layout is known whatever `cap` is, so `Filled` of what it holds
    // computes (`lang.md` 2.10, 3.1).
    let refused = kernel_says_over_the_library(
        "memory = std.memory;\n\
         (Ref, Access) = std.memory;\n\
         Buf = type { pub Buf(cap: u64, data: Ref(Array(u64, nat(cap)))) };\n\
         demo = function (p: Ref(Buf), held: 0 Buf, access: Access(p, held))\n\
         \x20   -> (access, got: u64) {\n\
         \x20   a = p.data.ref;\n\
         \x20   (got = g) = memory.read(at = a);\n\
         \x20   (got = 0)\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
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

/// A declared function over `T`, `n` and a list `cells` of `n` contents of
/// `T`, with `rest` for its other binders and its result.
fn over_cells(rest: &str) -> String {
    format!(
        "pub extern f: function (T: 1 Type, n: Nat, cells: List(Content(T)),\n\
         \x20   whole: Eq(length(cells), n), {rest};\n"
    )
}

/// The program is refused for a list that is not of the length of its
/// array, and for nothing else: by the checker, with the one error of that
/// list, the length it owes (LUS3001 or LUS3002) or a type mismatch where
/// the list has no length the checker reads (LUS2001), which leaves the
/// kernel nothing to read, or by
/// the kernel, which refuses `f` for a type that is not the one its place
/// asks for. Either way the two checkers agree that the program is wrong;
/// the rule of the kernel alone is asked of terms built by hand, in
/// `refuse/lengths.rs`.
#[track_caller]
fn wrong_length(text: &str) {
    wrong_length_over(PRELUDE, text);
}

/// [`wrong_length`], over a library whose prelude is `prelude`.
#[track_caller]
fn wrong_length_over(prelude: &str, text: &str) {
    match judged_over(prelude, text) {
        Err(shown) => {
            let one = matches!(shown.as_slice(), [only]
                if (only.starts_with("LUS2001: expected `Array(")
                    && only.contains("found `List("))
                    || ((only.starts_with("LUS3001: ") || only.starts_with("LUS3002: "))
                        && only.contains("owes that its length is")));
            assert!(one, "{}", shown.join("\n"));
        }
        Ok(refused) => {
            assert_eq!(refused, vec![("f".to_string(), Why::Mismatch)]);
        }
    }
}

#[test]
fn an_empty_list_is_no_content_of_an_array_of_five_cells() {
    // `array_len` gives `Eq(length(a), n)` of any erased array (`lang.md`
    // 2.10), so a list of another length given for one proves a false
    // equation: `.Nil` for five cells proves `Eq(0, 5)`.
    wrong_length(
        "pub extern array_len: function (T: 1 Type, n: Nat, a: 0 Array(T, n)) -> Eq(length(a), n);\n\
         pub f = function (T: 1 Type, n: Nat, five: Eq(n, 5)) -> Eq(0, n) {\n\
         \x20   array_len(.Nil, T = T, n = n)\n\
         };\n",
    );
}

#[test]
fn a_list_whose_length_a_fact_in_scope_states_is_the_content_of_an_array() {
    accepted(&over_cells(
        "at: Ref(Array(T, n)), access: Access(at, cells)) -> (access)",
    ));
}

#[test]
fn a_list_written_out_onto_a_list_is_one_longer_for_each_item() {
    // `length` computes through `.Cons` (`lang.md` 2.10). `two_more` is no
    // function the checker knows: its call unfolds to the list it writes.
    let two_more = |rest: &str| {
        format!(
            "pub two_more = function (T: Type, rest: List(Content(T))) -> List(Content(T)) {{\n\
             \x20   .Cons(.Uninit, .Cons(.Uninit, rest))\n\
             }};\n{}",
            over_cells(rest)
        )
    };
    accepted(&two_more(
        "at: Ref(Array(T, .Succ(.Succ(n)))), access: Access(at, two_more(cells))) -> (access)",
    ));
    wrong_length(&two_more(
        "at: Ref(Array(T, .Succ(n))), access: Access(at, two_more(cells))) -> (access)",
    ));
}

#[test]
fn an_append_is_as_long_as_its_two_lists() {
    accepted(&over_cells(
        "m: Nat, more: List(Content(T)), other: Eq(length(more), m),\n\
         \x20   at: Ref(Array(T, add(m, n))), access: Access(at, append(cells, more))) -> (access)",
    ));
    wrong_length(&over_cells(
        "m: Nat, more: List(Content(T)), other: Eq(length(more), m),\n\
         \x20   at: Ref(Array(T, add(n, n))), access: Access(at, append(cells, more))) -> (access)",
    ));
}

#[test]
fn a_repeat_is_as_long_as_its_count() {
    accepted(&over_cells(
        "k: Nat, at: Ref(Array(T, add(n, k))),\n\
         \x20   access: Access(at, append(cells, [.Uninit; k]))) -> (access)",
    ));
    wrong_length(&over_cells(
        "k: Nat, at: Ref(Array(T, n)), access: Access(at, [.Uninit; k])) -> (access)",
    ));
}

// ---- a closed repeat -------------------------------------------------------------

// A closed `replicate(n, e)` is kept as that call and its `n` cells are
// never made: `length` of it is `n`, `content_at` of it at a closed index is
// `e` below `n` and `.Uninit` from `n` on, and two of them are compared by
// their counts and copies (`lang.md` 2.11). The count here is far past what
// a list of cells could hold.

#[test]
fn the_length_of_a_long_repeat_is_its_count_by_conversion() {
    accepted(
        "pub long = function (e: u64) -> Eq(length(replicate(1099511627776, e)), 1099511627776) {\n\
         \x20   .Refl\n\
         };\n",
    );
}

#[test]
fn a_cell_of_a_long_repeat_is_the_copy_below_its_count_and_empty_from_it_on() {
    accepted(
        "pub below = function (e: Content(u64))\n\
         \x20   -> Eq(content_at(replicate(1099511627776, e), 1099511627775), e) {\n\
         \x20   .Refl\n\
         };\n\
         pub at = function (e: Content(u64))\n\
         \x20   -> Eq(content_at(replicate(1099511627776, e), 1099511627776), .Uninit) {\n\
         \x20   .Refl\n\
         };\n",
    );
}

#[test]
fn two_long_repeats_are_equal_by_their_counts_and_copies() {
    accepted(
        "pub same = function (e: u64)\n\
         \x20   -> Eq(replicate(1099511627776, e), replicate(add(1099511627775, 1), e)) {\n\
         \x20   .Refl\n\
         };\n",
    );
}

// A write at a closed index over a closed repeat, and a write over such a
// write, is kept as that call: `length` of it is the count, `content_at` of
// it at a closed index is the last content written there, or the copy where
// nothing was, and `.Uninit` from the count on, and `contents` of a repeat
// is the repeat of `.Init` of its copy (`lang.md` 2.11).

#[test]
fn a_cell_written_over_a_long_repeat_is_the_last_content_written_there() {
    accepted(
        "pub last = function (e: Content(u64), v: Content(u64), w: Content(u64))\n\
         \x20   -> Eq(content_at(update(update(replicate(1099511627776, e), 1099511627775, v),\n\
         \x20       1099511627775, w), 1099511627775), w) {\n\
         \x20   .Refl\n\
         };\n\
         pub other = function (e: Content(u64), v: Content(u64), w: Content(u64))\n\
         \x20   -> Eq(content_at(update(update(replicate(1099511627776, e), 1099511627775, v),\n\
         \x20       3, w), 1099511627775), v) {\n\
         \x20   .Refl\n\
         };\n\
         pub copy = function (e: Content(u64), v: Content(u64))\n\
         \x20   -> Eq(content_at(update(replicate(1099511627776, e), 1099511627775, v), 4), e) {\n\
         \x20   .Refl\n\
         };\n\
         pub past = function (e: Content(u64), v: Content(u64))\n\
         \x20   -> Eq(content_at(update(replicate(1099511627776, e), 1099511627775, v),\n\
         \x20       1099511627776), .Uninit) {\n\
         \x20   .Refl\n\
         };\n\
         pub long = function (e: Content(u64), v: Content(u64))\n\
         \x20   -> Eq(length(update(replicate(1099511627776, e), 1099511627775, v)), 1099511627776) {\n\
         \x20   .Refl\n\
         };\n\
         pub full = function (e: u64)\n\
         \x20   -> Eq(contents(replicate(1099511627776, e)), replicate(1099511627776, .Init(e))) {\n\
         \x20   .Refl\n\
         };\n",
    );
}

#[test]
fn a_cell_written_at_the_end_of_a_long_local_array_is_read_back() {
    // `data` holds `[.Init(7); 100000]` and then that list written at its
    // last cell: the read owes that cell full, and gives its content, each
    // found off the calls and not the `100000` cells.
    let refused = kernel_says_over_the_library(
        "(Host, exit, Exited) = std.effects;\n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   data: Array(u64, 100000) = [7; 100000];\n\
         \x20   mut data[99999] = 3;\n\
         \x20   exit(status = data[99999])\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_local_array_of_many_cells_costs_what_one_of_four_does() {
    // The content of `xs` is `[.Init(0); 100000]` until the write, and then
    // that list with one cell set: its length, and the cell read back, are
    // each found without the `100000` cells.
    let refused = kernel_says_over_the_library(
        "(Host, exit, Exited) = std.effects;\n\
         big = function (i: u64, inside: Lt(nat(i), 100000)) -> u64 {\n\
         \x20   xs: Array(u64, 100000) = [0; 100000];\n\
         \x20   mut xs[i] = 7;\n\
         \x20   xs[i]\n\
         };\n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   inputs: Array(u64, 2) = [1, 2];\n\
         \x20   i = inputs[0];\n\
         \x20   exit(status = big(i))\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
}

#[test]
fn an_array_of_many_cells_is_passed_by_value_as_one_of_four_is() {
    // The read of `xs` owes `Filled` of `[.Init(1); 100000]`: its class is
    // read off the sort `FilledCells` declares, and its proof is compared
    // with the goal by the repeat each holds, not by its cells.
    let refused = kernel_says_over_the_library(
        "(Host, exit, Exited) = std.effects;\n\
         keep = function (xs: Array(u64, 100000)) -> Array(u64, 100000) {\n\
         \x20   xs\n\
         };\n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   inputs: Array(u64, 2) = [1, 2];\n\
         \x20   i = inputs[0];\n\
         \x20   xs: Array(u64, 100000) = [1; 100000];\n\
         \x20   ys = keep(xs);\n\
         \x20   exit(status = i)\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_take_that_fits_is_as_long_as_its_count() {
    // The prelude proves the length of a `take` whose count is at most the
    // length it takes from, so the count has to be decided so.
    accepted(&over_cells(
        "k: Nat, fits: Le(k, n), at: Ref(Array(T, k)),\n\
         \x20   access: Access(at, take(k, cells))) -> (access)",
    ));
    wrong_length(&over_cells(
        "k: Nat, at: Ref(Array(T, k)), access: Access(at, take(k, cells))) -> (access)",
    ));
}

#[test]
fn a_drop_is_as_long_as_what_is_left_and_truncates() {
    accepted(&over_cells(
        "k: Nat, at: Ref(Array(T, sub(n, k))),\n\
         \x20   access: Access(at, drop(k, cells))) -> (access)",
    ));
    // With `k` at most `n`, what is left and `k` make `n`.
    accepted(&over_cells(
        "k: Nat, r: Nat, fits: Le(k, n), sum: Eq(add(r, k), n), at: Ref(Array(T, r)),\n\
         \x20   access: Access(at, drop(k, cells))) -> (access)",
    ));
    // Past the end nothing is left, so no `r` with `r + k = n` is the
    // length without the order.
    wrong_length(&over_cells(
        "k: Nat, at: Ref(Array(T, n)), access: Access(at, drop(k, cells))) -> (access)",
    ));
}

#[test]
fn an_update_is_as_long_as_the_list_it_changes() {
    accepted(&over_cells(
        "i: Nat, at: Ref(Array(T, n)),\n\
         \x20   access: Access(at, update(cells, i, .Uninit))) -> (access)",
    ));
    wrong_length(&over_cells(
        "i: Nat, at: Ref(Array(T, .Succ(n))),\n\
         \x20   access: Access(at, update(cells, i, .Uninit))) -> (access)",
    ));
}

#[test]
fn the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list() {
    let over_items = |rest: &str| {
        format!(
            "pub extern f: function (T: 1 Type, n: Nat, items: List(T),\n\
             \x20   whole: Eq(length(items), n), i: Nat, value: T, {rest};\n"
        )
    };
    accepted(&over_items(
        "at: Ref(Array(T, n)),\n\
         \x20   access: Access(at, contents(set_nth(items, i, value)))) -> (access)",
    ));
    wrong_length(&over_items(
        "at: Ref(Array(T, .Succ(n))),\n\
         \x20   access: Access(at, contents(set_nth(items, i, value)))) -> (access)",
    ));
}

#[test]
fn a_range_of_an_array_is_a_take_of_a_drop() {
    // The content of the range of `count` cells from `from` (`lang.md`
    // 2.10): what is left after `from` holds `count` cells, by the order.
    accepted(&over_cells(
        "from: Nat, count: Nat, fits: Le(add(from, count), n), at: Ref(Array(T, count)),\n\
         \x20   access: Access(at, take(count, drop(from, cells)))) -> (access)",
    ));
    wrong_length(&over_cells(
        "from: Nat, count: Nat, at: Ref(Array(T, count)),\n\
         \x20   access: Access(at, take(count, drop(from, cells)))) -> (access)",
    ));
}

#[test]
fn an_array_mended_with_a_range_changed_keeps_its_length() {
    // `append(take(from, cells), append(r, drop(add(from, count), cells)))`
    // (`lang.md` 2.10): `from`, `count` and what is left make `n`.
    let mended = "append(take(from, cells), append(range, drop(add(from, count), cells)))";
    let binders = "from: Nat, count: Nat, range: List(Content(T)), \
                   other: Eq(length(range), count)";
    accepted(&over_cells(&format!(
        "{binders}, fits: Le(add(from, count), n),\n\
         \x20   at: Ref(Array(T, n)), access: Access(at, {mended})) -> (access)"
    )));
    wrong_length(&over_cells(&format!(
        "{binders}, fits: Le(add(from, count), n),\n\
         \x20   at: Ref(Array(T, add(n, count))), access: Access(at, {mended})) -> (access)"
    )));
}

#[test]
fn a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact() {
    let shuffled = |rest: &str| {
        format!(
            "pub extern shuffle: function (T: Type, items: List(T)) -> List(T);\n{}",
            over_cells(rest)
        )
    };
    wrong_length(&shuffled(
        "at: Ref(Array(T, n)), access: Access(at, shuffle(cells))) -> (access)",
    ));
    accepted(&shuffled(
        "same: Eq(length(shuffle(cells)), n), at: Ref(Array(T, n)),\n\
         \x20   access: Access(at, shuffle(cells))) -> (access)",
    ));
}

/// What the kernel refuses of the program over a library whose prelude is
/// `prelude`.
fn refused_over(prelude: &str, text: &str) -> Vec<(String, Why)> {
    kernel_says_over(prelude, text)
}

#[test]
fn a_length_is_read_by_an_equation_only_where_the_library_states_it() {
    // The length of an `append` is read by the lemma `length_append` of the
    // prelude (`lang.md` 2.10, 3.1). A prelude that proves that equation
    // under another name states no lemma the checker knows: nothing decides
    // the length of the list, and the program is refused.
    let text = over_cells(
        "m: Nat, more: List(Content(T)), other: Eq(length(more), m),\n\
         \x20   at: Ref(Array(T, add(n, m))), access: Access(at, append(cells, more))) -> (access)",
    );
    accepted(&text);
    let unnamed = PRELUDE.replace("pub length_append =", "pub append_long =");
    assert_ne!(unnamed, PRELUDE);
    wrong_length_over(&unnamed, &text);
}

#[test]
fn a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers() {
    // `length_update` here says that an update is one longer than its list.
    // It is declared, so it is an assumption (`lang.md` 3): the length of an
    // `update` is read by the equation it states (2.10, 3.1), and the kernel
    // checks the proof the list carries against that statement.
    let start = PRELUDE.find("pub length_update =").unwrap_or(0);
    let end = PRELUDE.find("pub length_contents =").unwrap_or(0);
    assert!(start < end);
    let other = format!(
        "{}pub extern length_update: function (T: Type, c: List(Content(T)), i: Nat,\n\
         \x20   value: Content(T)) -> Eq(length(update(c, i, value)), .Succ(length(c)));\n{}",
        &PRELUDE[..start],
        &PRELUDE[end..]
    );
    let text = over_cells(
        "i: Nat, at: Ref(Array(T, n)),\n\
         \x20   access: Access(at, update(cells, i, .Uninit))) -> (access)",
    );
    accepted(&text);
    // By that equation the update is not as long as its list.
    wrong_length_over(&other, &text);
    // It is one longer, and the two checkers agree on it.
    let longer = over_cells(
        "i: Nat, at: Ref(Array(T, .Succ(n))),\n\
         \x20   access: Access(at, update(cells, i, .Uninit))) -> (access)",
    );
    assert_eq!(refused_over(&other, &longer), Vec::new());
}

// ---- a tracked function ---------------------------------------------------------

#[test]
fn a_cast_of_a_token_in_a_tracked_function_is_a_term() {
    // `cut` asks an `Own` of a join, and `token` is one by the law
    // `core_left`: the checker writes a `cast` of the token. `cast` runs and
    // is no action, since neither its binders nor its result are known to
    // be used once, so its call in the body of a tracked function is a
    // term, as it is in a type (rule 6 of `lang.md` 1.3). `algebra.core` is
    // a field of a value of a type of class `0`: a function value held at
    // `0`, and a call through it is a term too.
    accepted(
        "pub Algebra = 0 type (M: 0 Type) {\n\
         \x20   pub Algebra(\n\
         \x20       join: function (a: M, b: M) -> M,\n\
         \x20       core: function (a: M) -> M,\n\
         \x20       core_left: function (a: M) -> Eq(join(core(a), a), a),\n\
         \x20   ),\n\
         };\n\
         pub extern Own: function (M: 0 Type, algebra: Algebra(M), value: M) -> tracked Type;\n\
         pub extern cut: tracked function (M: 0 Type, algebra: Algebra(M), a: M, b: M,\n\
         \x20   own: Own(algebra, algebra.join(a, b)))\n\
         \x20   -> (left: Own(algebra, a), right: Own(algebra, b));\n\
         pub copy = tracked function (M: 0 Type, algebra: Algebra(M), value: M,\n\
         \x20   token: Own(algebra, value))\n\
         \x20   -> (token, core: Own(algebra, algebra.core(value))) {\n\
         \x20   same = algebra.core_left(a = value);\n\
         \x20   (left = copied, right = whole) = cut(a = algebra.core(value), b = value, own = token);\n\
         \x20   (token = whole, core = copied)\n\
         };\n",
    );
}

#[test]
fn a_tracked_function_given_as_a_parameter_is_called_in_a_tracked_function() {
    // The type of a tracked function is of class `0`, so `change` is held at
    // `0` and its call only mentions it. The call counts its tokens: `held`
    // is used once there (rules 2 and 6 of `lang.md` 1.3).
    assert_eq!(
        kernel_says_over_the_library(
            "step = tracked function (S: tracked Type, change: tracked function (n: Nat) -> Unit) \
             -> Unit { change(n = 3) };\n\
             give = tracked function (S: tracked Type, P: tracked Type, held: S,\n\
             \x20   change: tracked function (state: S) -> (post: P)) -> (post: P) {\n\
             \x20   change(state = held);\n\
             };\n",
        ),
        Vec::new(),
    );
}

#[test]
fn a_hole_of_no_mask_is_decided_by_looking_at_the_type() {
    // `lang.md` 4.8: a function type and the two sides of a `Trade` are not
    // read, and a type variable is read from the fact in scope.
    assert_eq!(
        kernel_says_over_the_library(
            "(ThreadId, Mask) = std.invariant;\n\
             (Trade) = std.trade;\n\
             (Host) = std.effects;\n\
             f = function (t: ThreadId) -> NoMask(tracked function (m: Mask(t, .At(1))) -> (m)) { _ };\n\
             g = function (t: ThreadId) -> NoMask(Trade(Mask(t, .At(1)), Unit, 1)) { _ };\n\
             h = function (S: Type, plain: NoMask(S)) -> NoMask((a: u64, s: S, h: Host(.Nil))) { _ };\n\
             k = function (t: ThreadId) -> NoMask(Array((a: u64, h: Host(.Nil)), 4)) { _ };\n",
        ),
        Vec::new(),
    );
}

#[test]
fn a_family_of_facts_is_read_at_the_instance_its_result_matches() {
    // `lang.md` 3, "The `decided` term": `each` says `Splits(F(k))` for
    // every `k`, and the part asked is `F(.Succ(k))`.
    assert_eq!(
        kernel_says_over_the_library(
            "g = function (F: function (n: Nat) -> Type, each: function (n: Nat) -> Splits(F(n)),\n\
             \x20   k: Nat) -> Splits((a: u64, x: F(.Succ(k)))) { _ };\n\
             h = function (F: function (n: Nat) -> tracked Type,\n\
             \x20   each: function (n: Nat) -> Objective(F(n)), k: Nat)\n\
             \x20   -> Objective((a: 0 u64, x: F(k))) { _ };\n\
             m = function (F: function (n: Nat) -> Type, each: function (n: Nat) -> NoMask(F(n)),\n\
             \x20   k: Nat) -> NoMask((a: u64, x: F(k))) { _ };\n",
        ),
        Vec::new(),
    );
}

#[test]
fn a_shell_splits() {
    // `lang.md` 3.7: a `Shell` has a part and holds no token.
    assert_eq!(
        kernel_says_over_the_library(
            "(Ref, Shell) = std.memory;\n\
             (Host) = std.effects;\n\
             s = function (at: Ref(u64), c: Content(u64)) -> Splits((a: u64, s: Shell(at, c))) { _ };\n",
        ),
        Vec::new(),
    );
}

#[test]
fn a_function_that_runs_erases_a_result_of_class_0() {
    // `lang.md` 1.2: `pin` runs, since it takes a token, and its result is
    // a fact. The value its body ends in is erased, and the call that
    // takes the token is counted.
    assert_eq!(
        kernel_says_over_the_library(
            "(Ref, Access, Frozen) = std.memory;\n\
             memory = std.memory;\n\
             pin = function (at: Ref(u64), c: Content(u64), t: Access(at, c)) -> Frozen(at, c) {\n\
             \x20   pinned = memory.freeze(at, access = t);\n\
             \x20   pinned\n\
             };\n",
        ),
        Vec::new(),
    );
}

#[test]
fn a_const_opens_the_heap_of_the_checker_and_closes_it() {
    // `lang.md` 2.15: `checker_heap` gives the `Heap` of the checker's
    // memory and `close_checker_heap` takes it back. The term of a `const`
    // runs as code there, and its tokens are counted.
    assert_eq!(
        kernel_says_over_the_library(
            "memory = std.memory;\n\
             closes: u64 = const {\n\
             \x20   heap = memory.checker_heap();\n\
             \x20   memory.close_checker_heap(heap = heap);\n\
             \x20   7\n\
             };\n",
        ),
        Vec::new(),
    );
}

#[test]
fn a_read_of_a_cell_whose_content_is_a_match_is_accepted() {
    // The example of `lang.md` 4.6: the access found under each case holds
    // `.Init` of the `match` of the two contents, and the read solves the
    // value read with it. The `match` names `x` and `y` only, so it does
    // not mention the value read.
    assert_eq!(
        kernel_says_over_the_library(
            "(Ref, Access) = std.memory;\n\
             pick = function (first: Ref(u64), second: Ref(u64), x: 0 u64, y: 0 u64,\n\
             \x20   left: Access(first, x, part = _), right: Access(second, y, part = _),\n\
             \x20   is_second: Dec(Lt(nat(x), nat(y))))\n\
             \x20   -> (larger: Ref(u64),\n\
             \x20       same: Eq(larger, match is_second { .Yes { second } .No { first } }),\n\
             \x20       left, right) {\n\
             \x20   match is_second {\n\
             \x20       .Yes { (larger = second, same = .Refl) }\n\
             \x20       .No { (larger = first, same = .Refl) }\n\
             \x20   }\n\
             };\n\
             use_it = function (a: Ref(u64), b: Ref(u64), x: 0 u64, y: 0 u64,\n\
             \x20   left: Access(a, x), right: Access(b, y), is_second: Dec(Lt(nat(x), nat(y))))\n\
             \x20   -> (value: u64, left, right) {\n\
             \x20   (larger) = pick(first = a, second = b, is_second);\n\
             \x20   value = larger.deref;\n\
             \x20   (value)\n\
             };\n",
        ),
        Vec::new(),
    );
}

#[test]
fn a_closed_loop_in_a_type_computes_its_length() {
    // `lang.md` 1.3, 2.14: a closed loop computes in a type as any term
    // does. Here it is the length of an array, which the layout of the cell
    // and the facts of its access read as the number it computes to.
    assert_eq!(
        kernel_says_over_the_library(
            "(Ref, Access) = std.memory;\n\
             four = function (at: Ref(Array(u64, loop (k: Nat = 2, acc: Nat = .Zero) {\n\
             \x20       match k { .Zero { acc } .Succ(j) { self(k = j, acc = .Succ(acc)) } } })),\n\
             \x20   held: 0 Array(u64, 2), a: Access(at, held)) -> (a) { (a) };\n\
             five = function (n: u64) -> u64 {\n\
             \x20   zero: Array(u64, loop (k: Nat = 3, acc: Nat = .Zero) {\n\
             \x20       match k { .Zero { acc } .Succ(j) { self(k = j, acc = .Succ(acc)) } } }) = [0, 0, 0];\n\
             \x20   n\n\
             };\n",
        ),
        Vec::new(),
    );
}

/// What the kernel refuses of the definitions named in `names`, of the
/// program `text` over the library of the repository.
fn kernel_says_of_own(text: &str, names: &[&str]) -> Vec<(String, Why)> {
    kernel_says_over_the_library(text)
        .into_iter()
        .filter(|(name, _)| names.contains(&name.as_str()))
        .collect()
}

#[test]
fn a_lambda_captures_a_value_of_a_class_not_known_where_a_fact_says_it_is_objective() {
    // `lang.md` 2.5: `x: T` with `T: tracked Type` may be an `In` at a call,
    // so a lambda that mentions it needs `Objective(T)` in scope: as a
    // variable, or as a field of a variable in scope, as `law.plain` of
    // `ghost.lus`. With neither, the checker refuses it first (LUS4028).
    let text = "\
Keeps = 0 type (T: tracked Type) { pub Keeps(plain: Objective(T)) };
known = function (T: tracked Type, x: 0 T, plain: Objective(T))
    -> Eq(function (y: u64) -> T { x }, function (y: u64) -> T { x }) { .Refl };
field = function (T: tracked Type, x: 0 T, keeps: Keeps(T))
    -> Eq(function (y: u64) -> T { x }, function (y: u64) -> T { x }) { .Refl };
";
    assert_eq!(kernel_says_of_own(text, &["known", "field"]), Vec::new());
}

#[test]
fn the_proof_of_the_length_of_a_list_given_for_an_array_captures_nothing() {
    // `lang.md` 2.10: `append(front, back)` stands for an `Array(T, n)`,
    // and the checker carries the proof of its length with it. That proof
    // is the checker's decision of a goal of 3.1, which mentions `back`,
    // and a lambda in it is no capture of the program (2.5).
    let text = "\
(Ref, Access, Part) = std.memory;
pub extern glue: function (T: 1 Type, n: Nat, k: Nat, within: Le(k, n), front: 0 Array(T, k),
    back: 0 Array(T, sub(n, k)), at: Ref(Array(T, n)), part: Part)
    -> (access: Access(at, append(front, back), part));
";
    assert_eq!(kernel_says_of_own(text, &["glue"]), Vec::new());
}

#[test]
fn a_hypothesis_a_decided_hole_holds_captures_nothing() {
    // `lang.md` 3, 2.5: the length of `append(contents(items), ...)` is
    // stated by the checker in front of the hole of `take_past`, and the
    // hole holds it. A lambda in that statement is the checker's, over
    // `items`, which the goal mentions: no capture of the program.
    let text = "\
pub fits = function (T: Type, items: List(T), len: u64, cap: u64, bigger: u64,
                     len_ok: Eq(nat(len), length(items)), cap_ok: Le(nat(len), nat(cap)),
                     more: Lt(nat(cap), nat(bigger)))
    -> (kept: Eq(take(nat(bigger), append(contents(items), [.Uninit; sub(nat(cap), nat(len))])),
                 append(contents(items), [.Uninit; sub(nat(cap), nat(len))]))) {
    (kept = take_past(_, list = append(contents(items), [.Uninit; sub(nat(cap), nat(len))]),
        n = nat(bigger)))
};
";
    assert_eq!(kernel_says_of_own(text, &["fits"]), Vec::new());
}

#[test]
fn a_depth_is_computed_wherever_it_stands_in_a_goal() {
    // `lang.md` 3.6: outside `Lt(depth(P), level)`, `depth(P)` is `0` when
    // `P` reaches no bound, that bound when it reaches one, and the larger
    // of the bounds when it reaches several, an unknown tied to each pair by
    // two guarded facts. On a type variable it is an atom, which the fact
    // in scope speaks of.
    let text = "\
(Trade) = std.trade;
Two = tracked type { Two(a: Trade(Unit, Unit, 3), b: Trade(Unit, Unit, 9)) };
Three = tracked type {
    Three(a: Trade(Unit, Unit, 2), b: Trade(Unit, Unit, 7), c: Trade(Unit, Unit, 5))
};
One = tracked type { One(a: Trade(Unit, Unit, 4)) };
both = function (n: Nat) -> Le(depth(Two), 9) { _ };
three = function (n: Nat) -> Eq(depth(Three), 7) { _ };
single = function (n: Nat) -> Eq(depth(One), 4) { _ };
none = function (n: Nat) -> Eq(depth(Unit), 0) { _ };
sum = function (n: Nat) -> Le(add(depth(Two), depth(One)), 13) { _ };
generic = function (T: tracked Type, deep: Lt(depth(T), 5)) -> Le(depth(T), 4) { _ };
";
    let names = ["both", "three", "single", "none", "sum", "generic"];
    assert_eq!(kernel_says_of_own(text, &names), Vec::new());
}

#[test]
fn a_call_through_an_erased_function_read_off_a_record_is_a_term() {
    // `lang.md` 1.2, rule 6 of 1.3: `stays` gives a fact and takes nothing
    // used once, so it is an erased function, and a value of its type is
    // held at `0`. Such a value is closed, so a call through it is a term,
    // and stands in an erased field as it stands bound in front.
    let text = "\
Facts = type { Facts(n: u64, stays: function (k: u64) -> Eq(k, k)) };
same_of = function (k: u64) -> Eq(k, k) { .Refl };
make = function (n: u64) -> Facts { .Facts(n, stays = same_of) };
uses = function (n: u64) -> (k: u64, same: Eq(n, n)) {
    facts = make(n);
    (k = facts.n, same = facts.stays(k = n))
};
";
    assert_eq!(kernel_says_of_own(text, &["uses"]), Vec::new());
}

#[test]
fn a_definition_that_hands_an_action_to_a_call_is_an_action() {
    // Rule 6 of `lang.md` 1.3, read as 2.8 reads what may not end: a body
    // that mentions an action where it runs calls one, at the head of a
    // call or not. `boxed` binds a local with an address, so it is an
    // action. `bound` and `nested` hand it to `twice`, which calls it, so
    // both are actions too, and the table the checker gives says so.
    let text = "\
memory = std.memory;
(Ref, Access) = std.memory;
pub boxed = function (a: u64) -> u64 { c: u64 = a; p = c.ref; p.deref };
pub twice = function (f: function (x: u64) -> u64, n: u64) -> u64 { f(x = f(x = n)) };
pub id = function (v: u64) -> u64 { v };
pub bound = function (a: u64) -> u64 { y = twice(f = boxed, n = a); y };
pub nested = function (a: u64) -> u64 { id(v = twice(f = boxed, n = a)) };
";
    let names = ["boxed", "twice", "id", "bound", "nested"];
    assert_eq!(kernel_says_of_own(text, &names), Vec::new());
}

// ---- the indices of a `match` -----------------------------------------------------

#[test]
fn two_tuples_of_one_tuple_type_split_field_by_field() {
    // `lang.md` 2.6: the index `(m, n)` against `(x, x)` gives `m = x` and
    // `n = x`, so the branch knows `m` and `n` equal.
    accepted(
        "pub Twin = type (p: (a: Nat, b: Nat)) {\n\
         \x20   pub Twin(x: Nat): Self((x, x)),\n\
         };\n\
         pub same = function (m: Nat, n: Nat, t: Twin((m, n))) -> Eq(m, n) {\n\
         \x20   match t { .Twin(x) { .Refl } }\n\
         };\n",
    );
}

// ---- a loop -------------------------------------------------------------------------

#[test]
fn a_loop_that_is_no_action_stands_in_a_type_with_its_own_calls() {
    // `lang.md` 2.14, rule 6 of 1.3: the name of a loop is called in its
    // body only, so it is known, and the loop calls no action: the type of
    // `a ^ z` names the loop, and the call of its name there is a term.
    let text = "pub f = function (a: u64) -> u64 {\n\
                \x20   z = loop (i: u64 = a & 1) { .Yes = i < 3 else { .No { i } }; self(i = i + 1) };\n\
                \x20   a ^ z\n\
                };\n";
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

// ---- a constant -------------------------------------------------------------------

#[test]
fn a_constant_holds_the_address_of_a_cell_of_another_constant() {
    // `lang.md` 2.15: `index` at a closed index inside a constant gives
    // `at_cell(table.ref, 1)`, a symbol and a constant offset, so the
    // `const` computes to a value form and no call runs.
    let text = "memory = std.memory;\n\
                table: Array(u64, 4) = [1, 2, 3, 4];\n\
                x = const { (cell = c) = memory.index(at = table.ref, i = 1); c };\n\
                y = const { memory.index(at = table.ref, i = 2) };\n";
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

#[test]
fn a_loop_bound_to_a_local_stands_in_the_type_of_a_comparison() {
    // `lang.md` 2.14, rule 6 of 1.3: the type of `sum == 3` names the loop
    // `sum` stands for, with the fuel the checker infers; the loop calls no
    // action, so it is a term there, its own calls too.
    let text = "pub count_to = function (count: u64) -> u64 {\n\
                \x20   sum: u64 = loop (i: u64 = 0) { .Yes = i < count else { .No { i } }; self(i = i + 1) };\n\
                \x20   match sum == 3 {\n\
                \x20       .Yes { 1 }\n\
                \x20       .No { 0 }\n\
                \x20   }\n\
                };\n";
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

#[test]
fn a_call_through_a_parameter_of_a_lambda_named_in_a_type_is_a_term() {
    // `lang.md` 1.1, rule 6 of 1.3: `d` is a call that is a term, so the
    // equation of `match d` names it, and the lambda it is given stands in
    // a type. A parameter that a term in an erased position binds is held
    // at `0`, so the call through `g` there is a term.
    let text = "pub extern decide: function (\n\
                \x20   test: function (g: function (y: u64) -> Dec(Eq(y, 0)), v: u64) -> u64,\n\
                \x20   v: u64,\n\
                ) -> Dec(Eq(v, 0));\n\
                pub use_it = function (n: u64) -> u64 {\n\
                \x20   d = decide(test = function (g: function (y: u64) -> Dec(Eq(y, 0)), v: u64) -> u64 {\n\
                \x20       match g(y = v) { .Yes { 0 } .No { 1 } }\n\
                \x20   }, v = n);\n\
                \x20   match d { .Yes { 0 } .No { 1 } }\n\
                };\n";
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

// ---- what is read of a cell is its content ---------------------------------------

/// The program a trace merges in: the second `match` reads what the first
/// one did, and the first one's scrutinee is a value read from an array
/// whose content is known.
const READ_THEN_TWO_MATCHES: &str = "\
(Host, puts) = std.effects;
main = function (host: Host(.Nil)) -> (host: Host(_)) {
    cells: Array(u64, 2) = [5, 32];
    x = cells[0];
    match x == 5 {
        .Yes { puts(text = \"a\"); }
        .No { puts(text = \"b\"); }
    };
    match x == 32 {
        .Yes { puts(text = \"c\"); }
        .No { }
    };
};
";

/// In the branch of a read where the value read is the cell's content, a
/// machine call on it computes as the elaborator computes it, and a call
/// that is no term, read twice under the same values, is one value
/// (`lang.md` 2.10, rule 6 of 1.3): the trace the second `match` starts
/// from converts with no proof of it.
#[test]
fn a_value_read_where_the_content_is_known_computes_and_a_binding_read_twice_is_one() {
    assert_eq!(
        kernel_says_over_the_library_as(READ_THEN_TWO_MATCHES, true),
        Vec::new()
    );
    assert_eq!(
        kernel_says_over_the_library(READ_THEN_TWO_MATCHES),
        Vec::new()
    );
}
