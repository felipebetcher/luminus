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
public Unit = free type { public Unit };
public Empty = type { };
public Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
public absurd = function (T: Type, e: Empty) -> T { match e { } };
public Equal = proposition type (T: Type, left: T, right: T) {
    public Reflexivity: Self(left, left),
};
public Option = type (T: Type) {
    public None,
    public Some(value: T),
};
public Decision = free type (P: ghost Type) {
    public Yes(proof: P),
    public No(refutation: Not(P)),
};
public Natural = type {
    public Zero,
    public Successor(predecessor: Self),
};
public natural_sum = function (a: Natural, b: Natural) -> Natural {
    match a {
        .Zero { b }
        .Successor(a1) { .Successor(self(a1, b)) }
    }
};
public sub = function (a: Natural, b: Natural) -> Natural {
    match b {
        .Zero { a }
        .Successor(b1) {
            match a {
                .Zero { .Zero }
                .Successor(a1) { self(a1, b1) }
            }
        }
    }
};
public NaturalLessOrEqual = type (m: Natural, n: Natural) {
    public LessOrEqualReflexive: Self(m, m),
    public LessOrEqualStep(k: Natural, rest: Self(m, k)): Self(m, .Successor(k)),
};
public NaturalLess = function (m: Natural, n: Natural) -> Type {
    .Successor(m) <= n
};
public half = function (n: Natural) -> Natural {
    match n {
        .Zero { .Zero }
        .Successor(m) {
            match m {
                .Zero { .Zero }
                .Successor(k) { .Successor(self(k)) }
            }
        }
    }
};
public List = ghost type (T: Type) {
    public Nil,
    public Prepend(head: T, tail: Self(T)),
};
public length = function (T: Type, items: List(T)) -> Natural {
    match items {
        .Nil { .Zero }
        .Prepend(_, tail) { .Successor(self(tail)) }
    }
};
public replicate = function (T: Type, count: Natural, item: T) -> List(T) {
    match count {
        .Zero { .Nil }
        .Successor(rest) { .Prepend(item, self(rest, item)) }
    }
};
public sym = function (T: Type, a: T, b: T, equal: a == b) -> b == a {
    match equal {
        .Reflexivity { .Reflexivity }
    }
};
public trans = function (T: Type, a: T, b: T, c: T, ab: a == b, bc: b == c) -> a == c {
    match bc {
        .Reflexivity { ab }
    }
};
public cast = function (
    T: Type,
    from: ghost T,
    to: ghost T,
    Family: function (x: T) -> Type,
    value: Family(from),
    equal: from == to,
) -> Family(to) {
    match equal {
        .Reflexivity { value }
    }
};
public cong = function (A: Type, B: Type, f: ghost function (x: A) -> B, a: A, b: A, equal: a == b)
    -> f(a) == f(b) {
    match equal {
        .Reflexivity { .Reflexivity }
    }
};
public dropping_successor_keeps_less_or_equal = function (m: Natural, n: Natural, less_or_equal: .Successor(m) <= n) -> m <= n {
    match less_or_equal {
        .LessOrEqualReflexive { .LessOrEqualStep(.LessOrEqualReflexive) }
        .LessOrEqualStep(rest) { .LessOrEqualStep(self(rest)) }
    }
};
public predecessor_keeps_less_or_equal = function (m: Natural, n: Natural, less_or_equal: NaturalLessOrEqual(.Successor(m), .Successor(n))) -> m <= n {
    match less_or_equal {
        .LessOrEqualReflexive { .LessOrEqualReflexive }
        .LessOrEqualStep(rest) { dropping_successor_keeps_less_or_equal(rest) }
    }
};
public predecessor_keeps_less = function (a: Natural, b: Natural, less: NaturalLess(.Successor(a), .Successor(b))) -> a < b {
    predecessor_keeps_less_or_equal(less)
};
equal_successor = ghost function (a: Natural, b: Natural, known: Decision(a == b)) -> Decision(Natural.Successor(a) == Natural.Successor(b)) {
    match known {
        .Yes(proof = same) { .Yes }
        .No(refutation = differ) { .No(refutation = function (same) { absurd() }) }
    }
};
public decide_natural_equal = ghost function (a: Natural, b: Natural) -> Decision(a == b) {
    match a {
        .Zero {
            match b {
                .Zero { .Yes(proof = .Reflexivity) }
                .Successor(b1) { .No(refutation = function (same) { absurd() }) }
            }
        }
        .Successor(a1) {
            match b {
                .Zero { .No(refutation = function (same) { absurd() }) }
                .Successor(b1) { equal_successor(self(a = a1, b = b1)) }
            }
        }
    }
};
public append = function (T: Type, left: List(T), right: List(T)) -> List(T) {
    match left {
        .Nil { right }
        .Prepend(head, tail) { .Prepend(head, self(tail, right)) }
    }
};
public take = function (T: Type, count: Natural, items: List(T)) -> List(T) {
    match count {
        .Zero { .Nil }
        .Successor(count1) {
            match items {
                .Nil { .Nil }
                .Prepend(head, tail) { .Prepend(head, self(count1, tail)) }
            }
        }
    }
};
public drop = function (T: Type, count: Natural, items: List(T)) -> List(T) {
    match count {
        .Zero { items }
        .Successor(count1) {
            match items {
                .Nil { .Nil }
                .Prepend(_, tail) { self(count1, tail) }
            }
        }
    }
};
public set_nth = function (T: Type, items: List(T), i: Natural, value: T) -> List(T) {
    match items {
        .Nil { .Nil }
        .Prepend(head, tail) {
            match i {
                .Zero { .Prepend(value, tail) }
                .Successor(i1) { .Prepend(head, self(tail, i1, value)) }
            }
        }
    }
};
public nth = ghost function (
    T: Type,
    items: List(T),
    index: Natural,
    in_bounds: index < length(items),
) -> T {
    match items {
        .Nil { match in_bounds { } }
        .Prepend(head, tail) {
            match index {
                .Zero { head }
                .Successor(index1) { self(tail, index1, predecessor_keeps_less(_, _, in_bounds)) }
            }
        }
    }
};
public length_of_append_is_sum_of_lengths = function (T: Type, left: List(T), right: List(T))
    -> length(append(left, right)) == length(left) + length(right) {
    match left {
        .Nil { .Reflexivity }
        .Prepend(_, tail) { cong(function (n) { .Successor(n) }, self(tail, right)) }
    }
};
public length_of_replicate_is_count = function (T: Type, count: Natural, item: T)
    -> length(replicate(count, item)) == count {
    match count {
        .Zero { .Reflexivity }
        .Successor(count1) { cong(function (n) { .Successor(n) }, self(item, count = count1)) }
    }
};
public length_of_take_is_count = function (T: Type, items: List(T), count: Natural, fits: count <= length(items))
    -> length(take(count, items)) == count {
    match count {
        .Zero { .Reflexivity }
        .Successor(count1) {
            match items {
                .Nil { match fits { } }
                .Prepend(_, tail) {
                    cong(function (n) { .Successor(n) }, self(tail, predecessor_keeps_less_or_equal(fits)))
                }
            }
        }
    }
};
public length_of_take_is_minimum = function (T: Type, items: List(T), count: Natural)
    -> length(take(count, items)) == sub(length(items), sub(length(items), count)) {
    match count {
        .Zero { _ }
        .Successor(count1) {
            match items {
                .Nil { .Reflexivity }
                .Prepend(_, tail) {
                    shorter = self(tail, count1);
                    _
                }
            }
        }
    }
};
public length_of_drop_is_difference = function (T: Type, items: List(T), count: Natural)
    -> length(drop(count, items)) == sub(length(items), count) {
    match count {
        .Zero { .Reflexivity }
        .Successor(count1) {
            match items {
                .Nil { .Reflexivity }
                .Prepend(_, tail) { self(tail, count1) }
            }
        }
    }
};
public setting_element_keeps_length = function (T: Type, items: List(T), i: Natural, value: T)
    -> length(set_nth(items, i, value)) == length(items) {
    match items {
        .Nil { .Reflexivity }
        .Prepend(_, tail) {
            match i {
                .Zero { .Reflexivity }
                .Successor(i1) { cong(function (n) { .Successor(n) }, self(tail, i1, value)) }
            }
        }
    }
};
public Content = ghost type (T: Type) {
    public Uninitialized,
    public Initialized(value: T),
};
public contents = function (T: Type, items: List(T)) -> List(Content(T)) {
    match items {
        .Nil { .Nil }
        .Prepend(head, tail) { .Prepend(.Initialized(head), self(tail)) }
    }
};
public content_at = function (T: Type, c: List(Content(T)), i: Natural) -> Content(T) {
    match c {
        .Nil { .Uninitialized }
        .Prepend(head, tail) {
            match i {
                .Zero { head }
                .Successor(i1) { self(tail, i1) }
            }
        }
    }
};
public update = function (T: Type, c: List(Content(T)), i: Natural, value: Content(T))
    -> List(Content(T)) {
    match c {
        .Nil { .Nil }
        .Prepend(head, tail) {
            match i {
                .Zero { .Prepend(value, tail) }
                .Successor(i1) { .Prepend(head, self(tail, i1, value)) }
            }
        }
    }
};
public update_writes_its_index = function (
    T: Type,
    c: List(Content(T)),
    i: Natural,
    value: Content(T),
    in_range: i < length(c),
) -> content_at(update(c, i, value), i) == value {
    match c {
        .Nil { match in_range { } }
        .Prepend(_, tail) {
            match i {
                .Zero { .Reflexivity }
                .Successor(i1) { self(tail, i1, predecessor_keeps_less(_, _, in_range)) }
            }
        }
    }
};
public update_keeps_other_indices = function (
    T: Type,
    c: List(Content(T)),
    i: Natural,
    j: Natural,
    value: Content(T),
    other: i != j,
) -> content_at(update(c, i, value), j) == content_at(c, j) {
    match c {
        .Nil { .Reflexivity }
        .Prepend(_, tail) {
            match i {
                .Zero {
                    match j {
                        .Zero { match other(.Reflexivity) { } }
                        .Successor(j1) { .Reflexivity }
                    }
                }
                .Successor(i1) {
                    match j {
                        .Zero { .Reflexivity }
                        .Successor(j1) { self(tail, i1, j1, value, _) }
                    }
                }
            }
        }
    }
};
public append_keeps_left_contents = function (
    T: Type,
    left: List(Content(T)),
    right: List(Content(T)),
    i: Natural,
    in_left: i < length(left),
) -> content_at(append(left, right), i) == content_at(left, i) {
    match left {
        .Nil { match in_left { } }
        .Prepend(_, tail) {
            match i {
                .Zero { .Reflexivity }
                .Successor(i1) { self(tail, right, i1, predecessor_keeps_less(_, _, in_left)) }
            }
        }
    }
};
public append_shifts_right_contents = function (
    T: Type,
    left: List(Content(T)),
    right: List(Content(T)),
    i: Natural,
    past: length(left) <= i,
) -> content_at(append(left, right), i) == content_at(right, sub(i, length(left))) {
    match left {
        .Nil { .Reflexivity }
        .Prepend(_, tail) {
            match i {
                .Zero { match past { } }
                .Successor(i1) { self(tail, right, predecessor_keeps_less_or_equal(past)) }
            }
        }
    }
};
public every_content_of_replicate_is_value = function (T: Type, n: Natural, value: Content(T), i: Natural, in_range: i < n)
    -> content_at(replicate(n, value), i) == value {
    match n {
        .Zero { match in_range { } }
        .Successor(n1) {
            match i {
                .Zero { .Reflexivity }
                .Successor(i1) { self(n1, i1, predecessor_keeps_less(_, _, in_range)) }
            }
        }
    }
};
public contents_hold_initialized_elements = function (T: Type, items: List(T), i: Natural, in_bounds: i < length(items))
    -> content_at(contents(items), i) == .Initialized(nth(items, i, in_bounds)) {
    match items {
        .Nil { match in_bounds { } }
        .Prepend(_, tail) {
            match i {
                .Zero { .Reflexivity }
                .Successor(i1) { self(tail, i1, predecessor_keeps_less(_, _, in_bounds)) }
            }
        }
    }
};
public take_keeps_contents_below_count = function (T: Type, c: List(Content(T)), n: Natural, i: Natural, in_range: i < n)
    -> content_at(take(n, c), i) == content_at(c, i) {
    match n {
        .Zero { match in_range { } }
        .Successor(n1) {
            match c {
                .Nil { .Reflexivity }
                .Prepend(_, tail) {
                    match i {
                        .Zero { .Reflexivity }
                        .Successor(i1) { self(tail, n1, i1, predecessor_keeps_less(_, _, in_range)) }
                    }
                }
            }
        }
    }
};
public drop_shifts_contents_by_count = function (T: Type, c: List(Content(T)), n: Natural, i: Natural)
    -> content_at(drop(n, c), i) == content_at(c, n + i) {
    match n {
        .Zero { .Reflexivity }
        .Successor(n1) {
            match c {
                .Nil { .Reflexivity }
                .Prepend(_, tail) { self(tail, n1, i) }
            }
        }
    }
};
public update_keeps_length = function (T: Type, c: List(Content(T)), i: Natural, value: Content(T))
    -> length(update(c, i, value)) == length(c) {
    match c {
        .Nil { .Reflexivity }
        .Prepend(_, tail) {
            match i {
                .Zero { .Reflexivity }
                .Successor(i1) { cong(function (n) { .Successor(n) }, self(tail, i1, value)) }
            }
        }
    }
};
public contents_keep_length = function (T: Type, items: List(T))
    -> length(contents(items)) == length(items) {
    match items {
        .Nil { .Reflexivity }
        .Prepend(_, tail) { cong(function (n) { .Successor(n) }, self(tail)) }
    }
};
public prepend_same = function (T: Type, head: T, a: List(T), b: List(T), same: a == b)
    -> List.Prepend(head, a) == List.Prepend(head, b) {
    match same {
        .Reflexivity { .Reflexivity }
    }
};
public update_inside_items_sets_element = function (
    T: Type,
    items: List(T),
    spare: List(Content(T)),
    i: Natural,
    value: T,
    in_range: i < length(items),
) -> update(append(contents(items), spare), i, .Initialized(value)) == append(contents(set_nth(items, i, value)), spare) {
    match items {
        .Nil { match in_range { } }
        .Prepend(head, tail) {
            match i {
                .Zero { .Reflexivity }
                .Successor(i1) {
                    prepend_same(
                        self(tail, spare, i1, value, predecessor_keeps_less(_, _, in_range)),
                        head = .Initialized(head),
                    )
                }
            }
        }
    }
};
public Trivial = ghost type { public Trivial };
public Filled = function (T: Type, value: T) -> ghost Type { Trivial };
public Full = ghost type (T: Type, content: Content(T)) {
    public Full(value: T, filled: Filled(value)): Self(.Initialized(value)),
};
public external Array: function (T: linear Type, n: Natural) -> linear Type;
";

/// The machine, as far as the programs go: the integer types as
/// `machine.lus` declares them, and the number of a `u64`.
const MACHINE: &str = "\
public Sign = ghost type { public Unsigned, public Signed };
public Width = ghost type { public Bits8, public Bits16, public Bits32, public Bits64 };
public external MachineInteger: function (sign: Sign, width: Width) -> free Type;
public u64 = MachineInteger(.Unsigned, .Bits64);
public external natural: function (width: Width, x: MachineInteger(.Unsigned, width)) -> Natural;
";

/// `memory.lus`, as far as the programs go.
const MEMORY: &str = "\
public external Pointer: function (T: Type) -> free Type;
public Above = ghost type {
    Last(n: Natural),
    More(n: Natural, rest: Self),
};
public Part = ghost type {
    Whole(n: Natural),
    Fraction(whole: Natural, rest: Above),
};
public external Access: function (T: Type, at: Pointer(T), content: Content(T), part: Part = 1)
    -> tracked Type;
public external Shell: function (T: Type, at: Pointer(T), content: Content(T), part: Part = 1)
    -> tracked Type;
public external read: function (
    T: free Type,
    at: Pointer(T),
    content: Content(T),
    part: Part,
    full: Full(content),
    access: Access(at, content, part),
) -> (got: T, same: .Initialized(got) == content, access);
public external move_out: function (
    T: linear Type,
    at: Pointer(T),
    content: Content(T),
    full: Full(content),
    access: Access(at, content),
) -> (got: T, same: .Initialized(got) == content, access: Access(at, .Uninitialized));
public external write: function (T: linear Type, at: Pointer(T), access: Access(at, .Uninitialized), value: T)
    -> (access: Access(at, value));
public external forget: tracked function (
    T: free Type,
    at: Pointer(T),
    content: Content(T),
    access: Access(at, content),
) -> (access: Access(at, .Uninitialized));
public external Region: ghost Type;
public external heap: Region;
public external Heap: tracked Type;
public external allocate: function (T: linear Type, state: Heap)
    -> (state, made: Option((at: Pointer(T), access: Access(at, .Uninitialized))));
public external deallocate: function (T: linear Type, state: Heap, at: Pointer(T), access: Access(at, .Uninitialized))
    -> (state);
public Allocator = free type (id: Region) {
    public Allocator(
        State: tracked Type,
        allocate: function (T: linear Type, state: State)
            -> (state, made: Option((at: Pointer(T), access: Access(at, .Uninitialized)))),
        deallocate: function (T: linear Type, state: State, at: Pointer(T), access: Access(at, .Uninitialized))
            -> (state),
    ),
};
public malloc: Allocator(heap) = .Allocator(allocate, deallocate);
";

/// A module of types with parameters to leave out, and of keepers: a trait
/// whose operation takes a token, with two instances.
const SHELF: &str = "\
(Region, heap) = std.memory;
public Keeper = free type (id: Region) {
    public Keeper(State: tracked Type, touch: function (state: State, x: u64) -> (state, got: u64)),
};
public external Plain: tracked Type;
public external plain_touch: function (state: Plain, x: u64) -> (state, got: u64);
public plain: Keeper(heap) = .Keeper(touch = plain_touch);
public external other: Region;
public external Odd: tracked Type;
public external odd_touch: function (state: Odd, x: u64) -> (state, got: u64);
public odd: Keeper(other) = .Keeper(touch = odd_touch);
public Rack = type (T: free Type, items: List(T), id: Region, K: Keeper(id) = plain) {
    public Rack(count: u64),
};
public Point = type { public Point(x: u64, y: u64) };
";

/// The names of the library a test writes bare.
const NAMES: &str = "\
memory = std.memory;
(Pointer, Part, Access, Region, heap) = std.memory;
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
    // A type former is a callee of class `ghost`: no binder of it is in the
    // program, so no argument of it is a code address the call could run,
    // and the call is a term whatever its arguments hold (rule 6 of
    // `lang.md` 1.3, 2.3, 2.5). `odd` holds `odd_touch`, which takes a
    // token.
    accepted(
        "public count = function (held: ghost Rack(T = u64, K = odd)) -> Natural {\n\
         \x20   length(held.items)\n\
         };\n",
    );
}

#[test]
fn an_erased_function_is_given_an_instance_that_holds_actions() {
    // The instance is a term (rule 6 of `lang.md` 1.3), so it stands where
    // nothing runs.
    accepted(
        "public Kept = function (id: Region, K: Keeper(id)) -> ghost Type { K == K };\n\
         public kept = function (same: Kept(odd)) -> Natural { .Zero };\n",
    );
}

#[test]
fn an_erased_function_states_a_fact_of_a_call_through_its_parameter() {
    // An erased function holds every binder at `ghost` (`lang.md` 1.2), and a
    // call through a function value held at `ghost` is a term (rule 6 of 1.3),
    // so its result type speaks of the call, and of a call given the value.
    accepted(
        "public h = function (k: function (x: Natural) -> Natural) -> Natural { a = k(.Zero); a };\n\
         public through = function (k: function (x: Natural) -> Natural) -> k(.Zero) == k(.Zero) {\n\
         \x20   .Reflexivity\n\
         };\n\
         public given = function (k: function (x: Natural) -> Natural) -> h(k) == h(k) { .Reflexivity };\n",
    );
}

#[test]
fn one_binding_of_a_call_through_a_parameter_is_one_value() {
    // The call is no term, so its binding names a new value (rule 6 of
    // `lang.md` 1.3, 2.7): the name is equal to itself, and a block that
    // binds the call gives a new value of its own.
    accepted(
        "public once = function (k: function (x: Natural) -> Natural) -> Natural {\n\
         \x20   a = k(.Zero);\n\
         \x20   same: a == a = .Reflexivity;\n\
         \x20   b = { c = k(.Zero); c };\n\
         \x20   again: Equal(b, b) = .Reflexivity;\n\
         \x20   b\n\
         };\n",
    );
}

#[test]
fn the_state_of_an_instance_is_the_type_it_was_given() {
    // A field of an instance computes to what the constructor was given
    // (`lang.md` 2.4).
    assert_eq!(
        kernel_says("public same: memory.malloc.State == memory.Heap = .Reflexivity;\n"),
        Vec::new()
    );
}

// ---- a local with an address ------------------------------------------------------

#[test]
fn a_local_with_an_address_is_read_beside_an_operator_in_a_branch() {
    // `x` is a cell, so its read is a call of `read`, bound in front of
    // the statement with its equation taken apart, as `.Reflexivity = same;` does
    // (`lang.md` 2.7, 2.10). The operator is bound after it, and the proof
    // it owes stands in the branch of that equation: there the value read
    // is the content, by conversion (2.6).
    let refused = kernel_says_over_the_library(
        "(Pointer, Access) = std.memory;\n\
         public external pass: function (v: u64, w: u64) -> u64;\n\
         public external touch: function (at: Pointer(u64), old: ghost u64, access: Access(at, old))\n\
         \x20   -> (access: Access(at, old));\n\
         public demo = function (n: u64, x: u64) -> u64 {\n\
         \x20   touch(at = x.pointer);\n\
         \x20   match equal(a = n, b = 0) {\n\
         \x20       .Yes { 0 }\n\
         \x20       .No { pass(v = x, w = n - 1) }\n\
         \x20   }\n\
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
        "public demo = function (seed: u64) -> u64 {\n\
         \x20   numbers: Array(u64, 3) = [seed, 1, 2];\n\
         \x20   seed\n\
         };\n",
    );
    // The cells of `[seed; 4]` are full too: the content is
    // `[.Initialized(seed); 4]`.
    accepted(
        "public demo = function (seed: u64) -> u64 {\n\
         \x20   numbers: Array(u64, 4) = [seed; 4];\n\
         \x20   seed\n\
         };\n",
    );
}

// ---- a some-type ------------------------------------------------------------------

#[test]
fn a_local_of_a_some_type_is_a_cell_of_it() {
    // `shelf.pointer` is a `Pointer(Shelf(T = u64))`: the cell holds some `Shelf`,
    // the tuple of its `items`, erased, and of the value, named `self`
    // (`lang.md` 2.3, 2.10).
    accepted(
        "public Shelf = type (T: free Type, items: List(T)) {\n\
         \x20   public Shelf(count: u64, length_ok: count == length(items)),\n\
         };\n\
         public external peek: function (\n\
         \x20   vector: Pointer(Shelf(T = u64)),\n\
         \x20   held: ghost Shelf(T = u64),\n\
         \x20   part: Part,\n\
         \x20   read: Access(vector, held, part),\n\
         ) -> (count: u64, read);\n\
         public demo = function (items: List(u64), shelf: Shelf(items)) -> u64 {\n\
         \x20   (count = seen) = peek(vector = shelf.pointer);\n\
         \x20   seen\n\
         };\n",
    );
}

#[test]
fn the_address_of_a_dependent_field_is_taken_alike_by_both_checkers() {
    accepted(
        "public Buf = type { public Buf(capacity: u64, data: Pointer(Array(u64, capacity))) };\n\
         public demo = function (p: Pointer(Buf)) -> u64 {\n\
         \x20   a = p.data.pointer;\n\
         \x20   0\n\
         };\n",
    );
}

#[test]
fn a_read_through_the_address_of_a_dependent_field_is_accepted() {
    // The cell of `data` is a some-type of `capacity` and the field, `(capacity: 0
    // u64, self: Pointer(Array(u64, natural(cap))))`, and its read asks it full.
    // Its layout is known whatever `capacity` is, so `Filled` of what it holds
    // computes (`lang.md` 2.10, 3.1).
    let refused = kernel_says_over_the_library(
        "memory = std.memory;\n\
         (Pointer, Access) = std.memory;\n\
         Buf = type { public Buf(capacity: u64, data: Pointer(Array(u64, capacity))) };\n\
         demo = function (p: Pointer(Buf), held: ghost Buf, access: Access(p, held))\n\
         \x20   -> (access, got: u64) {\n\
         \x20   a = p.data.pointer;\n\
         \x20   (got = g) = memory.read(at = a);\n\
         \x20   (got = 0)\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
}

// ---- an array in an erased position -----------------------------------------------

#[test]
fn a_repeat_of_a_count_that_is_no_number_is_the_content_of_an_array_of_that_length() {
    // `[.Uninitialized; n]` is a list of `n` contents, whatever `n` is, so it is
    // the content of an `Array(T, n)` (`lang.md` 2.10, 2.11). It is a call
    // of `replicate`, whose body waits on `n`.
    accepted(
        "public external fresh: function (T: linear Type, n: Natural)\n\
         \x20   -> (at: Pointer(Array(T, n)), access: Access(at, [.Uninitialized; n]));\n",
    );
}

/// A declared function over `T`, `n` and a list `cells` of `n` contents of
/// `T`, with `rest` for its other binders and its result.
fn over_cells(rest: &str) -> String {
    format!(
        "public external f: function (T: linear Type, n: Natural, cells: List(Content(T)),\n\
         \x20   whole: length(cells) == n, {rest};\n"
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
    // `array_length` gives `Equal(length(a), n)` of any erased array (`lang.md`
    // 2.10), so a list of another length given for one proves a false
    // equation: `.Nil` for five cells proves `Equal(0, 5)`.
    wrong_length(
        "public external array_length: function (T: linear Type, n: Natural, a: ghost Array(T, n)) -> length(a) == n;\n\
         public f = function (T: linear Type, n: Natural, five: n == 5) -> 0 == n {\n\
         \x20   array_length(.Nil, T = T, n = n)\n\
         };\n",
    );
}

#[test]
fn a_list_whose_length_a_fact_in_scope_states_is_the_content_of_an_array() {
    accepted(&over_cells(
        "at: Pointer(Array(T, n)), access: Access(at, cells)) -> (access)",
    ));
}

#[test]
fn a_list_written_out_onto_a_list_is_one_longer_for_each_item() {
    // `length` computes through `.Prepend` (`lang.md` 2.10). `two_more` is no
    // function the checker knows: its call unfolds to the list it writes.
    let two_more = |rest: &str| {
        format!(
            "public two_more = function (T: Type, rest: List(Content(T))) -> List(Content(T)) {{\n\
             \x20   .Prepend(.Uninitialized, .Prepend(.Uninitialized, rest))\n\
             }};\n{}",
            over_cells(rest)
        )
    };
    accepted(&two_more(
        "at: Pointer(Array(T, .Successor(.Successor(n)))), access: Access(at, two_more(cells))) -> (access)",
    ));
    wrong_length(&two_more(
        "at: Pointer(Array(T, .Successor(n))), access: Access(at, two_more(cells))) -> (access)",
    ));
}

#[test]
fn an_append_is_as_long_as_its_two_lists() {
    accepted(&over_cells(
        "m: Natural, more: List(Content(T)), other: length(more) == m,\n\
         \x20   at: Pointer(Array(T, m + n)), access: Access(at, append(cells, more))) -> (access)",
    ));
    wrong_length(&over_cells(
        "m: Natural, more: List(Content(T)), other: length(more) == m,\n\
         \x20   at: Pointer(Array(T, n + n)), access: Access(at, append(cells, more))) -> (access)",
    ));
}

#[test]
fn a_repeat_is_as_long_as_its_count() {
    accepted(&over_cells(
        "k: Natural, at: Pointer(Array(T, n + k)),\n\
         \x20   access: Access(at, append(cells, [.Uninitialized; k]))) -> (access)",
    ));
    wrong_length(&over_cells(
        "k: Natural, at: Pointer(Array(T, n)), access: Access(at, [.Uninitialized; k])) -> (access)",
    ));
}

// ---- a closed repeat -------------------------------------------------------------

// A closed `replicate(n, e)` is kept as that call and its `n` cells are
// never made: `length` of it is `n`, `content_at` of it at a closed index is
// `e` below `n` and `.Uninitialized` from `n` on, and two of them are compared by
// their counts and copies (`lang.md` 2.11). The count here is far past what
// a list of cells could hold.

#[test]
fn the_length_of_a_long_repeat_is_its_count_by_conversion() {
    accepted(
        "public long = function (e: u64) -> length(replicate(1099511627776, e)) == 1099511627776 {\n\
         \x20   .Reflexivity\n\
         };\n",
    );
}

#[test]
fn a_cell_of_a_long_repeat_is_the_copy_below_its_count_and_empty_from_it_on() {
    accepted(
        "public below = function (e: Content(u64))\n\
         \x20   -> content_at(replicate(1099511627776, e), 1099511627775) == e {\n\
         \x20   .Reflexivity\n\
         };\n\
         public at = function (e: Content(u64))\n\
         \x20   -> content_at(replicate(1099511627776, e), 1099511627776) == .Uninitialized {\n\
         \x20   .Reflexivity\n\
         };\n",
    );
}

#[test]
fn two_long_repeats_are_equal_by_their_counts_and_copies() {
    accepted(
        "public same = function (e: u64)\n\
         \x20   -> replicate(1099511627776, e) == replicate(1099511627775 + 1, e) {\n\
         \x20   .Reflexivity\n\
         };\n",
    );
}

// A write at a closed index over a closed repeat, and a write over such a
// write, is kept as that call: `length` of it is the count, `content_at` of
// it at a closed index is the last content written there, or the copy where
// nothing was, and `.Uninitialized` from the count on, and `contents` of a repeat
// is the repeat of `.Initialized` of its copy (`lang.md` 2.11).

#[test]
fn a_cell_written_over_a_long_repeat_is_the_last_content_written_there() {
    accepted(
        "public last = function (e: Content(u64), v: Content(u64), w: Content(u64))\n\
         \x20   -> content_at(update(update(replicate(1099511627776, e), 1099511627775, v), 1099511627775, w), 1099511627775) == w {\n\
         \x20   .Reflexivity\n\
         };\n\
         public other = function (e: Content(u64), v: Content(u64), w: Content(u64))\n\
         \x20   -> content_at(update(update(replicate(1099511627776, e), 1099511627775, v), 3, w), 1099511627775) == v {\n\
         \x20   .Reflexivity\n\
         };\n\
         public copy = function (e: Content(u64), v: Content(u64))\n\
         \x20   -> content_at(update(replicate(1099511627776, e), 1099511627775, v), 4) == e {\n\
         \x20   .Reflexivity\n\
         };\n\
         public past = function (e: Content(u64), v: Content(u64))\n\
         \x20   -> content_at(update(replicate(1099511627776, e), 1099511627775, v), 1099511627776) == .Uninitialized {\n\
         \x20   .Reflexivity\n\
         };\n\
         public long = function (e: Content(u64), v: Content(u64))\n\
         \x20   -> length(update(replicate(1099511627776, e), 1099511627775, v)) == 1099511627776 {\n\
         \x20   .Reflexivity\n\
         };\n\
         public full = function (e: u64)\n\
         \x20   -> contents(replicate(1099511627776, e)) == replicate(1099511627776, .Initialized(e)) {\n\
         \x20   .Reflexivity\n\
         };\n",
    );
}

#[test]
fn a_cell_written_at_the_end_of_a_long_local_array_is_read_back() {
    // `data` holds `[.Initialized(7); 100000]` and then that list written at its
    // last cell: the read owes that cell full, and gives its content, each
    // found off the calls and not the `100000` cells.
    let refused = kernel_says_over_the_library(
        "(Host, exit, Exited) = std.effects;\n\
         main = function (host: Host(.Nil)) -> Exited {\n\
         \x20   data: Array(u64, 100000) = [7; 100000];\n\
         \x20   mutable data[99999] = 3;\n\
         \x20   exit(status = data[99999])\n\
         };\n",
    );
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_local_array_of_many_cells_costs_what_one_of_four_does() {
    // The content of `xs` is `[.Initialized(0); 100000]` until the write, and then
    // that list with one cell set: its length, and the cell read back, are
    // each found without the `100000` cells.
    let refused = kernel_says_over_the_library(
        "(Host, exit, Exited) = std.effects;\n\
         big = function (i: u64, inside: natural(i) < 100000) -> u64 {\n\
         \x20   xs: Array(u64, 100000) = [0; 100000];\n\
         \x20   mutable xs[i] = 7;\n\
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
    // The read of `xs` owes `Filled` of `[.Initialized(1); 100000]`: its class is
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
        "k: Natural, fits: k <= n, at: Pointer(Array(T, k)),\n\
         \x20   access: Access(at, take(k, cells))) -> (access)",
    ));
    wrong_length(&over_cells(
        "k: Natural, at: Pointer(Array(T, k)), access: Access(at, take(k, cells))) -> (access)",
    ));
}

#[test]
fn a_drop_is_as_long_as_what_is_left_and_truncates() {
    accepted(&over_cells(
        "k: Natural, at: Pointer(Array(T, sub(n, k))),\n\
         \x20   access: Access(at, drop(k, cells))) -> (access)",
    ));
    // With `k` at most `n`, what is left and `k` make `n`.
    accepted(&over_cells(
        "k: Natural, r: Natural, fits: k <= n, sum: r + k == n, at: Pointer(Array(T, r)),\n\
         \x20   access: Access(at, drop(k, cells))) -> (access)",
    ));
    // Past the end nothing is left, so no `r` with `r + k = n` is the
    // length without the order.
    wrong_length(&over_cells(
        "k: Natural, at: Pointer(Array(T, n)), access: Access(at, drop(k, cells))) -> (access)",
    ));
}

#[test]
fn an_update_is_as_long_as_the_list_it_changes() {
    accepted(&over_cells(
        "i: Natural, at: Pointer(Array(T, n)),\n\
         \x20   access: Access(at, update(cells, i, .Uninitialized))) -> (access)",
    ));
    wrong_length(&over_cells(
        "i: Natural, at: Pointer(Array(T, .Successor(n))),\n\
         \x20   access: Access(at, update(cells, i, .Uninitialized))) -> (access)",
    ));
}

#[test]
fn the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list() {
    let over_items = |rest: &str| {
        format!(
            "public external f: function (T: linear Type, n: Natural, items: List(T),\n\
             \x20   whole: length(items) == n, i: Natural, value: T, {rest};\n"
        )
    };
    accepted(&over_items(
        "at: Pointer(Array(T, n)),\n\
         \x20   access: Access(at, contents(set_nth(items, i, value)))) -> (access)",
    ));
    wrong_length(&over_items(
        "at: Pointer(Array(T, .Successor(n))),\n\
         \x20   access: Access(at, contents(set_nth(items, i, value)))) -> (access)",
    ));
}

#[test]
fn a_range_of_an_array_is_a_take_of_a_drop() {
    // The content of the range of `count` cells from `from` (`lang.md`
    // 2.10): what is left after `from` holds `count` cells, by the order.
    accepted(&over_cells(
        "from: Natural, count: Natural, fits: from + count <= n, at: Pointer(Array(T, count)),\n\
         \x20   access: Access(at, take(count, drop(from, cells)))) -> (access)",
    ));
    wrong_length(&over_cells(
        "from: Natural, count: Natural, at: Pointer(Array(T, count)),\n\
         \x20   access: Access(at, take(count, drop(from, cells)))) -> (access)",
    ));
}

#[test]
fn an_array_mended_with_a_range_changed_keeps_its_length() {
    // `append(take(from, cells), append(r, drop(natural_sum(from, count), cells)))`
    // (`lang.md` 2.10): `from`, `count` and what is left make `n`.
    let mended = "append(take(from, cells), append(range, drop(from + count, cells)))";
    let binders = "from: Natural, count: Natural, range: List(Content(T)), \
                   other: length(range) == count";
    accepted(&over_cells(&format!(
        "{binders}, fits: from + count <= n,\n\
         \x20   at: Pointer(Array(T, n)), access: Access(at, {mended})) -> (access)"
    )));
    wrong_length(&over_cells(&format!(
        "{binders}, fits: from + count <= n,\n\
         \x20   at: Pointer(Array(T, n + count)), access: Access(at, {mended})) -> (access)"
    )));
}

#[test]
fn a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact() {
    let shuffled = |rest: &str| {
        format!(
            "public external shuffle: function (T: Type, items: List(T)) -> List(T);\n{}",
            over_cells(rest)
        )
    };
    wrong_length(&shuffled(
        "at: Pointer(Array(T, n)), access: Access(at, shuffle(cells))) -> (access)",
    ));
    accepted(&shuffled(
        "same: length(shuffle(cells)) == n, at: Pointer(Array(T, n)),\n\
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
    // The length of an `append` is read by the lemma `length_of_append_is_sum_of_lengths` of the
    // prelude (`lang.md` 2.10, 3.1). A prelude that proves that equation
    // under another name states no lemma the checker knows: nothing decides
    // the length of the list, and the program is refused.
    let text = over_cells(
        "m: Natural, more: List(Content(T)), other: length(more) == m,\n\
         \x20   at: Pointer(Array(T, n + m)), access: Access(at, append(cells, more))) -> (access)",
    );
    accepted(&text);
    let unnamed = PRELUDE.replace("public length_of_append_is_sum_of_lengths =", "public append_long =");
    assert_ne!(unnamed, PRELUDE);
    wrong_length_over(&unnamed, &text);
}

#[test]
fn a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers() {
    // `update_keeps_length` here says that an update is one longer than its list.
    // It is declared, so it is an assumption (`lang.md` 3): the length of an
    // `update` is read by the equation it states (2.10, 3.1), and the kernel
    // checks the proof the list carries against that statement.
    let start = PRELUDE.find("public update_keeps_length =").unwrap_or(0);
    let end = PRELUDE.find("public contents_keep_length =").unwrap_or(0);
    assert!(start < end);
    let other = format!(
        "{}public external update_keeps_length: function (T: Type, c: List(Content(T)), i: Natural,\n\
         \x20   value: Content(T)) -> length(update(c, i, value)) == .Successor(length(c));\n{}",
        &PRELUDE[..start],
        &PRELUDE[end..]
    );
    let text = over_cells(
        "i: Natural, at: Pointer(Array(T, n)),\n\
         \x20   access: Access(at, update(cells, i, .Uninitialized))) -> (access)",
    );
    accepted(&text);
    // By that equation the update is not as long as its list.
    wrong_length_over(&other, &text);
    // It is one longer, and the two checkers agree on it.
    let longer = over_cells(
        "i: Natural, at: Pointer(Array(T, .Successor(n))),\n\
         \x20   access: Access(at, update(cells, i, .Uninitialized))) -> (access)",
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
    // a field of a value of a type of class `ghost`: a function value held at
    // `ghost`, and a call through it is a term too.
    accepted(
        "public Algebra = ghost type (M: ghost Type) {\n\
         \x20   public Algebra(\n\
         \x20       join: function (a: M, b: M) -> M,\n\
         \x20       core: function (a: M) -> M,\n\
         \x20       core_left: function (a: M) -> join(core(a), a) == a,\n\
         \x20   ),\n\
         };\n\
         public external Own: function (M: ghost Type, algebra: Algebra(M), value: M) -> tracked Type;\n\
         public external cut: tracked function (M: ghost Type, algebra: Algebra(M), a: M, b: M,\n\
         \x20   own: Own(algebra, algebra.join(a, b)))\n\
         \x20   -> (left: Own(algebra, a), right: Own(algebra, b));\n\
         public copy = tracked function (M: ghost Type, algebra: Algebra(M), value: M,\n\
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
    // The type of a tracked function is of class `ghost`, so `change` is held at
    // `ghost` and its call only mentions it. The call counts its tokens: `held`
    // is used once there (rules 2 and 6 of `lang.md` 1.3).
    assert_eq!(
        kernel_says_over_the_library(
            "step = tracked function (S: tracked Type, change: tracked function (n: Natural) -> Unit) \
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
    // every `k`, and the part asked is `F(.Successor(k))`.
    assert_eq!(
        kernel_says_over_the_library(
            "g = function (F: function (n: Natural) -> Type, each: function (n: Natural) -> Splits(F(n)),\n\
             \x20   k: Natural) -> Splits((a: u64, x: F(.Successor(k)))) { _ };\n\
             h = function (F: function (n: Natural) -> tracked Type,\n\
             \x20   each: function (n: Natural) -> Objective(F(n)), k: Natural)\n\
             \x20   -> Objective((a: ghost u64, x: F(k))) { _ };\n\
             m = function (F: function (n: Natural) -> Type, each: function (n: Natural) -> NoMask(F(n)),\n\
             \x20   k: Natural) -> NoMask((a: u64, x: F(k))) { _ };\n",
        ),
        Vec::new(),
    );
}

#[test]
fn a_shell_splits() {
    // `lang.md` 3.7: a `Shell` has a part and holds no token.
    assert_eq!(
        kernel_says_over_the_library(
            "(Pointer, Shell) = std.memory;\n\
             (Host) = std.effects;\n\
             s = function (at: Pointer(u64), c: Content(u64)) -> Splits((a: u64, s: Shell(at, c))) { _ };\n",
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
            "(Pointer, Access, Frozen) = std.memory;\n\
             memory = std.memory;\n\
             pin = function (at: Pointer(u64), c: Content(u64), t: Access(at, c)) -> Frozen(at, c) {\n\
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
    // memory and `close_checker_heap` takes it back. The term of a `constant`
    // runs as code there, and its tokens are counted.
    assert_eq!(
        kernel_says_over_the_library(
            "memory = std.memory;\n\
             closes: u64 = constant {\n\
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
    // `.Initialized` of the `match` of the two contents, and the read solves the
    // value read with it. The `match` names `x` and `y` only, so it does
    // not mention the value read.
    assert_eq!(
        kernel_says_over_the_library(
            "(Pointer, Access) = std.memory;\n\
             pick = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
             \x20   left: Access(first, x, part = _), right: Access(second, y, part = _),\n\
             \x20   is_second: Decision(natural(x) < natural(y)))\n\
             \x20   -> (larger: Pointer(u64),\n\
             \x20       same: Equal(larger, match is_second { .Yes { second } .No { first } }),\n\
             \x20       left, right) {\n\
             \x20   match is_second {\n\
             \x20       .Yes { (larger = second, same = .Reflexivity) }\n\
             \x20       .No { (larger = first, same = .Reflexivity) }\n\
             \x20   }\n\
             };\n\
             use_it = function (a: Pointer(u64), b: Pointer(u64), x: ghost u64, y: ghost u64,\n\
             \x20   left: Access(a, x), right: Access(b, y), is_second: Decision(natural(x) < natural(y)))\n\
             \x20   -> (value: u64, left, right) {\n\
             \x20   (larger) = pick(first = a, second = b, is_second);\n\
             \x20   value = larger.dereference;\n\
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
            "(Pointer, Access) = std.memory;\n\
             four = function (at: Pointer(Array(u64, loop (k: Natural = 2, accessible: Natural = .Zero) {\n\
             \x20       match k { .Zero { accessible } .Successor(j) { self(k = j, accessible = .Successor(accessible)) } } })),\n\
             \x20   held: ghost Array(u64, 2), a: Access(at, held)) -> (a) { (a) };\n\
             five = function (n: u64) -> u64 {\n\
             \x20   zero: Array(u64, loop (k: Natural = 3, accessible: Natural = .Zero) {\n\
             \x20       match k { .Zero { accessible } .Successor(j) { self(k = j, accessible = .Successor(accessible)) } } }) = [0, 0, 0];\n\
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
    // `logical.lus`. With neither, the checker refuses it first (LUS4028).
    let text = "\
Keeps = ghost type (T: tracked Type) { public Keeps(plain: Objective(T)) };
known = function (T: tracked Type, x: ghost T, plain: Objective(T))
    -> { function (y: u64) -> T { x } } == { function (y: u64) -> T { x } } { .Reflexivity };
field = function (T: tracked Type, x: ghost T, keeps: Keeps(T))
    -> { function (y: u64) -> T { x } } == { function (y: u64) -> T { x } } { .Reflexivity };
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
(Pointer, Access, Part) = std.memory;
public external glue: function (T: linear Type, n: Natural, k: Natural, within: k <= n, front: ghost Array(T, k),
    back: ghost Array(T, sub(n, k)), at: Pointer(Array(T, n)), part: Part)
    -> (access: Access(at, append(front, back), part));
";
    assert_eq!(kernel_says_of_own(text, &["glue"]), Vec::new());
}

#[test]
fn a_hypothesis_a_decided_hole_holds_captures_nothing() {
    // `lang.md` 3, 2.5: the length of `append(contents(items), ...)` is
    // stated by the checker in front of the hole of `take_past_end_is_whole_list`, and the
    // hole holds it. A lambda in that statement is the checker's, over
    // `items`, which the goal mentions: no capture of the program.
    let text = "\
public fits = function (T: Type, items: List(T), count: u64, capacity: u64, bigger: u64,
                     length_ok: count == length(items), capacity_ok: count <= natural(capacity),
                     more: natural(capacity) < natural(bigger))
    -> (kept: take(bigger, append(contents(items), [.Uninitialized; sub(capacity, count)])) == append(contents(items), [.Uninitialized; sub(capacity, count)])) {
    (kept = take_past_end_is_whole_list(_, list = append(contents(items), [.Uninitialized; sub(capacity, count)]),
        n = bigger))
};
";
    assert_eq!(kernel_says_of_own(text, &["fits"]), Vec::new());
}

#[test]
fn a_depth_is_computed_wherever_it_stands_in_a_goal() {
    // `lang.md` 3.6: outside `NaturalLess(depth(P), level)`, `depth(P)` is `ghost` when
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
both = function (n: Natural) -> depth(Two) <= 9 { _ };
three = function (n: Natural) -> depth(Three) == 7 { _ };
single = function (n: Natural) -> depth(One) == 4 { _ };
none = function (n: Natural) -> depth(Unit) == 0 { _ };
sum = function (n: Natural) -> depth(Two) + depth(One) <= 13 { _ };
generic = function (T: tracked Type, deep: depth(T) < 5) -> depth(T) <= 4 { _ };
";
    let names = ["both", "three", "single", "none", "sum", "generic"];
    assert_eq!(kernel_says_of_own(text, &names), Vec::new());
}

#[test]
fn a_call_through_an_erased_function_read_off_a_record_is_a_term() {
    // `lang.md` 1.2, rule 6 of 1.3: `stays` gives a fact and takes nothing
    // used once, so it is an erased function, and a value of its type is
    // held at `ghost`. Such a value is closed, so a call through it is a term,
    // and stands in an erased field as it stands bound in front.
    let text = "\
Facts = type { Facts(n: u64, stays: function (k: u64) -> k == k) };
same_of = function (k: u64) -> k == k { .Reflexivity };
make = function (n: u64) -> Facts { .Facts(n, stays = same_of) };
uses = function (n: u64) -> (k: u64, same: n == n) {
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
(Pointer, Access) = std.memory;
public boxed = function (a: u64) -> u64 { c: u64 = a; p = c.pointer; p.dereference };
public twice = function (f: function (x: u64) -> u64, n: u64) -> u64 { f(x = f(x = n)) };
public id = function (v: u64) -> u64 { v };
public bound = function (a: u64) -> u64 { y = twice(f = boxed, n = a); y };
public nested = function (a: u64) -> u64 { id(v = twice(f = boxed, n = a)) };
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
        "public Twin = type (p: (a: Natural, b: Natural)) {\n\
         \x20   public Twin(x: Natural): Self((x, x)),\n\
         };\n\
         public same = function (m: Natural, n: Natural, t: Twin((m, n))) -> m == n {\n\
         \x20   match t { .Twin(x) { .Reflexivity } }\n\
         };\n",
    );
}

// ---- a loop -------------------------------------------------------------------------

#[test]
fn a_loop_that_is_no_action_stands_in_a_type_with_its_own_calls() {
    // `lang.md` 2.14, rule 6 of 1.3: the name of a loop is called in its
    // body only, so it is known, and the loop calls no action: the type of
    // `a ^ z` names the loop, and the call of its name there is a term.
    let text = "public f = function (a: u64) -> u64 {\n\
                \x20   z = loop (i: u64 = and(a, b = 1).result) { .Yes = i < 3 else { .No { i } }; self(i = i + 1) };\n\
                \x20   xor(a, b = z).result\n\
                };\n";
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

// ---- a constant -------------------------------------------------------------------

#[test]
fn a_constant_holds_the_address_of_a_cell_of_another_constant() {
    // `lang.md` 2.15: `index` at a closed index inside a constant gives
    // `at_cell(table.pointer, 1)`, a symbol and a constant offset, so the
    // `constant` computes to a value form and no call runs.
    let text = "memory = std.memory;\n\
                table: Array(u64, 4) = [1, 2, 3, 4];\n\
                x = constant { (cell = c) = memory.index(at = table.pointer, i = 1); c };\n\
                y = constant { memory.index(at = table.pointer, i = 2) };\n";
    assert_eq!(kernel_says_over_the_library(text), Vec::new());
}

#[test]
fn a_loop_bound_to_a_local_stands_in_the_type_of_a_comparison() {
    // `lang.md` 2.14, rule 6 of 1.3: the type of `sum == 3` names the loop
    // `sum` stands for, with the fuel the checker infers; the loop calls no
    // action, so it is a term there, its own calls too.
    let text = "public count_to = function (count: u64) -> u64 {\n\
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
    // at `ghost`, so the call through `g` there is a term.
    let text = "public external decide: function (\n\
                \x20   test: function (g: function (y: u64) -> Decision(y == 0), v: u64) -> u64,\n\
                \x20   v: u64,\n\
                ) -> Decision(v == 0);\n\
                public use_it = function (n: u64) -> u64 {\n\
                \x20   d = decide(test = function (g: function (y: u64) -> Decision(y == 0), v: u64) -> u64 {\n\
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
