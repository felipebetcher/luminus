//! A list given where an erased `Array(T, n)` is expected owes its length
//! (`lang.md` 2.10): the checker decides `Equal(length(list), n)` by 3.1 and
//! keeps the proof with the list, and the kernel reads no length off a list.
//! It checks the proof the list carries, and the pair is typed as the array
//! of the length that proof states. A list given bare is of length `n` only
//! when its length converts with `n` or a fact in scope states it.
//!
//! The checker refuses a list of another length first, so each refusal here
//! is a program it accepts, elaborated over a small library, with one change
//! made to its terms as a checker that was wrong would give them: the array
//! asks another length, the list carries the proof of the length of another
//! list, or it carries no proof. The kernel alone refuses `f`.

use lus_core::ids::{GlobalId, Ix, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{Form, Term};
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

/// The global of the program with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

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

/// What the kernel refuses of `main.lus` holding `text` over the library
/// whose prelude is `prelude`, once `change` has rewritten its terms: each
/// definition by its name, with the reason. The elaborator and the passes
/// over the core accept the program as it is written.
fn kernel_says_over(prelude: &str, text: &str, change: Change) -> Vec<(String, Why)> {
    let main = format!("{NAMES}{text}");
    let map = MemoryFiles::with(&[
        ("lib/prelude.lus", prelude),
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
        let mut said = session.diagnostics().to_vec();
        said.extend(run.diagnostics().iter().cloned());
        said.extend(lus_elab::passes::run(&mut run));
        let said: Vec<String> = said
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(said.is_empty(), "{}", said.join("\n"));
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        let name_of = |id: GlobalId| {
            cx.signature()
                .global(id)
                .map_or_else(String::new, |decl| ctx.text_of(decl.name))
        };
        let find = |wanted: &str| {
            globals
                .iter()
                .copied()
                .find(|id| name_of(*id) == wanted)
                .unwrap_or_else(|| panic!("no `{wanted}` in the program"))
        };
        let mut store = cx.store().clone();
        let mut signature = cx.signature().clone();
        change(&mut store, &mut signature, &find);
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
        let some_value = |name| ctx.text_of(name) == "self";
        let answer = lus_kernel::check_program(
            &store,
            &signature,
            run.check_info(),
            &globals,
            &some_value,
            &[],
        );
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .map(|refusal| (name_of(refusal.global), refusal.why))
            .collect()
    })
}

/// [`kernel_says_over`] the prelude.
fn kernel_says(text: &str, change: Change) -> Vec<(String, Why)> {
    kernel_says_over(PRELUDE, text, change)
}

/// The nodes of the type and of the body of `f` that `wanted` picks, each
/// with the number of binders it stands under.
fn nodes_of_f(
    store: &TermStore,
    signature: &Signature,
    find: Find,
    wanted: fn(&TermStore, Term) -> bool,
) -> Vec<(TermId, u32)> {
    let decl = signature.global(find("f")).expect("`f` is declared");
    let mut found = Vec::new();
    let mut walk = vec![(decl.ty, 0u32)];
    walk.extend(decl.body.map(|body| (body, 0)));
    while let Some((term, depth)) = walk.pop() {
        let Some(node) = store.term(term) else {
            continue;
        };
        if wanted(store, node) {
            found.push((term, depth));
        }
        let children = lus_core::children::children(store, signature, node).unwrap_or_default();
        walk.extend(
            children
                .into_iter()
                .map(|child| (child.term, depth + child.binders)),
        );
    }
    found
}

/// The form of a list given for an array with the proof of its length.
fn sized(store: &TermStore, node: Term) -> Option<(TermId, TermId)> {
    match node {
        Term::Form(id) => match store.form(id)? {
            Form::Sized(list, proof) => Some((list, proof)),
            _ => None,
        },
        _ => None,
    }
}

/// Each array type `Array(T, n)` in the type and the body of `f` asks
/// `.Successor(n)` cells: one more than the list it is given holds.
fn one_more(store: &mut TermStore, signature: &mut Signature, find: Find) {
    let arrays = nodes_of_f(store, signature, find, |_, node| {
        matches!(node, Term::Array(..))
    });
    assert!(!arrays.is_empty(), "`f` names an array");
    let succ = signature
        .builtins()
        .ctor(Known::PreludeNatCtorSucc)
        .expect("the prelude has `Natural`");
    for (array, _) in arrays {
        let Some(Term::Array(elem, length)) = store.term(array) else {
            unreachable!("an array");
        };
        let head = store.add(Term::Ctor(succ), Origin::CHECKER);
        let args = store.add_terms(&[length]);
        let more = store.add(Term::App(head, args), Origin::CHECKER);
        assert!(store.overwrite_shared(array, Term::Array(elem, more), Origin::CHECKER));
    }
}

/// Each array type `Array(T, .Successor(n))` in the type and the body of `f`
/// asks `n` cells.
fn one_less(store: &mut TermStore, signature: &mut Signature, find: Find) {
    let arrays = nodes_of_f(store, signature, find, |_, node| {
        matches!(node, Term::Array(..))
    });
    assert!(!arrays.is_empty(), "`f` names an array");
    // Two places that hold an equal array the checker made hold one node,
    // which is made one less once.
    let mut done: Vec<TermId> = Vec::new();
    for (array, _) in arrays {
        if done.contains(&array) {
            continue;
        }
        done.push(array);
        let Some(Term::Array(elem, length)) = store.term(array) else {
            unreachable!("an array");
        };
        let Some(Term::App(_, args)) = store.term(length) else {
            panic!("the length is a `.Successor`");
        };
        let [less] = store.terms(args) else {
            panic!("`.Successor` takes one argument");
        };
        let less = *less;
        assert!(store.overwrite_shared(array, Term::Array(elem, less), Origin::CHECKER));
    }
}

/// Each list `f` gives for an array carries the binder of `f` at `level`
/// for the proof of its length, in place of the proof the checker decided.
fn proof_swapped(store: &mut TermStore, signature: &Signature, find: Find, level: u32) {
    let given = nodes_of_f(store, signature, find, |store, node| {
        sized(store, node).is_some()
    });
    assert!(!given.is_empty(), "`f` gives a list for an array");
    for (term, depth) in given {
        let Some((list, _)) = store.term(term).and_then(|node| sized(store, node)) else {
            unreachable!("a list with its proof");
        };
        let other = store.add(Term::Var(Ix(depth - 1 - level)), Origin::CHECKER);
        let form = store.add_form(Form::Sized(list, other));
        assert!(store.overwrite_shared(term, Term::Form(form), Origin::CHECKER));
    }
}

/// Each list `f` gives for an array is given bare, with no proof of its
/// length.
fn given_bare(store: &mut TermStore, signature: &Signature, find: Find) {
    let given = nodes_of_f(store, signature, find, |store, node| {
        sized(store, node).is_some()
    });
    assert!(!given.is_empty(), "`f` gives a list for an array");
    for (term, _) in given {
        let Some((list, _)) = store.term(term).and_then(|node| sized(store, node)) else {
            unreachable!("a list with its proof");
        };
        let node = store.term(list).expect("the list");
        assert!(store.overwrite_shared(term, node, Origin::CHECKER));
    }
}

/// The level of `whole: length(cells) == n` among the binders of `f`.
const WHOLE: u32 = 3;

/// A declared function over `T`, `n` and a list `cells` of `n` contents of
/// `T`, with `rest` for its other binders and its result.
fn over_cells(rest: &str) -> String {
    format!(
        "public external f: function (T: linear Type, n: Natural, cells: List(Content(T)),\n\
         \x20   whole: length(cells) == n, {rest};\n"
    )
}

/// What the kernel says of the list given bare, with no proof of its length.
#[derive(Clone, Copy)]
enum Bare {
    /// The length converts with the one asked, or a fact in scope states
    /// it: the bare list is the array.
    Kept,
    /// The length is read by an equation of the prelude: the kernel reads
    /// no length off a list, so the bare list is no value of the array.
    Refused,
}

/// The kernel accepts the program over `prelude` as the checker wrote it.
/// It refuses `f` once the array asks one cell more than the list holds,
/// and once the list carries `whole`, the proof of the length of `cells`,
/// another list. Given bare, the list is as `bare` says.
#[track_caller]
fn owes_its_length_over(prelude: &str, text: &str, bare: Bare) {
    assert_eq!(kernel_says_over(prelude, text, &|_, _, _| {}), Vec::new());
    let refused = vec![("f".to_string(), Why::Mismatch)];
    assert_eq!(kernel_says_over(prelude, text, &one_more), refused);
    let swapped = kernel_says_over(prelude, text, &|store, signature, find| {
        proof_swapped(store, signature, find, WHOLE);
    });
    assert_eq!(swapped, refused);
    let given = kernel_says_over(prelude, text, &|store, signature, find| {
        given_bare(store, signature, find);
    });
    match bare {
        Bare::Kept => assert_eq!(given, Vec::new()),
        Bare::Refused => assert_eq!(given, refused),
    }
}

/// [`owes_its_length_over`] the prelude.
#[track_caller]
fn owes_its_length(text: &str, bare: Bare) {
    owes_its_length_over(PRELUDE, text, bare);
}

#[test]
fn an_empty_list_carries_the_proof_of_its_own_length_and_of_no_other_equation() {
    // `lang.md` 2.10: `.Nil` given for `a: ghost Array(T, n)` carries a proof
    // of `Equal(length(.Nil), n)`. `zero` proves `Equal(n, 0)`, the same fact
    // with its sides swapped, and it is no proof of that length. Bare,
    // `.Nil` is `0` long by computation, and `zero` decides it `n`.
    let text = "\
public external array_length: function (T: linear Type, n: Natural, a: ghost Array(T, n)) -> length(a) == n;
public f = function (T: linear Type, n: Natural, zero: n == 0) -> 0 == n {
    array_length(.Nil, T = T, n = n)
};
";
    assert_eq!(kernel_says(text, &|_, _, _| {}), Vec::new());
    let swapped = kernel_says(text, &|store, signature, find| {
        proof_swapped(store, signature, find, 2);
    });
    assert_eq!(swapped, vec![("f".to_string(), Why::Mismatch)]);
    let given = kernel_says(text, &|store, signature, find| {
        given_bare(store, signature, find);
    });
    assert_eq!(given, Vec::new());
}

#[test]
fn a_list_written_out_onto_a_list_is_one_longer_for_each_item() {
    // `lang.md` 2.10: `length` computes through `.Prepend`, so the bare list is
    // `.Successor(.Successor(length(cells)))` long, and `whole` decides it.
    let text = format!(
        "public two_more = function (T: Type, rest: List(Content(T))) -> List(Content(T)) {{\n\
         \x20   .Prepend(.Uninitialized, .Prepend(.Uninitialized, rest))\n\
         }};\n{}",
        over_cells(
            "at: Pointer(Array(T, .Successor(.Successor(n)))), access: Access(at, two_more(cells))) -> (access)"
        )
    );
    owes_its_length(&text, Bare::Kept);
}

#[test]
fn an_append_is_as_long_as_its_two_lists() {
    // `lang.md` 2.10: the sum of the two lengths, by `length_of_append_is_sum_of_lengths`.
    owes_its_length(
        &over_cells(
            "m: Natural, more: List(Content(T)), other: length(more) == m,\n\
             \x20   at: Pointer(Array(T, m + n)), access: Access(at, append(cells, more))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_repeat_is_as_long_as_its_count() {
    // `lang.md` 2.10: `[e; k]` is `k` long, by `length_of_replicate_is_count`.
    owes_its_length(
        &over_cells(
            "k: Natural, at: Pointer(Array(T, n + k)),\n\
             \x20   access: Access(at, append(cells, [.Uninitialized; k]))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_take_that_fits_is_as_long_as_its_count() {
    // `lang.md` 2.10: a `take` whose count is at most the length it takes
    // from is as long as its count.
    owes_its_length(
        &over_cells(
            "k: Natural, fits: k <= n, at: Pointer(Array(T, k)),\n\
             \x20   access: Access(at, take(k, cells))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_drop_is_as_long_as_what_is_left_and_truncates() {
    // `lang.md` 2.10: `drop(k, c)` is `truncated_difference(length(c), k)` long, and with
    // `k` at most `n`, what is left and `k` make `n`.
    owes_its_length(
        &over_cells(
            "k: Natural, at: Pointer(Array(T, sub(n, k))),\n\
             \x20   access: Access(at, drop(k, cells))) -> (access)",
        ),
        Bare::Refused,
    );
    owes_its_length(
        &over_cells(
            "k: Natural, r: Natural, fits: k <= n, sum: r + k == n, at: Pointer(Array(T, r)),\n\
             \x20   access: Access(at, drop(k, cells))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn an_update_is_as_long_as_the_list_it_changes() {
    // `lang.md` 2.10: by `update_keeps_length`.
    owes_its_length(
        &over_cells(
            "i: Natural, at: Pointer(Array(T, n)),\n\
             \x20   access: Access(at, update(cells, i, .Uninitialized))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list() {
    // `lang.md` 2.10: by `contents_keep_length`, and `set_nth` keeps the length.
    // `whole` states the length of `items` here.
    owes_its_length(
        "public external f: function (T: linear Type, n: Natural, items: List(T),\n\
         \x20   whole: length(items) == n, i: Natural, value: T, at: Pointer(Array(T, n)),\n\
         \x20   access: Access(at, contents(set_nth(items, i, value)))) -> (access);\n",
        Bare::Refused,
    );
}

#[test]
fn a_range_of_an_array_is_a_take_of_a_drop() {
    // `lang.md` 2.10: what is left after `from` holds `count` cells, by the
    // order.
    owes_its_length(
        &over_cells(
            "from: Natural, count: Natural, fits: from + count <= n, at: Pointer(Array(T, count)),\n\
             \x20   access: Access(at, take(count, drop(from, cells)))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn an_array_mended_with_a_range_changed_keeps_its_length() {
    // `lang.md` 2.10: `from`, `count` and what is left make `n`.
    owes_its_length(
        &over_cells(
            "from: Natural, count: Natural, range: List(Content(T)), other: length(range) == count,\n\
             \x20   fits: from + count <= n, at: Pointer(Array(T, n)),\n\
             \x20   access: Access(at, append(take(from, cells), append(range, \
             drop(from + count, cells))))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact() {
    // `lang.md` 2.10: `shuffle(cells)` is an atom, and `same` states its
    // length. Bare, the list is as long as that fact says.
    let text = format!(
        "public external shuffle: function (T: Type, items: List(T)) -> List(T);\n{}",
        over_cells(
            "same: length(shuffle(cells)) == n, at: Pointer(Array(T, n)),\n\
             \x20   access: Access(at, shuffle(cells))) -> (access)"
        )
    );
    owes_its_length(&text, Bare::Kept);
}

#[test]
fn a_length_is_read_by_an_equation_only_by_the_checker() {
    // `lang.md` 2.10, 3.1: the checker reads the length of an `append` by
    // `length_of_append_is_sum_of_lengths` and keeps the proof with the list. Who checks it
    // reads no length off a list: given bare, the list is refused, though
    // the prelude states that equation.
    owes_its_length(
        &over_cells(
            "m: Natural, more: List(Content(T)), other: length(more) == m,\n\
             \x20   at: Pointer(Array(T, n + m)), access: Access(at, append(cells, more))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers() {
    // `update_keeps_length` here says that an update is one longer than its list.
    // It is declared, so it is an assumption (`lang.md` 3): the kernel
    // checks the proof the list carries against that statement (2.10), and
    // not against the body of `update`.
    let start = PRELUDE.find("public update_keeps_length =").unwrap_or(0);
    let end = PRELUDE.find("public contents_keep_length =").unwrap_or(0);
    assert!(start < end);
    let other = format!(
        "{}public external update_keeps_length: function (T: Type, c: List(Content(T)), i: Natural,\n\
         \x20   value: Content(T)) -> length(update(c, i, value)) == .Successor(length(c));\n{}",
        &PRELUDE[..start],
        &PRELUDE[end..]
    );
    let longer = over_cells(
        "i: Natural, at: Pointer(Array(T, .Successor(n))),\n\
         \x20   access: Access(at, update(cells, i, .Uninitialized))) -> (access)",
    );
    owes_its_length_over(&other, &longer, Bare::Refused);
    // By that equation the update is not as long as its list.
    assert_eq!(
        kernel_says_over(&other, &longer, &one_less),
        vec![("f".to_string(), Why::Mismatch)]
    );
}
