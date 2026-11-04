//! A list given where an erased `Array(T, n)` is expected owes its length
//! (`lang.md` 2.10): the checker decides `Eq(length(list), n)` by 3.1 and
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
pub Unit = free type { pub Unit };
pub Empty = type { };
pub Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
pub absurd = function (T: Type, e: Empty) -> T { match e { } };
pub Eq = prop type (T: Type, left: T, right: T) {
    pub Refl: Self(left, left),
};
pub Option = type (T: Type) {
    pub None,
    pub Some(value: T),
};
pub Dec = free type (P: ghost Type) {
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
pub List = ghost type (T: Type) {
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
    from: ghost T,
    to: ghost T,
    Family: function (x: T) -> Type,
    value: Family(from),
    eq: Eq(from, to),
) -> Family(to) {
    match eq {
        .Refl { value }
    }
};
pub cong = function (A: Type, B: Type, f: ghost function (x: A) -> B, a: A, b: A, eq: Eq(a, b))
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
eq_succ = ghost function (a: Nat, b: Nat, known: Dec(Eq(a, b))) -> Dec(Eq(Nat.Succ(a), Nat.Succ(b))) {
    match known {
        .Yes(proof = same) { .Yes }
        .No(refutation = differ) { .No(refutation = function (same) { absurd() }) }
    }
};
pub eq_nat = ghost function (a: Nat, b: Nat) -> Dec(Eq(a, b)) {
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
pub nth = ghost function (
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
pub Content = ghost type (T: Type) {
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
pub Trivial = ghost type { pub Trivial };
pub Filled = function (T: Type, value: T) -> ghost Type { Trivial };
pub Full = ghost type (T: Type, content: Content(T)) {
    pub Full(value: T, filled: Filled(value)): Self(.Init(value)),
};
pub extern Array: function (T: linear Type, n: Nat) -> linear Type;
";

/// The machine, as far as the programs go: the integer types as
/// `machine.lus` declares them, and the number of a `u64`.
const MACHINE: &str = "\
pub Sign = ghost type { pub Unsigned, pub Signed };
pub Width = ghost type { pub W8, pub W16, pub W32, pub W64 };
pub extern Integer: function (sign: Sign, width: Width) -> free Type;
pub u64 = Integer(.Unsigned, .W64);
pub extern nat: function (width: Width, x: Integer(.Unsigned, width)) -> Nat;
";

/// `memory.lus`, as far as the programs go.
const MEMORY: &str = "\
pub extern Ref: function (T: Type) -> free Type;
pub Above = ghost type {
    Last(n: Nat),
    More(n: Nat, rest: Self),
};
pub Part = ghost type {
    Whole(n: Nat),
    Frac(whole: Nat, rest: Above),
};
pub extern Access: function (T: Type, at: Ref(T), content: Content(T), part: Part = 1)
    -> tracked Type;
pub extern Shell: function (T: Type, at: Ref(T), content: Content(T), part: Part = 1)
    -> tracked Type;
pub extern read: function (
    T: free Type,
    at: Ref(T),
    content: Content(T),
    part: Part,
    full: Full(content),
    access: Access(at, content, part),
) -> (got: T, same: Eq(.Init(got), content), access);
pub extern move_out: function (
    T: linear Type,
    at: Ref(T),
    content: Content(T),
    full: Full(content),
    access: Access(at, content),
) -> (got: T, same: Eq(.Init(got), content), access: Access(at, .Uninit));
pub extern write: function (T: linear Type, at: Ref(T), access: Access(at, .Uninit), value: T)
    -> (access: Access(at, value));
pub extern forget: tracked function (
    T: free Type,
    at: Ref(T),
    content: Content(T),
    access: Access(at, content),
) -> (access: Access(at, .Uninit));
pub extern Region: ghost Type;
pub extern heap: Region;
pub extern Heap: tracked Type;
pub extern allocate: function (T: linear Type, state: Heap)
    -> (state, made: Option((at: Ref(T), access: Access(at, .Uninit))));
pub extern deallocate: function (T: linear Type, state: Heap, at: Ref(T), access: Access(at, .Uninit))
    -> (state);
pub Allocator = free type (id: Region) {
    pub Allocator(
        State: tracked Type,
        allocate: function (T: linear Type, state: State)
            -> (state, made: Option((at: Ref(T), access: Access(at, .Uninit)))),
        deallocate: function (T: linear Type, state: State, at: Ref(T), access: Access(at, .Uninit))
            -> (state),
    ),
};
pub malloc: Allocator(heap) = .Allocator(allocate, deallocate);
";

/// A module of types with parameters to leave out, and of keepers: a trait
/// whose operation takes a token, with two instances.
const SHELF: &str = "\
(Region, heap) = std.memory;
pub Keeper = free type (id: Region) {
    pub Keeper(State: tracked Type, touch: function (state: State, x: u64) -> (state, got: u64)),
};
pub extern Plain: tracked Type;
pub extern plain_touch: function (state: Plain, x: u64) -> (state, got: u64);
pub plain: Keeper(heap) = .Keeper(touch = plain_touch);
pub extern other: Region;
pub extern Odd: tracked Type;
pub extern odd_touch: function (state: Odd, x: u64) -> (state, got: u64);
pub odd: Keeper(other) = .Keeper(touch = odd_touch);
pub Rack = type (T: free Type, items: List(T), id: Region, K: Keeper(id) = plain) {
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
/// `.Succ(n)` cells: one more than the list it is given holds.
fn one_more(store: &mut TermStore, signature: &mut Signature, find: Find) {
    let arrays = nodes_of_f(store, signature, find, |_, node| {
        matches!(node, Term::Array(..))
    });
    assert!(!arrays.is_empty(), "`f` names an array");
    let succ = signature
        .builtins()
        .ctor(Known::PreludeNatCtorSucc)
        .expect("the prelude has `Nat`");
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

/// Each array type `Array(T, .Succ(n))` in the type and the body of `f`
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
            panic!("the length is a `.Succ`");
        };
        let [less] = store.terms(args) else {
            panic!("`.Succ` takes one argument");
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

/// The level of `whole: Eq(length(cells), n)` among the binders of `f`.
const WHOLE: u32 = 3;

/// A declared function over `T`, `n` and a list `cells` of `n` contents of
/// `T`, with `rest` for its other binders and its result.
fn over_cells(rest: &str) -> String {
    format!(
        "pub extern f: function (T: linear Type, n: Nat, cells: List(Content(T)),\n\
         \x20   whole: Eq(length(cells), n), {rest};\n"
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
    // of `Eq(length(.Nil), n)`. `zero` proves `Eq(n, 0)`, the same fact
    // with its sides swapped, and it is no proof of that length. Bare,
    // `.Nil` is `0` long by computation, and `zero` decides it `n`.
    let text = "\
pub extern array_len: function (T: linear Type, n: Nat, a: ghost Array(T, n)) -> Eq(length(a), n);
pub f = function (T: linear Type, n: Nat, zero: Eq(n, 0)) -> Eq(0, n) {
    array_len(.Nil, T = T, n = n)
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
    // `lang.md` 2.10: `length` computes through `.Cons`, so the bare list is
    // `.Succ(.Succ(length(cells)))` long, and `whole` decides it.
    let text = format!(
        "pub two_more = function (T: Type, rest: List(Content(T))) -> List(Content(T)) {{\n\
         \x20   .Cons(.Uninit, .Cons(.Uninit, rest))\n\
         }};\n{}",
        over_cells(
            "at: Ref(Array(T, .Succ(.Succ(n)))), access: Access(at, two_more(cells))) -> (access)"
        )
    );
    owes_its_length(&text, Bare::Kept);
}

#[test]
fn an_append_is_as_long_as_its_two_lists() {
    // `lang.md` 2.10: the sum of the two lengths, by `length_append`.
    owes_its_length(
        &over_cells(
            "m: Nat, more: List(Content(T)), other: Eq(length(more), m),\n\
             \x20   at: Ref(Array(T, add(m, n))), access: Access(at, append(cells, more))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_repeat_is_as_long_as_its_count() {
    // `lang.md` 2.10: `[e; k]` is `k` long, by `length_replicate`.
    owes_its_length(
        &over_cells(
            "k: Nat, at: Ref(Array(T, add(n, k))),\n\
             \x20   access: Access(at, append(cells, [.Uninit; k]))) -> (access)",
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
            "k: Nat, fits: Le(k, n), at: Ref(Array(T, k)),\n\
             \x20   access: Access(at, take(k, cells))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_drop_is_as_long_as_what_is_left_and_truncates() {
    // `lang.md` 2.10: `drop(k, c)` is `sub(length(c), k)` long, and with
    // `k` at most `n`, what is left and `k` make `n`.
    owes_its_length(
        &over_cells(
            "k: Nat, at: Ref(Array(T, sub(n, k))),\n\
             \x20   access: Access(at, drop(k, cells))) -> (access)",
        ),
        Bare::Refused,
    );
    owes_its_length(
        &over_cells(
            "k: Nat, r: Nat, fits: Le(k, n), sum: Eq(add(r, k), n), at: Ref(Array(T, r)),\n\
             \x20   access: Access(at, drop(k, cells))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn an_update_is_as_long_as_the_list_it_changes() {
    // `lang.md` 2.10: by `length_update`.
    owes_its_length(
        &over_cells(
            "i: Nat, at: Ref(Array(T, n)),\n\
             \x20   access: Access(at, update(cells, i, .Uninit))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list() {
    // `lang.md` 2.10: by `length_contents`, and `set_nth` keeps the length.
    // `whole` states the length of `items` here.
    owes_its_length(
        "pub extern f: function (T: linear Type, n: Nat, items: List(T),\n\
         \x20   whole: Eq(length(items), n), i: Nat, value: T, at: Ref(Array(T, n)),\n\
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
            "from: Nat, count: Nat, fits: Le(add(from, count), n), at: Ref(Array(T, count)),\n\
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
            "from: Nat, count: Nat, range: List(Content(T)), other: Eq(length(range), count),\n\
             \x20   fits: Le(add(from, count), n), at: Ref(Array(T, n)),\n\
             \x20   access: Access(at, append(take(from, cells), append(range, \
             drop(add(from, count), cells))))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact() {
    // `lang.md` 2.10: `shuffle(cells)` is an atom, and `same` states its
    // length. Bare, the list is as long as that fact says.
    let text = format!(
        "pub extern shuffle: function (T: Type, items: List(T)) -> List(T);\n{}",
        over_cells(
            "same: Eq(length(shuffle(cells)), n), at: Ref(Array(T, n)),\n\
             \x20   access: Access(at, shuffle(cells))) -> (access)"
        )
    );
    owes_its_length(&text, Bare::Kept);
}

#[test]
fn a_length_is_read_by_an_equation_only_by_the_checker() {
    // `lang.md` 2.10, 3.1: the checker reads the length of an `append` by
    // `length_append` and keeps the proof with the list. Who checks it
    // reads no length off a list: given bare, the list is refused, though
    // the prelude states that equation.
    owes_its_length(
        &over_cells(
            "m: Nat, more: List(Content(T)), other: Eq(length(more), m),\n\
             \x20   at: Ref(Array(T, add(n, m))), access: Access(at, append(cells, more))) -> (access)",
        ),
        Bare::Refused,
    );
}

#[test]
fn a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers() {
    // `length_update` here says that an update is one longer than its list.
    // It is declared, so it is an assumption (`lang.md` 3): the kernel
    // checks the proof the list carries against that statement (2.10), and
    // not against the body of `update`.
    let start = PRELUDE.find("pub length_update =").unwrap_or(0);
    let end = PRELUDE.find("pub length_contents =").unwrap_or(0);
    assert!(start < end);
    let other = format!(
        "{}pub extern length_update: function (T: Type, c: List(Content(T)), i: Nat,\n\
         \x20   value: Content(T)) -> Eq(length(update(c, i, value)), .Succ(length(c)));\n{}",
        &PRELUDE[..start],
        &PRELUDE[end..]
    );
    let longer = over_cells(
        "i: Nat, at: Ref(Array(T, .Succ(n))),\n\
         \x20   access: Access(at, update(cells, i, .Uninit))) -> (access)",
    );
    owes_its_length_over(&other, &longer, Bare::Refused);
    // By that equation the update is not as long as its list.
    assert_eq!(
        kernel_says_over(&other, &longer, &one_less),
        vec![("f".to_string(), Why::Mismatch)]
    );
}
