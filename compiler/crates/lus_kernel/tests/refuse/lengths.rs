//! A list given where an erased `Array(T, n)` is expected owes its length
//! (`lang.md` 2.10): the kernel reads the length of the list, through the
//! list functions of the prelude by the equations the library declares of
//! them, and decides it equal to `n` by conversion and the arithmetic of 3.1.
//!
//! Each case is one program, built with the length the array asks and with
//! another:
//!
//! ```text
//! extern hold: function (n: 0 Nat, a: 0 Array(u64, n)) -> Unit;
//! f = function (<binders>) -> Unit { hold(<length>, <list>) };
//! ```
//!
//! The list functions and their equations are declared with no body: the
//! kernel reads an equation where a declaration states it.

use lus_core::ids::{CtorId, GlobalId, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{PiClass, Written};
use lus_kernel::Why;

use crate::cells::Mem;
use crate::fixture::Case;

/// A term under the binders of a function, each named by its level.
#[derive(Clone, Debug)]
enum X {
    /// The binder at that level.
    V(u32),
    /// `u64`, the type of what a cell holds.
    Word,
    /// `Nat`.
    Nat,
    /// `Type`.
    Sort,
    /// `Content(T)`.
    Content(Box<X>),
    /// `List(T)`.
    List(Box<X>),
    /// `.Uninit`, the content of a cell of `u64`.
    Uninit,
    /// `[.Uninit; count]`.
    Repeat(Box<X>),
    /// `.Cons(.Uninit, tail)`, over `Content(u64)`.
    Cons(Box<X>),
    /// `.Succ(n)`.
    Succ(Box<X>),
    /// `Eq(Nat, left, right)`.
    Eq(Box<X>, Box<X>),
    /// `Le(left, right)`.
    Le(Box<X>, Box<X>),
    /// A call of a declaration.
    Call(GlobalId, Vec<X>),
    /// A tuple type, each field erased and its type read under the binders
    /// around it and the fields before it.
    Tuple(Vec<X>),
    /// A type former applied to its parameters.
    Type(TypeConId, Vec<X>),
    /// The field of that number of a record.
    Field(Box<X>, u32),
}

fn v(level: u32) -> X {
    X::V(level)
}

/// `Content(u64)`, the type of the items of the lists of a case.
fn cell() -> X {
    X::Content(Box::new(X::Word))
}

fn list(of: X) -> X {
    X::List(Box::new(of))
}

fn succ(of: X) -> X {
    X::Succ(Box::new(of))
}

fn eq(left: X, right: X) -> X {
    X::Eq(Box::new(left), Box::new(right))
}

fn le(left: X, right: X) -> X {
    X::Le(Box::new(left), Box::new(right))
}

/// What the library states of the length of a list function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stated {
    /// The equation of the prelude.
    Right,
    /// Another equation, under the name of that one.
    Other,
    /// Nothing.
    Nothing,
}

/// Which equations the library of a case declares, beside the ones every
/// case has.
#[derive(Clone, Copy, Debug)]
struct Library {
    append: Stated,
    update: Stated,
    take: Stated,
    take_any: Stated,
}

impl Library {
    /// The prelude as the kernel is told it where the signature names no
    /// `length_take_any`.
    fn usual() -> Library {
        Library {
            append: Stated::Right,
            update: Stated::Right,
            take: Stated::Right,
            take_any: Stated::Nothing,
        }
    }

    /// The prelude, with `length_take_any` told to the kernel.
    fn with_take_any() -> Library {
        Library {
            take_any: Stated::Right,
            ..Library::usual()
        }
    }
}

/// The fixture with `length`, the list functions of the prelude, `add` and
/// `sub`, and the equations of the lengths.
struct Lists {
    m: Mem,
    cons: CtorId,
    length: GlobalId,
    add: GlobalId,
    sub: GlobalId,
    append: GlobalId,
    take: GlobalId,
    drop: GlobalId,
    update: GlobalId,
    set_nth: GlobalId,
    contents: GlobalId,
    replicate: GlobalId,
    hold: GlobalId,
}

impl Lists {
    fn new(library: Library) -> Lists {
        let m = Mem::new();
        let builtins = *m.fx.b.signature.builtins();
        let (Some(cons), Some(replicate)) = (builtins.cons, builtins.replicate) else {
            panic!("the fixture has List and replicate");
        };
        let none = GlobalId::new(0);
        let mut l = Lists {
            m,
            cons,
            replicate,
            length: none,
            add: none,
            sub: none,
            append: none,
            take: none,
            drop: none,
            update: none,
            set_nth: none,
            contents: none,
            hold: none,
        };
        let items = || list(v(0));
        let cells = || list(X::Content(Box::new(v(0))));
        l.length = l.declare("length", &[X::Sort, items()], X::Nat, true);
        l.add = l.declare("add", &[X::Nat, X::Nat], X::Nat, true);
        l.sub = l.declare("sub", &[X::Nat, X::Nat], X::Nat, true);
        l.append = l.declare("append", &[X::Sort, items(), items()], items(), true);
        l.take = l.declare("take", &[X::Sort, X::Nat, items()], items(), true);
        l.drop = l.declare("drop", &[X::Sort, X::Nat, items()], items(), true);
        l.update = l.declare(
            "update",
            &[X::Sort, cells(), X::Nat, X::Content(Box::new(v(0)))],
            cells(),
            true,
        );
        l.set_nth = l.declare("set_nth", &[X::Sort, items(), X::Nat, v(0)], items(), true);
        l.contents = l.declare("contents", &[X::Sort, items()], cells(), true);
        {
            let builtins = l.m.fx.b.signature.builtins_mut();
            builtins.length = Some(l.length);
            builtins.add = Some(l.add);
            builtins.sub = Some(l.sub);
            builtins.append = Some(l.append);
            builtins.take = Some(l.take);
            builtins.drop = Some(l.drop);
            builtins.update = Some(l.update);
            builtins.set_nth = Some(l.set_nth);
            builtins.contents = Some(l.contents);
        }
        l.laws(library);
        // hold: function (n: 0 Nat, a: 0 Array(u64, n)) -> Unit
        let nat = l.m.nat();
        let n = l.m.fx.erased("n", nat);
        let word = l.m.word();
        let len = l.m.fx.var(0);
        let array = l.m.fx.b.array(word, len);
        let a = l.m.fx.erased("a", array);
        let unit = l.m.unit();
        let hold_ty = l.m.fx.b.pi(&[n, a], unit);
        l.hold =
            l.m.fx
                .declare("hold", hold_ty, None, GlobalKind::Extern, false);
        l
    }

    /// `length(T, items)`.
    fn len(&self, of: X, items: X) -> X {
        X::Call(self.length, vec![of, items])
    }

    /// The equations, each over `T` at level 0 and its other binders after
    /// it.
    fn laws(&mut self, library: Library) {
        let t = || v(0);
        let items = || list(v(0));
        let cells = || list(X::Content(Box::new(v(0))));
        let call = |id: GlobalId, args: Vec<X>| X::Call(id, args);

        // length(replicate(count, item)) = count
        let made = call(self.replicate, vec![t(), v(1), v(2)]);
        let law = self.declare(
            "length_replicate",
            &[X::Sort, X::Nat, t()],
            eq(self.len(t(), made), v(1)),
            true,
        );
        self.m.fx.b.signature.builtins_mut().length_replicate = Some(law);

        // length(append(left, right)) = add(length(left), length(right))
        if library.append != Stated::Nothing {
            let joined = call(self.append, vec![t(), v(1), v(2)]);
            let both = call(self.add, vec![self.len(t(), v(1)), self.len(t(), v(2))]);
            let name = "length_append";
            let law = self.declare(
                name,
                &[X::Sort, items(), items()],
                eq(self.len(t(), joined), both),
                true,
            );
            self.m.fx.b.signature.builtins_mut().length_append = Some(law);
        }

        // length(take(count, items)) = count, given Le(count, length(items))
        let take = self.take;
        let taken = || call(take, vec![t(), v(2), v(1)]);
        if library.take != Stated::Nothing {
            let fits = le(v(2), self.len(t(), v(1)));
            let law = self.declare(
                "length_take",
                &[X::Sort, items(), X::Nat, fits],
                eq(self.len(t(), taken()), v(2)),
                true,
            );
            self.m.fx.b.signature.builtins_mut().length_take = Some(law);
        }

        // length(take(count, items)) = sub(length(items), sub(length(items), count))
        if library.take_any != Stated::Nothing {
            let whole = || self.len(t(), v(1));
            let left = call(self.sub, vec![whole(), v(2)]);
            let long = match library.take_any {
                Stated::Right => call(self.sub, vec![whole(), left]),
                // Another equation: a `take` is as long as its count.
                _ => v(2),
            };
            let law = self.declare(
                "length_take_any",
                &[X::Sort, items(), X::Nat],
                eq(self.len(t(), taken()), long),
                true,
            );
            self.m.fx.b.signature.builtins_mut().length_take_any = Some(law);
        }

        // length(drop(count, items)) = sub(length(items), count)
        let dropped = call(self.drop, vec![t(), v(2), v(1)]);
        let left = call(self.sub, vec![self.len(t(), v(1)), v(2)]);
        let law = self.declare(
            "length_drop",
            &[X::Sort, items(), X::Nat],
            eq(self.len(t(), dropped), left),
            true,
        );
        self.m.fx.b.signature.builtins_mut().length_drop = Some(law);

        // length(update(c, i, value)) = length(c)
        if library.update != Stated::Nothing {
            let content = || X::Content(Box::new(v(0)));
            let changed = call(self.update, vec![t(), v(1), v(2), v(3)]);
            let long = match library.update {
                Stated::Right => self.len(content(), v(1)),
                // Another equation: an update is one longer than its list.
                _ => succ(self.len(content(), v(1))),
            };
            let law = self.declare(
                "length_update",
                &[X::Sort, cells(), X::Nat, content()],
                eq(self.len(content(), changed), long),
                true,
            );
            self.m.fx.b.signature.builtins_mut().length_update = Some(law);
        }

        // length(set_nth(items, i, value)) = length(items)
        let changed = call(self.set_nth, vec![t(), v(1), v(2), v(3)]);
        let law = self.declare(
            "length_set_nth",
            &[X::Sort, items(), X::Nat, t()],
            eq(self.len(t(), changed), self.len(t(), v(1))),
            true,
        );
        self.m.fx.b.signature.builtins_mut().length_set_nth = Some(law);

        // length(contents(items)) = length(items)
        let read = call(self.contents, vec![t(), v(1)]);
        let law = self.declare(
            "length_contents",
            &[X::Sort, items()],
            eq(
                self.len(X::Content(Box::new(v(0))), read),
                self.len(t(), v(1)),
            ),
            true,
        );
        self.m.fx.b.signature.builtins_mut().length_contents = Some(law);
    }

    /// The term `x` under `depth` binders.
    fn term(&mut self, x: &X, depth: u32) -> TermId {
        match x {
            X::V(level) => self.m.fx.var(depth - 1 - level),
            X::Word => self.m.word(),
            X::Nat => self.m.nat(),
            X::Sort => self.m.fx.sort(),
            X::Content(of) => {
                let of = self.term(of, depth);
                self.m.content_of(of)
            }
            X::List(of) => {
                let of = self.term(of, depth);
                self.m.list_of(of)
            }
            X::Uninit => {
                let word = self.m.word();
                self.m.uninit_of(word)
            }
            X::Repeat(count) => {
                let elem = self.term(&cell(), depth);
                let item = self.term(&X::Uninit, depth);
                let count = self.term(count, depth);
                self.m.fx.b.repeat(elem, item, count)
            }
            X::Cons(tail) => {
                let elem = self.term(&cell(), depth);
                let head = self.term(&X::Uninit, depth);
                let tail = self.term(tail, depth);
                self.m.fx.ctor_app(self.cons, &[elem, head, tail])
            }
            X::Succ(of) => {
                let of = self.term(of, depth);
                self.m.fx.succ_of(of)
            }
            X::Eq(left, right) => {
                let nat = self.m.nat();
                let left = self.term(left, depth);
                let right = self.term(right, depth);
                self.m.fx.eq_of(nat, left, right)
            }
            X::Le(left, right) => {
                let left = self.term(left, depth);
                let right = self.term(right, depth);
                self.m.fx.le_of(left, right)
            }
            X::Call(id, args) => {
                let args: Vec<TermId> = args.iter().map(|arg| self.term(arg, depth)).collect();
                self.m.fx.call(*id, &args)
            }
            X::Tuple(fields) => {
                let mut binders = Vec::with_capacity(fields.len());
                for (inner, field) in (depth..).zip(fields) {
                    let ty = self.term(field, inner);
                    binders.push(self.m.fx.erased(&format!("f{inner}"), ty));
                }
                self.m.fx.b.tuple_ty(&binders)
            }
            X::Type(id, args) => {
                let args: Vec<TermId> = args.iter().map(|arg| self.term(arg, depth)).collect();
                self.m.fx.type_app(*id, &args)
            }
            X::Field(of, field) => {
                let of = self.term(of, depth);
                self.m.fx.b.proj(of, *field, "field")
            }
        }
    }

    /// `extern name: function (binders) -> result`, each binder erased and
    /// its type read under the ones before it.
    fn declare(&mut self, name: &str, binders: &[X], result: X, erased: bool) -> GlobalId {
        let (binders, depth) = self.binders(binders);
        let result = self.term(&result, depth);
        let ty = self.m.fx.b.pi(&binders, result);
        self.m
            .fx
            .declare(name, ty, None, GlobalKind::Extern, erased)
    }

    fn binders(&mut self, types: &[X]) -> (Vec<lus_core::term::Binder>, u32) {
        let mut binders = Vec::with_capacity(types.len());
        let mut depth = 0u32;
        for ty in types {
            let ty = self.term(ty, depth);
            binders.push(self.m.fx.erased(&format!("b{depth}"), ty));
            depth += 1;
        }
        (binders, depth)
    }

    /// `f = function (binders) -> Unit { hold(length, given) }`, with the
    /// list at `HERE`.
    fn holds(mut self, binders: &[X], length: &X, given: &X) -> Case {
        let (binders, depth) = self.binders(binders);
        let length = self.term(length, depth);
        let given = self.term(given, depth);
        let given = self.m.fx.here(given);
        let body = self.m.fx.call(self.hold, &[length, given]);
        let unit = self.m.unit();
        let f = self.m.func("f", &binders, unit, body, false);
        self.m.case(f)
    }
}

impl Lists {
    /// `f = 0 function (binders) -> Array(u64, length) { given }`, with the
    /// list at `HERE`. With a `fact`, a type and its proof, the body is
    /// `fact: type = proof; given`: the list is read under the binding, one
    /// binder deeper, and `given` names the binders by their levels still.
    fn gives(mut self, binders: &[X], length: &X, fact: Option<(X, X)>, given: &X) -> Case {
        let (binders, depth) = self.binders(binders);
        let length = self.term(length, depth);
        let word = self.m.word();
        let result = self.m.fx.b.array(word, length);
        let body = match fact {
            None => {
                let given = self.term(given, depth);
                self.m.fx.here(given)
            }
            Some((ty, proof)) => {
                let ty = self.term(&ty, depth);
                let proof = self.term(&proof, depth);
                let given = self.term(given, depth + 1);
                let given = self.m.fx.here(given);
                self.m.fx.binding("fact", Written::None, ty, proof, given)
            }
        };
        let ty = self.m.fx.b.pi_of(&binders, result, PiClass::Zero);
        let value = self.m.fx.b.lam(&binders, body);
        let f = self.m.fx.define("f", ty, value, true);
        self.m.case(f)
    }
}

/// The first binders of every case: `n: Nat`, `cells: List(Content(u64))`
/// and `whole: Eq(length(cells), n)`, at the levels `N`, `CELLS` and 2, with
/// `more` after them.
fn over_cells(l: &Lists, more: Vec<X>) -> Vec<X> {
    let mut binders = vec![X::Nat, list(cell()), eq(l.len(cell(), v(CELLS)), v(N))];
    binders.extend(more);
    binders
}

const N: u32 = 0;
const CELLS: u32 = 1;
/// The levels of the binders a case adds.
const A: u32 = 3;
const B: u32 = 4;
const C: u32 = 5;

/// The program with that length asked of that list is accepted.
#[track_caller]
fn right(l: Lists, binders: &[X], length: &X, given: &X) {
    l.holds(binders, length, given).accepted();
}

/// The program is refused at the list, for a type that is not the one its
/// place asks for.
#[track_caller]
fn wrong(l: Lists, binders: &[X], length: &X, given: &X) {
    l.holds(binders, length, given).refused(Why::Mismatch);
}

#[test]
fn a_list_whose_length_a_fact_in_scope_states_is_the_content_of_an_array() {
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![]);
    right(l, &binders, &v(N), &v(CELLS));
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![]);
    wrong(l, &binders, &succ(v(N)), &v(CELLS));
}

#[test]
fn an_erased_field_of_a_tuple_in_scope_states_the_length_of_a_list() {
    // `n: Nat`, `pair: (cells: List(Content(u64)), whole: Eq(length(cells), n))`.
    // The fact is a field of `pair`, and the list is the field before it
    // (`lang.md` 3.1).
    let case = || {
        let l = Lists::new(Library::usual());
        let pair = X::Tuple(vec![list(cell()), eq(l.len(cell(), v(1)), v(0))]);
        (l, vec![X::Nat, pair])
    };
    let given = X::Field(Box::new(v(1)), 0);
    let (l, binders) = case();
    right(l, &binders, &v(0), &given);
    // The field states that length and no other.
    let (l, binders) = case();
    wrong(l, &binders, &succ(v(0)), &given);
    // A tuple with no such field states nothing of its list.
    let l = Lists::new(Library::usual());
    let binders = vec![X::Nat, X::Tuple(vec![list(cell()), X::Nat])];
    wrong(l, &binders, &v(0), &given);
}

#[test]
fn an_erased_field_of_a_record_with_a_parameter_left_out_states_a_length() {
    // Holder = type (n: Nat) { Holder(cells: List(Content(u64)), whole: Eq(length(cells), n)) };
    // `held: (n: Nat, self: Holder(n))`: the path to the fact goes through
    // the value of the some-type (`lang.md` 2.10).
    let case = |stated: bool| {
        let mut l = Lists::new(Library::usual());
        let nat = l.m.nat();
        let n = l.m.fx.erased("n", nat);
        let holder = l.m.fx.b.declare_type_of("Holder", &[n], &[], None);
        let cells = l.term(&list(cell()), 1);
        let cells = l.m.fx.erased("cells", cells);
        let mut fields = vec![cells];
        if stated {
            let whole = l.term(&eq(l.len(cell(), v(1)), v(0)), 2);
            fields.push(l.m.fx.erased("whole", whole));
        }
        l.m.fx.b.declare_ctor(holder, "Holder", &fields, &[]);
        let held = X::Tuple(vec![X::Nat, X::Type(holder, vec![v(0)])]);
        (l, vec![held])
    };
    let held = || Box::new(v(0));
    let length = X::Field(held(), 0);
    let given = X::Field(Box::new(X::Field(held(), 1)), 0);
    let (l, binders) = case(true);
    right(l, &binders, &length, &given);
    let (l, binders) = case(true);
    wrong(l, &binders, &succ(length.clone()), &given);
    // A record that holds the list and not the fact states no length.
    let (l, binders) = case(false);
    wrong(l, &binders, &length, &given);
}

#[test]
fn a_list_written_out_onto_a_list_is_one_longer_for_each_item() {
    // `two_more` is no function the kernel knows: its call unfolds to the
    // list it writes, and `length` computes through `.Cons`.
    let two_more = |l: &mut Lists| {
        let (binders, depth) = l.binders(&[list(cell())]);
        let body = l.term(&X::Cons(Box::new(X::Cons(Box::new(v(0))))), depth);
        let result = l.term(&list(cell()), depth);
        l.m.func("two_more", &binders, result, body, true)
    };
    for (length, holds) in [(succ(succ(v(N))), true), (succ(v(N)), false)] {
        let mut l = Lists::new(Library::usual());
        let longer = X::Call(two_more(&mut l), vec![v(CELLS)]);
        let binders = over_cells(&l, vec![]);
        if holds {
            right(l, &binders, &length, &longer);
        } else {
            wrong(l, &binders, &length, &longer);
        }
    }
}

#[test]
fn an_append_is_as_long_as_its_two_lists() {
    // `m: Nat`, `more: List(Content(u64))`, `other: Eq(length(more), m)`.
    let case = |length: fn(&Lists) -> X| {
        let l = Lists::new(Library::usual());
        let binders = over_cells(
            &l,
            vec![X::Nat, list(cell()), eq(l.len(cell(), v(B)), v(A))],
        );
        let given = X::Call(l.append, vec![cell(), v(CELLS), v(B)]);
        let length = length(&l);
        (l, binders, length, given)
    };
    let (l, binders, length, given) = case(|l| X::Call(l.add, vec![v(A), v(N)]));
    right(l, &binders, &length, &given);
    let (l, binders, length, given) = case(|l| X::Call(l.add, vec![v(N), v(N)]));
    wrong(l, &binders, &length, &given);
}

#[test]
fn a_repeat_is_as_long_as_its_count() {
    // `k: Nat`.
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![X::Nat]);
    let repeat = X::Repeat(Box::new(v(A)));
    let given = X::Call(l.append, vec![cell(), v(CELLS), repeat.clone()]);
    let length = X::Call(l.add, vec![v(N), v(A)]);
    right(l, &binders, &length, &given);
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![X::Nat]);
    wrong(l, &binders, &v(N), &repeat);
}

/// `take(k, cells)` for an array of `length`, under `k: Nat` and, with
/// `fits`, `Le(k, n)`.
fn a_take(library: Library, fits: bool, length: fn(&Lists) -> X) -> Case {
    let l = Lists::new(library);
    let mut more = vec![X::Nat];
    if fits {
        more.push(le(v(A), v(N)));
    }
    let binders = over_cells(&l, more);
    let given = X::Call(l.take, vec![cell(), v(A), v(CELLS)]);
    let length = length(&l);
    l.holds(&binders, &length, &given)
}

/// `sub(n, sub(n, k))`: the smaller of `n` and `k`.
fn smaller(l: &Lists) -> X {
    let left = X::Call(l.sub, vec![v(N), v(A)]);
    X::Call(l.sub, vec![v(N), left])
}

#[test]
fn a_take_that_fits_is_as_long_as_its_count() {
    // The prelude proves the length of a `take` whose count is at most the
    // length it takes from, so the count has to be decided so.
    a_take(Library::usual(), true, |_| v(A)).accepted();
    a_take(Library::usual(), false, |_| v(A)).refused(Why::Mismatch);
}

#[test]
fn a_take_nothing_decides_to_fit_is_as_long_as_the_smaller_of_its_count_and_its_list() {
    // `length_take_any` has no premise: the length is the list less what
    // the count leaves of it.
    a_take(Library::with_take_any(), false, smaller).accepted();
    // The count alone is not that length: it may be past the end.
    a_take(Library::with_take_any(), false, |_| v(A)).refused(Why::Mismatch);
    a_take(Library::with_take_any(), false, |_| v(N)).refused(Why::Mismatch);
    // With the order, either equation gives the count.
    a_take(Library::with_take_any(), true, |_| v(A)).accepted();
    a_take(Library::with_take_any(), true, smaller).accepted();
    let alone = Library {
        take: Stated::Nothing,
        ..Library::with_take_any()
    };
    a_take(alone, true, |_| v(A)).accepted();
    a_take(alone, false, |_| v(A)).refused(Why::Mismatch);
}

#[test]
fn a_take_is_read_by_the_equation_with_no_premise_only_where_the_library_states_it() {
    // A library that states nothing of a `take` that does not fit.
    a_take(Library::usual(), false, smaller).refused(Why::Mismatch);
    // One whose `length_take_any` says that a `take` is as long as its
    // count. It is declared, and it is not the equation the kernel reads
    // by: no `take` is read by it.
    let other = Library {
        take_any: Stated::Other,
        ..Library::usual()
    };
    a_take(other, false, smaller).refused(Why::Mismatch);
    a_take(other, false, |_| v(A)).refused(Why::Mismatch);
}

#[test]
fn a_drop_is_as_long_as_what_is_left_and_truncates() {
    // `k: Nat`.
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![X::Nat]);
    let given = X::Call(l.drop, vec![cell(), v(A), v(CELLS)]);
    let length = X::Call(l.sub, vec![v(N), v(A)]);
    right(l, &binders, &length, &given);
    // With `k` at most `n`, what is left and `k` make `n`: `r: Nat`,
    // `fits: Le(k, n)`, `sum: Eq(add(r, k), n)`.
    let l = Lists::new(Library::usual());
    let sum = eq(X::Call(l.add, vec![v(B), v(A)]), v(N));
    let binders = over_cells(&l, vec![X::Nat, X::Nat, le(v(A), v(N)), sum]);
    let given = X::Call(l.drop, vec![cell(), v(A), v(CELLS)]);
    right(l, &binders, &v(B), &given);
    // Past the end nothing is left.
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![X::Nat]);
    let given = X::Call(l.drop, vec![cell(), v(A), v(CELLS)]);
    wrong(l, &binders, &v(N), &given);
}

/// `update(cells, i, .Uninit)` for an array of `length`, under `i: Nat`.
fn an_update(library: Library, length: &X) -> Case {
    let l = Lists::new(library);
    let binders = over_cells(&l, vec![X::Nat]);
    let given = X::Call(l.update, vec![X::Word, v(CELLS), v(A), X::Uninit]);
    l.holds(&binders, length, &given)
}

#[test]
fn an_update_is_as_long_as_the_list_it_changes() {
    an_update(Library::usual(), &v(N)).accepted();
    an_update(Library::usual(), &succ(v(N))).refused(Why::Mismatch);
}

#[test]
fn the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list() {
    // `n: Nat`, `items: List(u64)`, `whole: Eq(length(items), n)`, `i: Nat`,
    // `value: u64`.
    for (length, holds) in [(v(N), true), (succ(v(N)), false)] {
        let l = Lists::new(Library::usual());
        let binders = vec![
            X::Nat,
            list(X::Word),
            eq(l.len(X::Word, v(1)), v(N)),
            X::Nat,
            X::Word,
        ];
        let set = X::Call(l.set_nth, vec![X::Word, v(1), v(A), v(B)]);
        let given = X::Call(l.contents, vec![X::Word, set]);
        if holds {
            right(l, &binders, &length, &given);
        } else {
            wrong(l, &binders, &length, &given);
        }
    }
}

#[test]
fn a_range_of_an_array_is_a_take_of_a_drop() {
    // The content of the range of `count` cells from `from` (`lang.md`
    // 2.10): what is left after `from` holds `count` cells, by the order.
    for fits in [true, false] {
        let l = Lists::new(Library::usual());
        let mut more = vec![X::Nat, X::Nat];
        if fits {
            more.push(le(X::Call(l.add, vec![v(A), v(B)]), v(N)));
        }
        let binders = over_cells(&l, more);
        let left = X::Call(l.drop, vec![cell(), v(A), v(CELLS)]);
        let given = X::Call(l.take, vec![cell(), v(B), left]);
        if fits {
            right(l, &binders, &v(B), &given);
        } else {
            wrong(l, &binders, &v(B), &given);
        }
    }
}

#[test]
fn an_array_mended_with_a_range_changed_keeps_its_length() {
    // `append(take(from, cells), append(range, drop(add(from, count),
    // cells)))` (`lang.md` 2.10): `from`, `count` and what is left make `n`.
    // `from: Nat`, `count: Nat`, `range: List(Content(u64))`,
    // `other: Eq(length(range), count)`, `fits: Le(add(from, count), n)`.
    for holds in [true, false] {
        let l = Lists::new(Library::usual());
        let end = || X::Call(l.add, vec![v(A), v(B)]);
        let binders = over_cells(
            &l,
            vec![
                X::Nat,
                X::Nat,
                list(cell()),
                eq(l.len(cell(), v(C)), v(B)),
                le(end(), v(N)),
            ],
        );
        let before = X::Call(l.take, vec![cell(), v(A), v(CELLS)]);
        let after = X::Call(l.drop, vec![cell(), end(), v(CELLS)]);
        let tail = X::Call(l.append, vec![cell(), v(C), after]);
        let given = X::Call(l.append, vec![cell(), before, tail]);
        if holds {
            right(l, &binders, &v(N), &given);
        } else {
            let length = X::Call(l.add, vec![v(N), v(B)]);
            wrong(l, &binders, &length, &given);
        }
    }
}

#[test]
fn a_list_a_function_the_kernel_does_not_know_gives_has_no_length_but_by_a_fact() {
    // `extern shuffle: function (T: Type, items: List(T)) -> List(T);`
    for stated in [false, true] {
        let mut l = Lists::new(Library::usual());
        let shuffle = l.declare("shuffle", &[X::Sort, list(v(0))], list(v(0)), true);
        let given = X::Call(shuffle, vec![cell(), v(CELLS)]);
        let mut more = Vec::new();
        if stated {
            more.push(eq(l.len(cell(), given.clone()), v(N)));
        }
        let binders = over_cells(&l, more);
        if stated {
            right(l, &binders, &v(N), &given);
        } else {
            wrong(l, &binders, &v(N), &given);
        }
    }
}

#[test]
fn a_length_is_read_by_an_equation_only_where_the_library_states_it() {
    // A library that declares no `length_append` states no law of an
    // `append`, and the list is then one of a length nothing decides.
    for stated in [Stated::Right, Stated::Nothing] {
        let l = Lists::new(Library {
            append: stated,
            ..Library::usual()
        });
        let binders = over_cells(
            &l,
            vec![X::Nat, list(cell()), eq(l.len(cell(), v(B)), v(A))],
        );
        let given = X::Call(l.append, vec![cell(), v(CELLS), v(B)]);
        let length = X::Call(l.add, vec![v(N), v(A)]);
        if stated == Stated::Right {
            right(l, &binders, &length, &given);
        } else {
            wrong(l, &binders, &length, &given);
        }
    }
}

#[test]
fn a_declaration_that_states_another_equation_is_no_law_of_a_length() {
    // `length_update` here says that an update is one longer than its list.
    // It is declared, and it is not the equation the reading of a length
    // uses: the kernel reads no `update` by it.
    let other = Library {
        update: Stated::Other,
        ..Library::usual()
    };
    an_update(other, &v(N)).refused(Why::Mismatch);
    // Nor is the false equation used: no array is one longer by it.
    an_update(other, &succ(v(N))).refused(Why::Mismatch);
}

#[test]
fn the_body_of_an_erased_function_that_gives_an_array_owes_its_length() {
    // `f = 0 function (n, cells, whole) -> Array(u64, n) { cells }`: the
    // body stands where the array is expected, and `whole` states its
    // length.
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![]);
    l.gives(&binders, &v(N), None, &v(CELLS)).accepted();
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![]);
    l.gives(&binders, &succ(v(N)), None, &v(CELLS))
        .refused(Why::Mismatch);
    // `[.Uninit; n]` is `n` cells long, and no array of one more.
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![]);
    let empty = X::Repeat(Box::new(v(N)));
    l.gives(&binders, &v(N), None, &empty).accepted();
    let l = Lists::new(Library::usual());
    let binders = over_cells(&l, vec![]);
    l.gives(&binders, &succ(v(N)), None, &empty)
        .refused(Why::Mismatch);
}

#[test]
fn a_list_at_the_end_of_a_block_owes_its_length_under_the_bindings_of_the_block() {
    // `extern shuffle: function (T: Type, items: List(T)) -> List(T);`
    // `extern long: function (n: Nat, items: List(Content(u64)))
    //     -> Eq(length(shuffle(items)), n);`
    // `f = 0 function (n, cells, whole) -> Array(u64, n) {
    //     fact = long(n, cells); shuffle(cells) }`
    // The length of `shuffle(cells)` is an atom, and only `fact` states it.
    for (stated, asked) in [(true, v(N)), (true, succ(v(N))), (false, v(N))] {
        let mut l = Lists::new(Library::usual());
        let shuffle = l.declare("shuffle", &[X::Sort, list(v(0))], list(v(0)), true);
        let shuffled = |items: X| X::Call(shuffle, vec![cell(), items]);
        let states = eq(l.len(cell(), shuffled(v(1))), v(0));
        let long = l.declare("long", &[X::Nat, list(cell())], states, true);
        let given = shuffled(v(CELLS));
        // With nothing stated the binding is of the fact the scope has
        // already, which says nothing of the list given.
        let fact = if stated {
            (
                eq(l.len(cell(), given.clone()), v(N)),
                X::Call(long, vec![v(N), v(CELLS)]),
            )
        } else {
            (eq(l.len(cell(), v(CELLS)), v(N)), v(2))
        };
        let right = stated && matches!(asked, X::V(_));
        let binders = over_cells(&l, vec![]);
        let case = l.gives(&binders, &asked, Some(fact), &given);
        if right {
            case.accepted();
        } else {
            case.refused(Why::Mismatch);
        }
    }
}
