//! A list given where an erased `Array(T, n)` is expected owes its length
//! (`lang.md` 2.10). The kernel reads no length off a list and looks for no
//! fact in scope: the list is as long as the array by conversion, or it
//! carries the proof of its length, a `Sized` form, which is typed as the
//! array. A fact in scope is such a proof once the checker writes it there.
//!
//! Each case is one program, built with the length the array asks and with
//! another:
//!
//! ```text
//! extern hold: function (n: ghost Natural, a: ghost Array(u64, n)) -> Unit;
//! f = function (<binders>) -> Unit { hold(<length>, <list>) };
//! ```
//!
//! The list functions and their equations are declared with no body, so the
//! length of a call of one computes to nothing.

use lus_kernel::Why;
use lus_term::ids::{CtorId, GlobalId, TermId, TypeConId};
use lus_term::library::Found;
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{Form, PiClass, Written};

use super::cells::Mem;
use crate::fixture::Case;

/// A term under the binders of a function, each named by its level.
#[derive(Clone, Debug)]
enum X {
    /// The binder at that level.
    V(u32),
    /// `u64`, the type of what a cell holds.
    Word,
    /// `Natural`.
    Nat,
    /// `Type`.
    Sort,
    /// `Content(T)`.
    Content(Box<X>),
    /// `List(T)`.
    List(Box<X>),
    /// `.Uninitialized`, the content of a cell of `u64`.
    Uninit,
    /// `[.Uninitialized; count]`.
    Repeat(Box<X>),
    /// `.Prepend(.Uninitialized, tail)`, over `Content(u64)`.
    Cons(Box<X>),
    /// `.Successor(n)`.
    Succ(Box<X>),
    /// `Equal(Natural, left, right)`.
    Eq(Box<X>, Box<X>),
    /// `NaturalLessOrEqual(left, right)`.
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
    /// The list with the proof of its length.
    Sized(Box<X>, Box<X>),
    /// `Array(u64, length)`.
    Array(Box<X>),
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

fn sized(list: &X, proof: X) -> X {
    X::Sized(Box::new(list.clone()), Box::new(proof))
}

/// The fixture with `length`, the list functions of the prelude, `natural_sum` and
/// `truncated_difference`, and the equations of the lengths.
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
    update_law: GlobalId,
    hold: GlobalId,
    run: GlobalId,
}

impl Lists {
    fn new() -> Lists {
        let m = Mem::new();
        let builtins = *m.fx.b.signature.builtins();
        let Some(cons) = builtins.ctor(Known::PreludeListPrepend) else {
            panic!("the fixture has List");
        };
        let none = GlobalId::new(0);
        let mut l = Lists {
            m,
            cons,
            length: none,
            add: none,
            sub: none,
            append: none,
            take: none,
            drop: none,
            update: none,
            set_nth: none,
            contents: none,
            update_law: none,
            hold: none,
            run: none,
        };
        let items = || list(v(0));
        let cells = || list(X::Content(Box::new(v(0))));
        l.length = l.declare("length", &[X::Sort, items()], X::Nat, true);
        l.add = l.declare("natural_sum", &[X::Nat, X::Nat], X::Nat, true);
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
            builtins.set(Known::PreludeLength, Found::Global(l.length));
            builtins.set(Known::PreludeNaturalSum, Found::Global(l.add));
            builtins.set(Known::PreludeTruncatedDifference, Found::Global(l.sub));
            builtins.set(Known::PreludeAppend, Found::Global(l.append));
            builtins.set(Known::PreludeTake, Found::Global(l.take));
            builtins.set(Known::PreludeDrop, Found::Global(l.drop));
            builtins.set(Known::PreludeUpdate, Found::Global(l.update));
            builtins.set(Known::PreludeSetNth, Found::Global(l.set_nth));
            builtins.set(Known::PreludeContents, Found::Global(l.contents));
        }
        l.laws();
        l.hold = l.taker("hold", true);
        l.run = l.taker("run", false);
        l
    }

    /// `external name: function (n: ghost Natural, a: Array(u64, n)) -> Unit`, with
    /// `a` erased or held in the program.
    fn taker(&mut self, name: &str, erased: bool) -> GlobalId {
        let nat = self.m.nat();
        let n = self.m.fx.erased("n", nat);
        let word = self.m.word();
        let len = self.m.fx.var(0);
        let array = self.m.fx.b.array(word, len);
        let a = match erased {
            true => self.m.fx.erased("a", array),
            false => self.m.fx.many("a", array),
        };
        let unit = self.m.unit();
        let ty = self.m.fx.b.pi(&[n, a], unit);
        self.m.fx.declare(name, ty, None, GlobalKind::Extern, false)
    }

    /// `length(T, items)`.
    fn len(&self, of: X, items: X) -> X {
        X::Call(self.length, vec![of, items])
    }

    /// `update_keeps_length` of the prelude, over `T` at level 0 and its other
    /// binders after it: `length(update(c, i, value)) = length(c)`.
    fn laws(&mut self) {
        let t = || v(0);
        let cells = || list(X::Content(Box::new(v(0))));
        let content = || X::Content(Box::new(v(0)));
        let changed = X::Call(self.update, vec![t(), v(1), v(2), v(3)]);
        let long = self.len(content(), v(1));
        self.update_law = self.declare(
            "update_keeps_length",
            &[X::Sort, cells(), X::Nat, content()],
            eq(self.len(content(), changed), long),
            true,
        );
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
            X::Sized(list, proof) => {
                let list = self.term(list, depth);
                let proof = self.term(proof, depth);
                self.m.fx.b.form(Form::Sized(list, proof))
            }
            X::Array(length) => {
                let word = self.m.word();
                let length = self.term(length, depth);
                self.m.fx.b.array(word, length)
            }
        }
    }

    /// `external name: function (binders) -> result`, each binder erased and
    /// its type read under the ones before it.
    fn declare(&mut self, name: &str, binders: &[X], result: X, erased: bool) -> GlobalId {
        let (binders, depth) = self.binders(binders);
        let result = self.term(&result, depth);
        let ty = self.m.fx.b.pi(&binders, result);
        self.m
            .fx
            .declare(name, ty, None, GlobalKind::Extern, erased)
    }

    fn binders(&mut self, types: &[X]) -> (Vec<lus_term::term::Binder>, u32) {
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
    fn holds(self, binders: &[X], length: &X, given: &X) -> Case {
        let hold = self.hold;
        self.given_to(hold, binders, length, given)
    }

    /// As [`Lists::holds`], with the list given to `run`, which holds it in
    /// the program.
    fn runs(self, binders: &[X], length: &X, given: &X) -> Case {
        let run = self.run;
        self.given_to(run, binders, length, given)
    }

    fn given_to(mut self, taker: GlobalId, binders: &[X], length: &X, given: &X) -> Case {
        let (binders, depth) = self.binders(binders);
        let length = self.term(length, depth);
        let given = self.term(given, depth);
        let given = self.m.fx.here(given);
        let body = self.m.fx.call(taker, &[length, given]);
        let unit = self.m.unit();
        let f = self.m.func("f", &binders, unit, body, false);
        self.m.case(f)
    }
}

impl Lists {
    /// `f = ghost function (binders) -> Array(u64, length) { given }`, with the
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

/// The first binders of every case: `n: Natural`, `cells: List(Content(u64))`
/// and `whole: Equal(length(cells), n)`, at the levels `N`, `CELLS` and 2, with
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
fn a_fact_in_scope_of_the_length_of_a_list_is_the_proof_it_carries() {
    // `whole: Equal(length(cells), n)` is in scope. Bare, `cells` is refused:
    // the kernel looks for no fact. With `whole` as its proof it is the array
    // of `n` cells, and of no other length.
    let l = Lists::new();
    let binders = over_cells(&l, vec![]);
    wrong(l, &binders, &v(N), &v(CELLS));
    let l = Lists::new();
    let binders = over_cells(&l, vec![]);
    right(l, &binders, &v(N), &sized(&v(CELLS), v(2)));
    let l = Lists::new();
    let binders = over_cells(&l, vec![]);
    wrong(l, &binders, &succ(v(N)), &sized(&v(CELLS), v(2)));
}

#[test]
fn a_list_whose_length_nothing_decides_is_no_content_of_an_array() {
    // `n: Natural` and `cells: List(Content(u64))`, and no fact of the length
    // of `cells`: nothing decides it equal to `n` (`lang.md` 2.10).
    let l = Lists::new();
    let binders = vec![X::Nat, list(cell())];
    wrong(l, &binders, &v(N), &v(CELLS));
}

#[test]
fn an_erased_field_of_a_tuple_in_scope_states_the_length_of_a_list() {
    // `n: Natural`, `pair: (cells: List(Content(u64)), whole: Equal(length(cells), n))`.
    // The fact is a field of `pair`, and the list is the field before it
    // (`lang.md` 3.1).
    let case = || {
        let l = Lists::new();
        let pair = X::Tuple(vec![list(cell()), eq(l.len(cell(), v(1)), v(0))]);
        (l, vec![X::Nat, pair])
    };
    let given = X::Field(Box::new(v(1)), 0);
    let whole = X::Field(Box::new(v(1)), 1);
    let (l, binders) = case();
    wrong(l, &binders, &v(0), &given);
    let (l, binders) = case();
    right(l, &binders, &v(0), &sized(&given, whole.clone()));
    // The field states that length and no other.
    let (l, binders) = case();
    wrong(l, &binders, &succ(v(0)), &sized(&given, whole));
    // A tuple with no such field states nothing of its list.
    let l = Lists::new();
    let binders = vec![X::Nat, X::Tuple(vec![list(cell()), X::Nat])];
    wrong(l, &binders, &v(0), &given);
}

#[test]
fn an_erased_field_of_a_record_with_a_parameter_left_out_states_a_length() {
    // Holder = type (n: Natural) { Holder(cells: List(Content(u64)), whole: Eq(length(cells), n)) };
    // `held: (n: Natural, self: Holder(n))`: the path to the fact goes through
    // the value of the some-type (`lang.md` 2.10).
    let case = |stated: bool| {
        let mut l = Lists::new();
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
    let whole = X::Field(Box::new(X::Field(held(), 1)), 1);
    let (l, binders) = case(true);
    wrong(l, &binders, &length, &given);
    let (l, binders) = case(true);
    right(l, &binders, &length, &sized(&given, whole.clone()));
    let (l, binders) = case(true);
    wrong(l, &binders, &succ(length.clone()), &sized(&given, whole));
    // A record that holds the list and not the fact states no length.
    let (l, binders) = case(false);
    wrong(l, &binders, &length, &given);
}

/// One list given for an array of `length`, under the binders of
/// [`over_cells`] and `more`, as `build` makes the three on a fresh fixture.
/// Bare it is refused, since the kernel reads no length off it. With a proof
/// of `Equal(length(list), length)`, a binder after `more`, it is accepted;
/// and refused at another length, or with the proof of the length of another
/// list, `whole`.
#[track_caller]
fn carried(build: fn(&mut Lists) -> (Vec<X>, X, X)) {
    let made = || {
        let mut l = Lists::new();
        let (more, given, length) = build(&mut l);
        let bare = over_cells(&l, more);
        let long = u32::try_from(bare.len()).unwrap_or(u32::MAX);
        let mut proved = bare.clone();
        proved.push(eq(l.len(cell(), given.clone()), length.clone()));
        (l, bare, proved, given, length, long)
    };
    let (l, bare, _, given, length, _) = made();
    wrong(l, &bare, &length, &given);
    let (l, _, proved, given, length, long) = made();
    right(l, &proved, &length, &sized(&given, v(long)));
    let (l, _, proved, given, length, long) = made();
    wrong(l, &proved, &succ(length), &sized(&given, v(long)));
    let (l, _, proved, given, length, _) = made();
    wrong(l, &proved, &length, &sized(&given, v(2)));
}

#[test]
fn an_append_carries_the_proof_of_its_length() {
    // `m: Natural`, `more: List(Content(u64))`, `other: Equal(length(more), m)`.
    carried(|l| {
        let more = vec![X::Nat, list(cell()), eq(l.len(cell(), v(B)), v(A))];
        let given = X::Call(l.append, vec![cell(), v(CELLS), v(B)]);
        (more, given, X::Call(l.add, vec![v(A), v(N)]))
    });
}

#[test]
fn a_repeat_carries_the_proof_of_its_length() {
    // `replicate` is declared here with no body, so the length of
    // `[.Uninitialized; n]` computes to nothing.
    carried(|_| (vec![], X::Repeat(Box::new(v(N))), v(N)));
}

#[test]
fn a_take_carries_the_proof_of_its_length() {
    // `k: Natural`, `fits: NaturalLessOrEqual(k, n)`.
    carried(|l| {
        let given = X::Call(l.take, vec![cell(), v(A), v(CELLS)]);
        (vec![X::Nat, le(v(A), v(N))], given, v(A))
    });
}

#[test]
fn a_drop_carries_the_proof_of_its_length() {
    // `k: Natural`.
    carried(|l| {
        let given = X::Call(l.drop, vec![cell(), v(A), v(CELLS)]);
        (vec![X::Nat], given, X::Call(l.sub, vec![v(N), v(A)]))
    });
}

#[test]
fn the_contents_of_a_list_with_one_item_set_carry_the_proof_of_their_length() {
    // `items: List(u64)`, `i: Natural`, `value: u64`.
    carried(|l| {
        let items = X::Call(l.set_nth, vec![X::Word, v(A), v(B), v(C)]);
        let given = X::Call(l.contents, vec![X::Word, items]);
        (vec![list(X::Word), X::Nat, X::Word], given, v(N))
    });
}

#[test]
fn a_list_a_function_the_kernel_does_not_know_gives_carries_the_proof_of_its_length() {
    // `external shuffle: function (T: Type, items: List(T)) -> List(T);`
    carried(|l| {
        let shuffle = l.declare("shuffle", &[X::Sort, list(v(0))], list(v(0)), true);
        (vec![], X::Call(shuffle, vec![cell(), v(CELLS)]), v(N))
    });
}

#[test]
fn a_list_written_out_onto_a_list_carries_the_proof_of_its_length() {
    // `length` is declared here with no body, so it does not compute
    // through `.Prepend`.
    carried(|_| {
        (
            vec![],
            X::Cons(Box::new(X::Cons(Box::new(v(CELLS))))),
            succ(succ(v(N))),
        )
    });
}

#[test]
fn the_proof_a_list_carries_is_any_term_of_its_length() {
    // `update(cells, i, .Uninitialized)` with `update_keeps_length` for its proof: an
    // array of `length(cells)` cells, and of no other length.
    let case = |length: fn(&Lists) -> X| {
        let l = Lists::new();
        let binders = over_cells(&l, vec![X::Nat]);
        let given = X::Call(l.update, vec![X::Word, v(CELLS), v(A), X::Uninit]);
        let proof = X::Call(l.update_law, vec![X::Word, v(CELLS), v(A), X::Uninit]);
        let length = length(&l);
        l.holds(&binders, &length, &sized(&given, proof))
    };
    case(|l| l.len(cell(), v(CELLS))).accepted();
    case(|l| succ(l.len(cell(), v(CELLS)))).refused(Why::Mismatch);
}

#[test]
fn a_list_with_the_proof_of_its_length_is_no_value_in_hand() {
    // The proof is erased with the list: where the array runs, the pair is
    // no term of it, and the checker writes none there.
    let l = Lists::new();
    let binders = over_cells(&l, vec![]);
    l.runs(&binders, &v(N), &sized(&v(CELLS), v(2)))
        .refused(Why::Malformed);
}

#[test]
fn the_body_of_an_erased_function_that_gives_an_array_owes_its_length() {
    // `f = ghost function (n, cells, whole) -> Array(u64, n) { cells }`: the
    // body stands where the array is expected, with `whole` as the proof of
    // its length; bare, it is refused.
    let l = Lists::new();
    let binders = over_cells(&l, vec![]);
    l.gives(&binders, &v(N), None, &v(CELLS))
        .refused(Why::Mismatch);
    let l = Lists::new();
    let binders = over_cells(&l, vec![]);
    l.gives(&binders, &v(N), None, &sized(&v(CELLS), v(2)))
        .accepted();
    let l = Lists::new();
    let binders = over_cells(&l, vec![]);
    l.gives(&binders, &succ(v(N)), None, &sized(&v(CELLS), v(2)))
        .refused(Why::Mismatch);
}

#[test]
fn a_list_at_the_end_of_a_block_owes_its_length_under_the_bindings_of_the_block() {
    // `external shuffle: function (T: Type, items: List(T)) -> List(T);`
    // `external long: function (n: Natural, items: List(Content(u64)))
    //     -> Eq(length(shuffle(items)), n);`
    // `f = ghost function (n, cells, whole) -> Array(u64, n) {
    //     fact = long(n, cells); shuffle(cells) }`
    // The length of `shuffle(cells)` is an atom, and only `fact`, the binder
    // at level 3, states it: it is the proof the list carries.
    for (stated, asked) in [(true, v(N)), (true, succ(v(N))), (false, v(N))] {
        let mut l = Lists::new();
        let shuffle = l.declare("shuffle", &[X::Sort, list(v(0))], list(v(0)), true);
        let shuffled = |items: X| X::Call(shuffle, vec![cell(), items]);
        let states = eq(l.len(cell(), shuffled(v(1))), v(0));
        let long = l.declare("long", &[X::Nat, list(cell())], states, true);
        let given = sized(&shuffled(v(CELLS)), v(3));
        // With nothing stated the binding is of the fact the scope has
        // already, which says nothing of the list given.
        let fact = if stated {
            (
                eq(l.len(cell(), shuffled(v(CELLS))), v(N)),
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

#[test]
fn an_array_in_scope_under_a_list_function_is_the_list_of_its_cells() {
    // `m: Natural`, `a: ghost Array(u64, m)`. In an erased position the array is
    // the list of the contents of its cells, so `append(cells, a)` is a
    // list, and its length is carried as any list's (`lang.md` 2.10).
    carried(|l| {
        let more = vec![X::Nat, X::Array(Box::new(v(A)))];
        let given = X::Call(l.append, vec![cell(), v(CELLS), v(B)]);
        (more, given, X::Call(l.add, vec![v(N), v(A)]))
    });
}

#[test]
fn an_array_in_scope_given_at_another_length_is_cast_by_the_checker() {
    // `m: Natural`, `a: ghost Array(u64, m)`, `same: Equal(m, n)`. Two array types
    // are one by conversion only: where 3.1 proves their lengths equal, the
    // checker writes the cast (`lang.md` 3.4), and a term without it is no
    // value of the other type.
    let l = Lists::new();
    let binders = over_cells(&l, vec![X::Nat, X::Array(Box::new(v(A))), eq(v(A), v(N))]);
    wrong(l, &binders, &v(N), &v(B));
    // At its own length it is the array asked.
    let l = Lists::new();
    let binders = over_cells(&l, vec![X::Nat, X::Array(Box::new(v(A)))]);
    right(l, &binders, &v(A), &v(B));
}

#[test]
fn a_list_literal_bound_as_an_array_is_the_contents_of_its_items_in_a_type() {
    // `lang.md` 2.10: an `Array(T, n)` in a type is the list of the contents
    // of its cells, and a literal of it is `contents` of its items.
    // f = function () -> Unit {
    //     x: Array(u64, 2) = [1, 2];
    //     fact: ghost Eq(List(Content(u64)), x, contents(u64, [1, second])) = .Reflexivity;
    //     ()
    // };
    for (second, accepted) in [(2, true), (3, false)] {
        let mut l = Lists::new();
        let word = l.m.word();
        let two = l.m.fx.lit(2);
        let array = l.m.fx.b.array(word, two);
        let (one, two) = (l.m.fx.u64_lit(1), l.m.fx.u64_lit(2));
        let literal = l.m.fx.b.list(word, &[one, two]);
        let cell = l.m.content_of(word);
        let cells = l.m.list_of(cell);
        let x = l.m.fx.var(0);
        let (one, other) = (l.m.fx.u64_lit(1), l.m.fx.u64_lit(second));
        let items = l.m.fx.b.list(word, &[one, other]);
        let named = l.m.fx.call(l.contents, &[word, items]);
        let fact = l.m.fx.eq_of(cells, x, named);
        let Some(refl) =
            l.m.fx
                .b
                .signature
                .builtins()
                .type_con(Known::PreludeEqual)
                .and_then(|eq| l.m.fx.b.signature.type_con(eq))
                .and_then(|decl| decl.ctors.first().copied())
        else {
            panic!("the fixture has Equal");
        };
        let proof = l.m.fx.ctor_app(refl, &[cells, x]);
        let proof = l.m.fx.here(proof);
        let unit = l.m.unit_value();
        let inner = l.m.fx.binding("fact", Written::Ghost, fact, proof, unit);
        let body = l.m.fx.binding("x", Written::None, array, literal, inner);
        let unit_ty = l.m.unit();
        let f = l.m.func("f", &[], unit_ty, body, false);
        let case = l.m.case(f);
        if accepted {
            case.accepted();
        } else {
            case.refused(Why::Mismatch);
        }
    }
}
