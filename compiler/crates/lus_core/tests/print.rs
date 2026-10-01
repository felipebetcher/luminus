//! Snapshot tests of the printer, on terms built by hand
//! with `lus_core::testing`.
//!
//! The snapshots are under `tests/snapshots/print/`. Run the tests with
//! `LUS_BLESS=1` to write them.

use std::path::PathBuf;

use lus_core::eval::eval;
use lus_core::ids::{Class, CtorId, GlobalId, Ix, Lvl, Mark, Name, TermId, TypeConId};
use lus_core::nat::BigUint;
use lus_core::print::print_open_term_hooked;
use lus_core::print::{Hooks, ModulePaths, PrintOptions, print_open_pair, print_open_term};
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::{Binder, FixKind, LendKind, Place, Role, Term, Unfold};
use lus_core::testing::{Arm, Builder, Memory};
use lus_core::value::{Env, Value};

/// What one snapshot file holds: a label and the text for each case.
#[derive(Default)]
struct Cases {
    out: String,
}

impl Cases {
    fn new() -> Self {
        Cases::default()
    }

    fn add(&mut self, label: &str, text: &str) {
        self.out.push_str("-- ");
        self.out.push_str(label);
        self.out.push('\n');
        self.out.push_str(text);
        self.out.push_str("\n\n");
    }

    fn check(&self, name: &str) {
        let path: PathBuf = lus_testkit::repo_root()
            .join("compiler/crates/lus_core/tests/snapshots/print")
            .join(format!("{name}.txt"));
        lus_testkit::snapshot(&path, &self.out);
    }
}

/// The pieces of `prelude.lus` that the cases below are written against.
struct Prelude {
    builder: Builder,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    eq: TypeConId,
    refl: CtorId,
    le: TypeConId,
    le_refl: CtorId,
    le_step: CtorId,
    list: TypeConId,
    nil: CtorId,
    cons: CtorId,
    add: GlobalId,
}

impl Prelude {
    /// Declares the types and the globals, with the telescopes `prelude.lus`
    /// gives them.
    fn new() -> Self {
        let mut builder = Builder::new();

        // Nat = type Nat { zero; succ(* pred: Nat); };
        let nat = builder.declare_type("Nat", &[], &[]);
        let nat_ty = builder.type_con(nat);
        let zero = builder.declare_ctor(nat, "zero", &[], &[]);
        let pred = builder.binder(Mark::Many, "pred", nat_ty);
        let succ = builder.declare_ctor(nat, "succ", &[pred], &[]);

        // Eq = type Eq(T: Type, left: T, right: T) { refl: Eq(T, left, left); };
        // `T` and `left` are the same in the result, so they are parameters,
        // and `right` is the index.
        let sort = builder.sort();
        let t_param = builder.erased("T", sort);
        let t_var = builder.var(0);
        let left = builder.erased("left", t_var);
        let t_again = builder.var(1);
        let right = builder.erased("right", t_again);
        let eq = builder.declare_type("Eq", &[t_param, left], &[right]);
        // refl: Eq(T, left, left), under the parameters.
        let left_in_result = builder.var(0);
        let refl = builder.declare_ctor(eq, "refl", &[], &[left_in_result]);

        // Le = type Le(m: Nat, n: Nat) { le_refl: Le(m, m);
        //                                le_step(k: Nat, rest: Le(m, k)): Le(m, succ(k)); };
        let m_param = builder.erased("m", nat_ty);
        let n_index = builder.erased("n", nat_ty);
        let le = builder.declare_type("Le", &[m_param], &[n_index]);
        let m_in_result = builder.var(0);
        let le_refl = builder.declare_ctor(le, "le_refl", &[], &[m_in_result]);
        // The fields are under the parameter `m`, so `m` is index 1 under `k`.
        // `k` is mentioned by `rest`, so it is implicit: `le_step(rest, k: k)`.
        let k_field = builder.implicit(Mark::Erased, "k", nat_ty);
        let le_head = builder.type_con(le);
        let m_under_k = builder.var(1);
        let k_under_k = builder.var(0);
        let le_m_k = builder.app(le_head, &[m_under_k, k_under_k]);
        let rest_field = builder.erased("rest", le_m_k);
        // Le(m, succ(k)), under `m`, `k` and `rest`.
        let succ_head = builder.ctor(succ);
        let k_in_result = builder.var(1);
        let succ_k = builder.app(succ_head, &[k_in_result]);
        let le_step = builder.declare_ctor(le, "le_step", &[k_field, rest_field], &[succ_k]);

        // List = type List(T: Type) { nil; cons(1 head: T, 1 tail: List(T)); };
        let sort = builder.sort();
        let t_of_list = builder.erased("T", sort);
        let list = builder.declare_type("List", &[t_of_list], &[]);
        let nil = builder.declare_ctor(list, "nil", &[], &[]);
        let t_under_list = builder.var(0);
        let head = builder.binder(Mark::One, "head", t_under_list);
        let list_head = builder.type_con(list);
        let t_under_head = builder.var(1);
        let list_t = builder.app(list_head, &[t_under_head]);
        let tail = builder.binder(Mark::One, "tail", list_t);
        let cons = builder.declare_ctor(list, "cons", &[head, tail], &[]);

        // add: function (* a: Nat, * b: Nat) -> Nat
        let a_binder = builder.binder(Mark::Many, "a", nat_ty);
        let b_binder = builder.binder(Mark::Many, "b", nat_ty);
        let add_ty = builder.pi(&[a_binder, b_binder], nat_ty);
        let add_body = add_of_the_prelude(&mut builder, nat, zero, succ, nat_ty);
        let add = builder.define("add", add_ty, add_body);

        Prelude {
            builder,
            nat,
            zero,
            succ,
            eq,
            refl,
            le,
            le_refl,
            le_step,
            list,
            nil,
            cons,
            add,
        }
    }
}

/// `add` as `prelude.lus` writes it. It is its own function because the de
/// Bruijn indices only make sense read together.
fn add_of_the_prelude(
    b: &mut Builder,
    nat: TypeConId,
    zero: CtorId,
    succ: CtorId,
    nat_ty: TermId,
) -> TermId {
    // Inside the body the scope is [a, b, add], so `add` is 0, `b` is 1 and
    // `a` is 2: the function comes last.
    let a = b.binder(Mark::Many, "a", nat_ty);
    let bb = b.binder(Mark::Many, "b", nat_ty);
    let scrutinee = b.var(2);
    // zero => b
    let zero_body = b.var(1);
    // succ(pred) => succ(add(pred, b)); the scope is [a, b, add, pred].
    let self_call = b.var(1);
    let pred = b.var(0);
    let b_in_branch = b.var(2);
    let recursive = b.app(self_call, &[pred, b_in_branch]);
    let succ_head = b.ctor(succ);
    let succ_body = b.app(succ_head, &[recursive]);
    let body = b.match_on(
        scrutinee,
        nat,
        nat_ty,
        &[(zero, zero_body), (succ, succ_body)],
    );
    b.fix("add", &[a, bb], nat_ty, body, Unfold::Transparent)
}

#[test]
fn every_atom_prints() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let mut cases = Cases::new();

    let term = b.var(0);
    cases.add("a variable with no binder above it", &b.print(term));

    let term = b.global(prelude.add);
    cases.add("a global", &b.print(term));

    let term = b.type_con(prelude.nat);
    cases.add("a type former with no parameter", &b.print(term));

    let term = b.ctor(prelude.zero);
    cases.add("a constructor with no field", &b.print(term));

    let term = b.meta(0);
    cases.add("the first unknown", &b.print(term));

    let term = b.meta(12);
    cases.add("an unknown further on", &b.print(term));

    let term = b.sort();
    cases.add("a sort", &b.print(term));

    let term = b.nat_lit(3);
    cases.add("a closed natural number", &b.print(term));

    let term = b.big_nat_lit(BigUint::from(1u32) << 64);
    cases.add("a natural number past 2^64", &b.print(term));

    let term = b.u64_lit(18_446_744_073_709_551_615);
    cases.add("a machine integer", &b.print(term));

    let term = b.str_lit("hello\n\tworld \"quoted\" \\ done");
    cases.add("a string with escapes", &b.print(term));

    let term = b.str_lit("");
    cases.add("the empty string", &b.print(term));

    cases.check("atoms");
}

#[test]
fn functions_print() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let mut cases = Cases::new();
    let nat_ty = b.type_con(prelude.nat);

    // function (* a: Nat, * b: Nat) -> Nat
    let a = b.binder(Mark::Many, "a", nat_ty);
    let bb = b.binder(Mark::Many, "b", nat_ty);
    let term = b.pi(&[a, bb], nat_ty);
    cases.add("a function type", &b.print(term));

    // function (proof: P) -> Empty, with the marks of the three kinds.
    let sort = b.sort();
    let erased = b.erased("proof", sort);
    let owned = b.binder(Mark::One, "value", nat_ty);
    let copyable = b.binder(Mark::Many, "index", nat_ty);
    let term = b.pi(&[erased, owned, copyable], nat_ty);
    cases.add("every mark on a binder", &b.print(term));

    // function () -> Nat: a function with no parameter at all.
    let term = b.pi(&[], nat_ty);
    cases.add("a function type with no parameter", &b.print(term));

    // A telescope where a later binder reads an earlier one.
    let sort = b.sort();
    let t = b.erased("T", sort);
    let t_var = b.var(0);
    let items = b.binder(Mark::Many, "items", t_var);
    let t_result = b.var(1);
    let term = b.pi(&[t, items], t_result);
    cases.add("a dependent function type", &b.print(term));

    // function (* n: Nat) { succ(n); }
    let n = b.binder(Mark::Many, "n", nat_ty);
    let n_var = b.var(0);
    let succ_head = b.ctor(prelude.succ);
    let body = b.app(succ_head, &[n_var]);
    let term = b.lam(&[n], body);
    cases.add("a lambda", &b.print(term));

    // A call of a global.
    let add = b.global(prelude.add);
    let one = b.nat_lit(1);
    let two = b.nat_lit(2);
    let term = b.app(add, &[one, two]);
    cases.add("a call", &b.print(term));

    // A parameter of function type, called in the body. Its implicit
    // parameter is left out too, as `below(less)` is in `lang.md` 2.8.
    let sort = b.sort();
    let t = b.implicit(Mark::Erased, "T", sort);
    let t_var = b.var(0);
    let x = b.binder(Mark::Many, "x", t_var);
    let t_result = b.var(1);
    let f_ty = b.pi(&[t, x], t_result);
    let f = b.binder(Mark::Many, "f", f_ty);
    let f_var = b.var(0);
    let three = b.nat_lit(3);
    let body = b.app(f_var, &[nat_ty, three]);
    let term = b.lam(&[f], body);
    cases.add("a call of a parameter of function type", &b.print(term));
    cases.add(
        "the same call with every argument",
        &b.print_with(term, PrintOptions::verbose()),
    );

    // A call of a lambda needs the lambda in parentheses.
    let n = b.binder(Mark::Many, "n", nat_ty);
    let n_var = b.var(0);
    let identity = b.lam(&[n], n_var);
    let three = b.nat_lit(3);
    let term = b.app(identity, &[three]);
    cases.add("a call of a lambda", &b.print(term));

    // A global with no explicit parameter keeps its parentheses.
    let unit_ty = b.pi(&[], nat_ty);
    let le_zero = b.define("le_zero", unit_ty, nat_ty);
    let head = b.global(le_zero);
    let term = b.app(head, &[]);
    cases.add("a call with no argument", &b.print(term));

    // add, as `prelude.lus` writes it.
    let term = add_of_the_prelude(b, prelude.nat, prelude.zero, prelude.succ, nat_ty);
    cases.add("add, a local function that calls itself", &b.print(term));

    // A loop, which is the same node with another kind.
    // The body stands under the binder and then the loop itself, so the loop
    // is index 0 and its binder is index 1.
    let state = b.binder(Mark::Many, "lower", nat_ty);
    let lower = b.var(1);
    let go = b.var(0);
    let again = b.app(go, &[lower]);
    let term = b.fix_of_kind(
        "search",
        FixKind::Loop,
        &[state],
        nat_ty,
        again,
        Unfold::Transparent,
    );
    cases.add("a loop", &b.print(term));

    // A loop with no end, which is what `unbounded` says.
    let state = b.binder(Mark::Many, "world", nat_ty);
    let world = b.var(1);
    let go = b.var(0);
    let again = b.app(go, &[world]);
    let term = b.fix_of_kind(
        "spin",
        FixKind::Loop,
        &[state],
        nat_ty,
        again,
        Unfold::Opaque,
    );
    cases.add("an unbounded loop", &b.print(term));

    cases.check("functions");
}

#[test]
fn data_prints() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let mut cases = Cases::new();
    let nat_ty = b.type_con(prelude.nat);

    // { x: Nat = 3; succ(x); }
    let three = b.nat_lit(3);
    let x = b.var(0);
    let succ_head = b.ctor(prelude.succ);
    let body = b.app(succ_head, &[x]);
    let term = b.let_in("x", nat_ty, three, body);
    cases.add("a transparent binding", &b.print(term));

    // A tuple type whose fields stand alone.
    let first = b.binder(Mark::Many, "first", nat_ty);
    let second = b.binder(Mark::Many, "second", nat_ty);
    let term = b.tuple_ty(&[first, second]);
    cases.add("a tuple type", &b.print(term));

    // A tuple type with its class written in front of it.
    let first = b.binder(Mark::Many, "first", nat_ty);
    let second = b.binder(Mark::Many, "second", nat_ty);
    let term = b.tuple_ty_of(&[first, second], Some(Class::Zero));
    cases.add("a tuple type with a written class", &b.print(term));

    // A later field mentions an earlier one bare, as the source writes it
    // (`lang.md` 2.13).
    let stored = b.erased("stored", nat_ty);
    let got = b.binder(Mark::One, "got", nat_ty);
    let eq_head = b.type_con(prelude.eq);
    let got_var = b.var(0);
    let stored_var = b.var(1);
    let same_ty = b.app(eq_head, &[nat_ty, got_var, stored_var]);
    let same = b.erased("same", same_ty);
    let tuple_ty = b.tuple_ty(&[got, same]);
    let term = b.pi(&[stored], tuple_ty);
    cases.add(
        "a tuple type whose field names an earlier one",
        &b.print(term),
    );

    // (1, 2), which carries its type and does not write it.
    let first = b.binder(Mark::Many, "first", nat_ty);
    let second = b.binder(Mark::Many, "second", nat_ty);
    let pair_ty = b.tuple_ty(&[first, second]);
    let one = b.nat_lit(1);
    let two = b.nat_lit(2);
    let term = b.tuple(pair_ty, &[one, two]);
    cases.add("a tuple value", &b.print(term));

    // A tuple with an implicit field, which is left out as in a call. It is
    // the `(opened, content, others: others)` of `lang.md` 2.13.
    let others = b.implicit(Mark::Erased, "others", nat_ty);
    let opened = b.binder(Mark::One, "opened", nat_ty);
    let content = b.binder(Mark::One, "content", nat_ty);
    let opened_ty = b.tuple_ty(&[others, opened, content]);
    let proof = b.meta(7);
    let three = b.nat_lit(3);
    let four = b.nat_lit(4);
    let term = b.tuple(opened_ty, &[proof, three, four]);
    cases.add("a tuple with an implicit field", &b.print(term));
    cases.add(
        "the same tuple with every field",
        &b.print_with(term, PrintOptions::verbose()),
    );

    // pair.first.second under a binder: a projection writes the name.
    let first = b.binder(Mark::Many, "first", nat_ty);
    let second = b.binder(Mark::Many, "second", nat_ty);
    let pair_ty = b.tuple_ty(&[first, second]);
    let pair = b.binder(Mark::Many, "pair", pair_ty);
    let pair_var = b.var(0);
    let one_deep = b.proj(pair_var, 0, "first");
    let two_deep = b.proj(one_deep, 1, "second");
    let term = b.lam(&[pair], two_deep);
    cases.add("a projection of a projection", &b.print(term));

    // A projection of a call, and one of a lambda, which needs parentheses.
    let add = b.global(prelude.add);
    let one = b.nat_lit(1);
    let call = b.app(add, &[one, one]);
    let term = b.proj(call, 2, "perm");
    cases.add("a projection of a call", &b.print(term));

    let n = b.binder(Mark::Many, "n", nat_ty);
    let n_var = b.var(0);
    let identity = b.lam(&[n], n_var);
    let term = b.proj(identity, 0, "len");
    cases.add("a projection of a lambda", &b.print(term));

    // match n { zero => zero, succ(pred) => pred, }
    let n = b.binder(Mark::Many, "n", nat_ty);
    let scrutinee = b.var(0);
    let zero_head = b.ctor(prelude.zero);
    let pred = b.var(0);
    let body = b.match_on(
        scrutinee,
        prelude.nat,
        nat_ty,
        &[(prelude.zero, zero_head), (prelude.succ, pred)],
    );
    let term = b.lam(&[n], body);
    cases.add("a match on a constructor", &b.print(term));

    // A match with no branch: `match in_bounds { }` of `sub_succ`.
    let le_head = b.type_con(prelude.le);
    let zero_head = b.ctor(prelude.zero);
    let le_ty = b.app(le_head, &[zero_head, zero_head]);
    let in_bounds = b.erased("in_bounds", le_ty);
    let scrutinee = b.var(0);
    let body = b.match_on(scrutinee, prelude.le, nat_ty, &[]);
    let term = b.lam(&[in_bounds], body);
    cases.add("a match with no branch", &b.print(term));

    // A branch whose constructor has an implicit field: le_step binds `k` and
    // `rest`, and `k` is bound by name.
    let le_head = b.type_con(prelude.le);
    let zero_head = b.ctor(prelude.zero);
    let le_ty = b.app(le_head, &[zero_head, zero_head]);
    let le_binder = b.erased("le", le_ty);
    let scrutinee = b.var(0);
    let le_refl_head = b.ctor(prelude.le_refl);
    let rest = b.var(0);
    let body = b.match_on(
        scrutinee,
        prelude.le,
        nat_ty,
        &[(prelude.le_refl, le_refl_head), (prelude.le_step, rest)],
    );
    let term = b.lam(&[le_binder], body);
    cases.add("a match whose branch binds fields", &b.print(term));

    // The names the source wrote win over the declared field names: `add` of
    // the prelude writes `succ(a1)`, not `succ(pred)`.
    let n = b.binder(Mark::Many, "n", nat_ty);
    let scrutinee = b.var(0);
    let zero_head = b.ctor(prelude.zero);
    let a1 = b.var(0);
    let body = b.match_full(
        scrutinee,
        Some(prelude.nat),
        "n",
        nat_ty,
        &[
            Arm {
                ctor: Some(prelude.zero),
                names: &[],
                body: zero_head,
            },
            Arm {
                ctor: Some(prelude.succ),
                names: &["a1"],
                body: a1,
            },
        ],
        None,
    );
    let term = b.lam(&[n], body);
    cases.add("a branch that names its own fields", &b.print(term));

    // A match on a tuple: no type former, one branch, every field bound. It
    // is what `(first, second) = pair;` becomes.
    let first = b.binder(Mark::Many, "first", nat_ty);
    let second = b.binder(Mark::Many, "second", nat_ty);
    let pair_ty = b.tuple_ty(&[first, second]);
    let pair = b.binder(Mark::Many, "pair", pair_ty);
    let scrutinee = b.var(0);
    let add = b.global(prelude.add);
    let first_var = b.var(1);
    let second_var = b.var(0);
    let sum = b.app(add, &[first_var, second_var]);
    let body = b.match_full(
        scrutinee,
        None,
        "pair",
        nat_ty,
        &[Arm {
            ctor: None,
            names: &["first", "second"],
            body: sum,
        }],
        None,
    );
    let term = b.lam(&[pair], body);
    cases.add("a match on a tuple", &b.print(term));

    // A match with a catch-all, which binds nothing.
    let n = b.binder(Mark::Many, "n", nat_ty);
    let scrutinee = b.var(0);
    let one = b.nat_lit(1);
    let zero_body = b.nat_lit(0);
    let body = b.match_full(
        scrutinee,
        Some(prelude.nat),
        "n",
        nat_ty,
        &[Arm {
            ctor: Some(prelude.zero),
            names: &[],
            body: zero_body,
        }],
        Some(one),
    );
    let term = b.lam(&[n], body);
    cases.add("a match with a catch-all", &b.print(term));

    cases.check("data");
}

#[test]
fn implicit_arguments_are_left_out() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let mut cases = Cases::new();
    let nat_ty = b.type_con(prelude.nat);
    let sort = b.sort();

    // nth: function (T: Type, * items: List(T), * index: Nat, in_bounds: Lt(...)) -> T
    // `T` is implicit; `in_bounds` is not mentioned later, so it is positional.
    let t = b.implicit(Mark::Erased, "T", sort);
    let list_head = b.type_con(prelude.list);
    let t_var = b.var(0);
    let list_t = b.app(list_head, &[t_var]);
    let items = b.binder(Mark::Many, "items", list_t);
    let index = b.binder(Mark::Many, "index", nat_ty);
    let in_bounds = b.erased("in_bounds", nat_ty);
    let t_result = b.var(3);
    let nth_ty = b.pi(&[t, items, index, in_bounds], t_result);
    let nth = b.define("nth", nth_ty, t_result);

    let head = b.global(nth);
    let the_list = b.str_lit("items");
    let the_index = b.nat_lit(2);
    let the_proof = b.meta(4);
    let call = b.app(head, &[nat_ty, the_list, the_index, the_proof]);
    cases.add("a call that leaves the implicit out", &b.print(call));
    cases.add(
        "the same call with every argument",
        &b.print_with(call, PrintOptions::verbose()),
    );

    // nil and cons take the parameter of List, which is never written.
    let nil_head = b.ctor(prelude.nil);
    let nil = b.app(nil_head, &[nat_ty]);
    cases.add("a constructor whose type has a parameter", &b.print(nil));
    cases.add(
        "the same constructor with every argument",
        &b.print_with(nil, PrintOptions::verbose()),
    );

    let cons_head = b.ctor(prelude.cons);
    let one = b.nat_lit(1);
    let cons = b.app(cons_head, &[nat_ty, one, nil]);
    cases.add("a constructor with fields", &b.print(cons));
    cases.add(
        "the same constructor with every argument",
        &b.print_with(cons, PrintOptions::verbose()),
    );

    // A type former shows every argument, implicit or not (lang.md 2.3).
    let list_head = b.type_con(prelude.list);
    let list_of_nat = b.app(list_head, &[nat_ty]);
    cases.add("a type former writes its parameters", &b.print(list_of_nat));

    // The motive of a match, which the surface only writes when it must. It
    // is under one binder, the scrutinee, and the match carries its name.
    let n = b.binder(Mark::Many, "n", nat_ty);
    let scrutinee = b.var(0);
    let zero_head = b.ctor(prelude.zero);
    let pred = b.var(0);
    // The motive mentions the scrutinee: `Le(zero, x)`.
    let le_head = b.type_con(prelude.le);
    let zero_in_motive = b.ctor(prelude.zero);
    let x = b.var(0);
    let motive = b.app(le_head, &[zero_in_motive, x]);
    let body = b.match_full(
        scrutinee,
        Some(prelude.nat),
        "x",
        motive,
        &[
            Arm {
                ctor: Some(prelude.zero),
                names: &[],
                body: zero_head,
            },
            Arm {
                ctor: Some(prelude.succ),
                names: &["pred"],
                body: pred,
            },
        ],
        None,
    );
    let term = b.lam(&[n], body);
    cases.add("a match without its motive", &b.print(term));
    cases.add(
        "the same match with its motive",
        &b.print_with(term, PrintOptions::verbose()),
    );

    cases.check("implicits");
}

#[test]
fn an_inner_binder_of_the_same_name_is_told_apart() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let mut cases = Cases::new();
    let nat_ty = b.type_con(prelude.nat);
    let add = b.global(prelude.add);

    // function (n: Nat) -> function (n: Nat) -> add(n, n)
    let outer = b.binder(Mark::Many, "n", nat_ty);
    let inner = b.binder(Mark::Many, "n", nat_ty);
    let innermost = b.var(0);
    let outermost = b.var(1);
    let sum = b.app(add, &[innermost, outermost]);
    let inner_pi = b.pi(&[inner], sum);
    let term = b.pi(&[outer], inner_pi);
    cases.add("one name hidden once", &b.print(term));

    // Three binders of one name, each reached in turn.
    let first = b.binder(Mark::Many, "n", nat_ty);
    let second = b.binder(Mark::Many, "n", nat_ty);
    let third = b.binder(Mark::Many, "n", nat_ty);
    let zero = b.var(0);
    let one = b.var(1);
    let two = b.var(2);
    let inner_sum = b.app(add, &[one, two]);
    let sum = b.app(add, &[zero, inner_sum]);
    let term = b.pi(&[first, second, third], sum);
    cases.add("one name hidden twice, in one telescope", &b.print(term));

    // A binding inside a lambda of the same name.
    let x = b.binder(Mark::Many, "x", nat_ty);
    let outer_x = b.var(0);
    let inner_x = b.var(0);
    let outer_again = b.var(1);
    let sum = b.app(add, &[inner_x, outer_again]);
    let binding = b.let_in("x", nat_ty, outer_x, sum);
    let term = b.lam(&[x], binding);
    cases.add("a binding that hides a parameter", &b.print(term));

    // A branch field of the same name as a parameter.
    let pred = b.binder(Mark::Many, "pred", nat_ty);
    let scrutinee = b.var(0);
    let zero_head = b.ctor(prelude.zero);
    let field = b.var(0);
    let parameter = b.var(1);
    let sum = b.app(add, &[field, parameter]);
    let body = b.match_on(
        scrutinee,
        prelude.nat,
        nat_ty,
        &[(prelude.zero, zero_head), (prelude.succ, sum)],
    );
    let term = b.lam(&[pred], body);
    cases.add("a field that hides a parameter", &b.print(term));

    cases.check("shadowing");
}

#[test]
fn terms_of_the_prelude_print() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let mut cases = Cases::new();
    let nat_ty = b.type_con(prelude.nat);
    let sort = b.sort();

    // sym: function (T: Type, a: T, b: T, eq: Eq(T, a, b)) -> Eq(T, b, a)
    let t = b.implicit(Mark::Erased, "T", sort);
    let t_var = b.var(0);
    let a = b.implicit(Mark::Erased, "a", t_var);
    let t_var = b.var(1);
    let bee = b.implicit(Mark::Erased, "b", t_var);
    let eq_head = b.type_con(prelude.eq);
    let t_var = b.var(2);
    let a_var = b.var(1);
    let b_var = b.var(0);
    let eq_ty = b.app(eq_head, &[t_var, a_var, b_var]);
    let eq_binder = b.erased("eq", eq_ty);
    let eq_head = b.type_con(prelude.eq);
    let t_var = b.var(3);
    let b_var = b.var(1);
    let a_var = b.var(2);
    let result = b.app(eq_head, &[t_var, b_var, a_var]);
    let sym_ty = b.pi(&[t, a, bee, eq_binder], result);
    cases.add("the type of sym", &b.print(sym_ty));

    // A call of sym leaves T, a and b out: sym(proof).
    let sym = b.define("sym", sym_ty, sym_ty);
    let head = b.global(sym);
    let proof = b.meta(1);
    let call = b.app(head, &[nat_ty, nat_ty, nat_ty, proof]);
    cases.add("a call of sym", &b.print(call));
    cases.add(
        "the same call with every argument",
        &b.print_with(call, PrintOptions::verbose()),
    );

    // sym itself: function (eq: Eq(Nat, zero, zero)) { match eq { refl => refl, }; }
    let eq_head = b.type_con(prelude.eq);
    let zero_head = b.ctor(prelude.zero);
    let eq_of_nat = b.app(eq_head, &[nat_ty, zero_head, zero_head]);
    let eq_binder = b.erased("eq", eq_of_nat);
    let scrutinee = b.var(0);
    let refl_head = b.ctor(prelude.refl);
    let body = b.match_on(scrutinee, prelude.eq, nat_ty, &[(prelude.refl, refl_head)]);
    let term = b.lam(&[eq_binder], body);
    cases.add("the body of sym", &b.print(term));

    // add, as prelude.lus writes it.
    let add_body = add_of_the_prelude(b, prelude.nat, prelude.zero, prelude.succ, nat_ty);
    cases.add("add", &b.print(add_body));

    // Lt = function (m: Nat, n: Nat) -> Type { Le(succ(m), n); }
    let m = b.erased("m", nat_ty);
    let n = b.erased("n", nat_ty);
    let le_head = b.type_con(prelude.le);
    let succ_head = b.ctor(prelude.succ);
    let m_var = b.var(1);
    let succ_m = b.app(succ_head, &[m_var]);
    let n_var = b.var(0);
    let body = b.app(le_head, &[succ_m, n_var]);
    let lt = b.lam(&[m, n], body);
    cases.add("Lt", &b.print(lt));

    // le_succ_both's body: match le { le_refl => le_refl,
    //                                 le_step(rest, k: k) => le_step(rest, k: k), }
    // Every argument is in the core term, the parameter `m` of Le included.
    let le_head = b.type_con(prelude.le);
    let zero_head = b.ctor(prelude.zero);
    let le_ty = b.app(le_head, &[zero_head, zero_head]);
    let le_binder = b.erased("le", le_ty);
    let scrutinee = b.var(0);
    let le_refl_head = b.ctor(prelude.le_refl);
    let le_step_head = b.ctor(prelude.le_step);
    // In the branch the scope is [le, k, rest].
    let m = b.ctor(prelude.zero);
    let k = b.var(1);
    let rest = b.var(0);
    let step = b.app(le_step_head, &[m, k, rest]);
    let body = b.match_on(
        scrutinee,
        prelude.le,
        nat_ty,
        &[(prelude.le_refl, le_refl_head), (prelude.le_step, step)],
    );
    let term = b.lam(&[le_binder], body);
    cases.add("a match on Le", &b.print(term));

    // length, which calls itself over a list.
    let list_head = b.type_con(prelude.list);
    let sort = b.sort();
    let t = b.implicit(Mark::Erased, "T", sort);
    let t_var = b.var(0);
    let list_t = b.app(list_head, &[t_var]);
    let items = b.binder(Mark::Many, "items", list_t);
    let length_ty = b.pi(&[t, items], nat_ty);
    // match items { nil => zero, cons(head, tail) => succ(length(tail)), }
    // Inside the body the scope is [T, items, length].
    let scrutinee = b.var(1);
    let zero_head = b.ctor(prelude.zero);
    // In the cons branch the scope is [T, items, length, head, tail].
    let self_call = b.var(2);
    let t_in_branch = b.var(4);
    let tail = b.var(0);
    let recursive = b.app(self_call, &[t_in_branch, tail]);
    let succ_head = b.ctor(prelude.succ);
    let cons_body = b.app(succ_head, &[recursive]);
    let body = b.match_on(
        scrutinee,
        prelude.list,
        nat_ty,
        &[(prelude.nil, zero_head), (prelude.cons, cons_body)],
    );
    let length = b.fix("length", &[t, items], nat_ty, body, Unfold::Transparent);
    cases.add("length", &b.print(length));
    cases.add(
        "length with every argument",
        &b.print_with(length, PrintOptions::verbose()),
    );
    let _ = length_ty;

    cases.check("prelude");
}

#[test]
fn the_binders_of_a_local_function_are_not_under_it() {
    // The telescope and the result of a `Fix` stand where the `Fix`
    // does, and only its body is under the function. So under a binder `T`,
    // the type of a parameter that is index 0 is `T` and not the function's
    // own name.
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let sort = b.sort();
    let t = b.erased("T", sort);
    // Inside the telescope the scope is [T].
    let t_var = b.var(0);
    let x = b.binder(Mark::Many, "x", t_var);
    // The result stands under [T, x].
    let result = b.var(1);
    // The body stands under [T, x, again], so `x` is index 1.
    let body = b.var(1);
    let fix = b.fix("again", &[x], result, body, Unfold::Transparent);
    let term = b.lam(&[t], fix);
    assert_eq!(
        b.print(term),
        "function (T: 0 Type) { function again(x: T) -> T { x; }; }"
    );
}

#[test]
fn a_local_function_whose_name_one_of_its_binders_hides() {
    // The self name is read once the binders are in scope, because the body is
    // under them both and the binder is the nearer one.
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let nat_ty = b.type_con(prelude.nat);
    let same = b.binder(Mark::Many, "again", nat_ty);
    // In the body the scope is [again (the binder), again (the function)].
    let itself = b.var(0);
    let argument = b.var(1);
    let body = b.app(itself, &[argument]);
    let term = b.fix("again", &[same], nat_ty, body, Unfold::Transparent);
    assert_eq!(
        b.print(term),
        "function again'1(again: Nat) -> Nat { again'1(again); }"
    );
}

/// Writes `term` under `scope`, the names of the variables of its context,
/// outermost first, with the names the builder interned.
fn print_under(b: &mut Builder, scope: &[&str], term: TermId) -> String {
    let names: Vec<Name> = scope.iter().map(|text| b.name(text)).collect();
    print_open_term(
        &b.store,
        &b.signature,
        &|name| b.text(name),
        &names,
        term,
        PrintOptions::default(),
    )
}

#[test]
fn a_free_variable_takes_its_name_from_the_context() {
    // What LUS2001 shows: a type whose variables are the locals of the place,
    // not binders of the term. `Vec(T, items)` with both free.
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let sort = b.sort();
    let t_param = b.erased("T", sort);
    let list_head = b.type_con(prelude.list);
    let t_under_list = b.var(0);
    let list_t = b.app(list_head, &[t_under_list]);
    let items_param = b.erased("items", list_t);
    let vec = b.declare_type("Vec", &[t_param, items_param], &[]);
    let head = b.type_con(vec);
    // The context is [T, items], so `items` is index 0 and `T` is index 1.
    let items = b.var(0);
    let t = b.var(1);
    let term = b.app(head, &[t, items]);
    assert_eq!(print_under(b, &["T", "items"], term), "Vec(T, items)");
    // With no context the same term has nothing to name them with.
    assert_eq!(b.print(term), "Vec(#1, #0)");
}

#[test]
fn a_binder_of_the_term_shifts_the_free_variables() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let nat_ty = b.type_con(prelude.nat);
    let add = b.global(prelude.add);
    let x = b.binder(Mark::Many, "x", nat_ty);
    // Under the binder the scope is [n, x], so `x` is 0 and the free `n` is 1.
    let x_var = b.var(0);
    let n = b.var(1);
    let body = b.app(add, &[x_var, n]);
    let term = b.lam(&[x], body);
    assert_eq!(
        print_under(b, &["n"], term),
        "function (x: Nat) { add(x, n); }"
    );
}

#[test]
fn a_call_of_a_context_variable_shows_every_argument() {
    // A scope entry carries no telescope, so the printer knows nothing about
    // which of its parameters a caller would leave out.
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let nat_ty = b.type_con(prelude.nat);
    let f = b.var(0);
    let one = b.nat_lit(1);
    let term = b.app(f, &[nat_ty, one]);
    assert_eq!(print_under(b, &["f"], term), "f(Nat, 1)");
}

#[test]
fn a_variable_past_the_context_keeps_its_index() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    // A context of two, and an index that reaches well past both.
    let term = b.var(5);
    assert_eq!(print_under(b, &["T", "items"], term), "#5");
    // The one just past the end is the first with no name.
    let term = b.var(2);
    assert_eq!(print_under(b, &["T", "items"], term), "#2");
    let term = b.var(1);
    assert_eq!(print_under(b, &["T", "items"], term), "T");
}

#[test]
fn a_binder_that_hides_a_context_name_is_told_apart() {
    // The rule between two binders holds between a binder and the context.
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let nat_ty = b.type_con(prelude.nat);
    let add = b.global(prelude.add);
    let n = b.binder(Mark::Many, "n", nat_ty);
    // Under the binder the scope is [n (of the context), n (of the term)].
    let inner = b.var(0);
    let outer = b.var(1);
    let body = b.app(add, &[inner, outer]);
    let term = b.lam(&[n], body);
    assert_eq!(
        print_under(b, &["n"], term),
        "function (n'1: Nat) { add(n'1, n); }"
    );
}

#[test]
fn two_context_variables_of_one_name_are_told_apart() {
    // `world = puts(world, text);` leaves both in the context. They are two
    // variables, so they may not print the same, and at that place of the
    // source the plain `world` is the one the rebind made: the innermost.
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let add = b.global(prelude.add);
    let inner = b.var(0);
    let outer = b.var(1);
    // The old world first, then the new one.
    let term = b.app(add, &[outer, inner]);
    assert_eq!(
        print_under(b, &["world", "world"], term),
        "add(world'1, world)"
    );
}

#[test]
fn three_context_variables_of_one_name_count_outward() {
    // Two rebinds. The innermost keeps the name and the marks grow outward,
    // so the oldest world is the one with the largest number.
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let add = b.global(prelude.add);
    let inner = b.var(0);
    let middle = b.var(1);
    let outer = b.var(2);
    let rest = b.app(add, &[middle, inner]);
    let term = b.app(add, &[outer, rest]);
    assert_eq!(
        print_under(b, &["world", "world", "world"], term),
        "add(world'2, add(world'1, world))"
    );
}

#[test]
fn a_mark_of_the_context_does_not_take_another_name() {
    // The marks of the outer entries may not collide with each other or with
    // a plain name, whatever order the names come in.
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let add = b.global(prelude.add);
    let third = b.var(0);
    let second = b.var(1);
    let first = b.var(2);
    let rest = b.app(add, &[second, third]);
    let term = b.app(add, &[first, rest]);
    // `heap` sits between the two `world`s and keeps its own name.
    assert_eq!(
        print_under(b, &["world", "heap", "world"], term),
        "add(world'1, add(heap, world))"
    );
}

// ---- calls as the source writes them (`lang.md` 2.3) -------------------------

/// A binder with the role and the default a call reads.
fn with_role(binder: Binder, role: Role, default: Option<TermId>) -> Binder {
    Binder {
        role,
        implicit: role == Role::Implicit,
        default,
        ..binder
    }
}

/// `Vec = type (T: * Type, items: List(T))`, whose `T` occurs in the type of
/// `items` and so is implicit.
fn declare_vec(prelude: &mut Prelude) -> TypeConId {
    let b = &mut prelude.builder;
    let sort = b.sort();
    let t_param = b.implicit(Mark::Erased, "T", sort);
    let list_head = b.type_con(prelude.list);
    let t_under_list = b.var(0);
    let list_t = b.app(list_head, &[t_under_list]);
    let items_param = b.erased("items", list_t);
    b.declare_type("Vec", &[t_param, items_param], &[])
}

#[test]
fn a_type_former_leaves_its_implicit_parameters_out() {
    let mut prelude = Prelude::new();
    let vec = declare_vec(&mut prelude);
    let b = &mut prelude.builder;
    let head = b.type_con(vec);
    let nat_ty = b.type_con(prelude.nat);
    let items = b.var(0);
    let term = b.app(head, &[nat_ty, items]);
    assert_eq!(print_under(b, &["items"], term), "Vec(items)");
    // The dump shows everything the term holds.
    let names = vec![b.name("items")];
    let shown = print_open_term(
        &b.store,
        &b.signature,
        &|name| b.text(name),
        &names,
        term,
        PrintOptions::verbose(),
    );
    assert_eq!(shown, "Vec(Nat, items)");
}

/// `Ptr = type (T: * Type, id: Nat = heap, whole: Nat = id)`: two defaulted
/// binders, the second one's default under the first.
fn declare_ptr(prelude: &mut Prelude) -> (TypeConId, GlobalId, GlobalId) {
    let b = &mut prelude.builder;
    let nat_ty = b.type_con(prelude.nat);
    let heap = b.declare("heap", nat_ty);
    let other = b.declare("other", nat_ty);
    let sort = b.sort();
    let t_param = b.erased("T", sort);
    let heap_term = b.global(heap);
    let id_binder = b.erased("id", nat_ty);
    let id_param = with_role(id_binder, Role::Defaulted, Some(heap_term));
    let id_var = b.var(0);
    let whole_binder = b.erased("whole", nat_ty);
    let whole_param = with_role(whole_binder, Role::Defaulted, Some(id_var));
    let ptr = b.declare_type("Ptr", &[t_param, id_param, whole_param], &[]);
    (ptr, heap, other)
}

#[test]
fn a_default_that_stands_is_left_out_and_every_later_entry_is_named() {
    let mut prelude = Prelude::new();
    let (ptr, heap, other) = declare_ptr(&mut prelude);
    let b = &mut prelude.builder;
    let head = b.type_con(ptr);
    let nat_ty = b.type_con(prelude.nat);
    let heap = b.global(heap);
    let other = b.global(other);
    let mut cases = Vec::new();
    for (id, whole) in [(heap, heap), (other, other), (other, heap), (heap, other)] {
        let term = b.app(head, &[nat_ty, id, whole]);
        cases.push(b.print(term));
    }
    assert_eq!(
        cases,
        vec![
            // Both are their defaults.
            "Ptr(Nat)",
            // `whole` is its default, which is `id` whatever `id` is.
            "Ptr(Nat, other)",
            // `whole` is not `id`, and `id` is written, so `whole` is by
            // position.
            "Ptr(Nat, other, heap)",
            // `id` is left out, so `whole` comes by name.
            "Ptr(Nat, whole = other)",
        ]
    );
}

#[test]
fn a_key_binder_is_written_with_const_before_its_type() {
    // `Const` is a type former (`lang.md` 2.15): the key stands at the head
    // of its type, after the class of its binder.
    let mut prelude = Prelude::new();
    let nat = prelude.nat;
    let b = &mut prelude.builder;
    let nat_ty = b.type_con(nat);
    let n = b.binder(Mark::Many, "n", nat_ty);
    let n = Binder { key: true, ..n };
    let x = b.binder(Mark::Many, "x", nat_ty);
    let ty = b.pi(&[n, x], nat_ty);
    assert_eq!(b.print(ty), "function (n: const Nat, x: Nat) -> Nat");
}

#[test]
fn a_named_argument_is_written_by_name_and_a_variable_of_its_name_is_a_pun() {
    let mut prelude = Prelude::new();
    let b = &mut prelude.builder;
    let nat_ty = b.type_con(prelude.nat);
    let vector_binder = b.binder(Mark::Many, "vector", nat_ty);
    let vector = with_role(vector_binder, Role::Named, None);
    let index_binder = b.binder(Mark::Many, "index", nat_ty);
    let index = with_role(index_binder, Role::Named, None);
    let get_ty = b.pi(&[vector, index], nat_ty);
    let get = b.declare("get", get_ty);
    let head = b.global(get);
    let vector_var = b.var(0);
    let one = b.nat_lit(1);
    let term = b.app(head, &[vector_var, one]);
    assert_eq!(print_under(b, &["vector"], term), "get(vector, index = 1)");
    assert_eq!(print_under(b, &["v"], term), "get(vector = v, index = 1)");
}

/// The modules of a test: the type former `Vec` and the global `push` come
/// from the module `vec`, and nothing else is written behind one.
struct VecModule {
    vec: TypeConId,
    push: GlobalId,
}

impl ModulePaths for VecModule {
    fn of_global(&self, id: GlobalId) -> Option<String> {
        (id == self.push).then(|| "vec".to_string())
    }

    fn of_type_con(&self, id: TypeConId) -> Option<String> {
        (id == self.vec).then(|| "vec".to_string())
    }
}

#[test]
fn a_definition_of_another_module_is_written_behind_its_module() {
    let mut prelude = Prelude::new();
    let vec = declare_vec(&mut prelude);
    let b = &mut prelude.builder;
    let nat_ty = b.type_con(prelude.nat);
    let push = b.declare("push", nat_ty);
    // `Vec = vec.Vec;` in the file: a renaming, written as what it renames.
    let vec_head = b.type_con(vec);
    let sort = b.sort();
    let renaming = b.define("Vec", sort, vec_head);
    let modules = VecModule { vec, push };
    let hooks = Hooks {
        modules: &modules,
        ..Hooks::none()
    };
    let items = b.var(0);
    let through = b.global(renaming);
    let push_term = b.global(push);
    let add_term = b.global(prelude.add);
    let direct = b.app(vec_head, &[nat_ty, items]);
    let renamed = b.app(through, &[nat_ty, items]);
    let names = vec![b.name("items")];
    let print = |term: TermId| {
        print_open_term_hooked(
            &b.store,
            &b.signature,
            &|name| b.text(name),
            &names,
            term,
            PrintOptions::default(),
            hooks,
        )
    };
    assert_eq!(print(direct), "vec.Vec(items)");
    assert_eq!(print(through), "vec.Vec");
    assert_eq!(print(push_term), "vec.push");
    // A name of the file itself is written bare.
    assert_eq!(print(add_term), "add");
    // With no hook every name is bare, which is what a dump writes.
    assert_eq!(print_under(b, &["items"], renamed), "Vec(Nat, items)");
}

#[test]
fn a_mismatch_that_reads_the_same_names_the_first_argument_that_differs() {
    let mut prelude = Prelude::new();
    let vec = declare_vec(&mut prelude);
    let b = &mut prelude.builder;
    let unit = b.declare_type("Unit", &[], &[]);
    let unit_ty = b.type_con(unit);
    let nat_ty = b.type_con(prelude.nat);
    let head = b.type_con(vec);
    let items = b.var(0);
    let left = b.app(head, &[nat_ty, items]);
    let right = b.app(head, &[unit_ty, items]);
    let list_head = b.type_con(prelude.list);
    let outer_left = b.app(list_head, &[left]);
    let outer_right = b.app(list_head, &[right]);
    let other = b.app(list_head, &[nat_ty]);
    let names = vec![b.name("items")];
    let pair = |left: TermId, right: TermId| {
        print_open_pair(
            &b.store,
            &b.signature,
            &|name| b.text(name),
            &names,
            (left, right),
            PrintOptions::default(),
            Hooks::none(),
        )
    };
    assert_eq!(
        pair(left, right),
        (
            "Vec(items, T = Nat)".to_string(),
            "Vec(items, T = Unit)".to_string()
        )
    );
    // The difference may stand inside an argument that is written.
    assert_eq!(
        pair(outer_left, outer_right),
        (
            "List(Vec(items, T = Nat))".to_string(),
            "List(Vec(items, T = Unit))".to_string()
        )
    );
    // Two sides that read apart are written as they are.
    assert_eq!(
        pair(left, other),
        ("Vec(items)".to_string(), "List(Nat)".to_string())
    );
}

// ---- the memory terms ------------------------------------------------------

/// Writes `term` of the memory fixture under `scope`, with `options`.
fn print_memory(m: &mut Memory, scope: &[&str], term: TermId, options: PrintOptions) -> String {
    let names: Vec<Name> = scope.iter().map(|text| m.b.name(text)).collect();
    print_open_term(
        &m.b.store,
        &m.b.signature,
        &|name| m.b.text(name),
        &names,
        term,
        options,
    )
}

#[test]
fn a_twin_is_written_as_its_place() {
    let mut m = Memory::new();
    // In the scope [p]: a twin of `p.val` bound, then the twin itself.
    let cell_ty = m.cell_of(m.u64_ty);
    let five = m.b.u64_lit(5);
    let full = m.init_of(m.u64_ty, five);
    let twin = m.b.var(0);
    let p = m.b.cell(0);
    let binding = m.b.twin_let(Place::Val(p), cell_ty, full, twin);
    assert_eq!(
        print_memory(&mut m, &["p"], binding, PrintOptions::default()),
        "p.deref"
    );

    // function (p: Ptr(u64, heap, whole, a), p_in: 0 Cell(u64)) -> Cell(u64),
    // with p_in the twin of `p.val`, and the result naming it.
    let alloc = m.b.var(0);
    let ptr_ty = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = m.b.binder(Mark::Many, "p", ptr_ty);
    let cell_ty = m.cell_of(m.u64_ty);
    let p_place = m.b.cell(0);
    let p_in = m.b.twin("p_in", cell_ty, Place::Val(p_place));
    let eq_head = m.b.global(m.replicate);
    let twin = m.b.var(0);
    let one = m.b.nat_lit(1);
    let result = m.b.app(eq_head, &[cell_ty, one, twin]);
    let function = m.b.pi(&[p, p_in], result);
    assert_eq!(
        print_memory(&mut m, &["a"], function, PrintOptions::default()),
        "function (p: Ptr(u64, heap, whole)) -> replicate(1, p.deref)"
    );
}

#[test]
fn a_twin_is_written_as_its_place_after_quoting() {
    // The same function type, evaluated and quoted: `p.val` in the result
    // is the twin binder once the telescope is opened.
    let mut m = Memory::new();
    let alloc = m.b.var(0);
    let ptr_ty = m.ptr_of(m.u64_ty, m.heap, alloc);
    let p = m.b.binder(Mark::Many, "p", ptr_ty);
    let cell_ty = m.cell_of(m.u64_ty);
    let p_place = m.b.cell(0);
    let p_in = m.b.twin("p_in", cell_ty, Place::Val(p_place));
    let p_later = m.b.cell(1);
    let content = m.b.val(p_later);
    let function = m.b.pi(&[p, p_in], content);
    let name = m.b.name("a");
    let mut cx = m.b.take_cx();
    let env = Env::empty().push(Value::var(Lvl(0)));
    let value = match eval(&cx, &env, function) {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    };
    let quoted = match quote(&mut cx, Lvl(1), &value, QuoteMode::Folded) {
        Ok(term) => term,
        Err(error) => panic!("the core said: {error}"),
    };
    let Some(Term::Pi(_, result, _)) = cx.store().term(quoted) else {
        panic!("a function type is quoted as one");
    };
    // The content is the twin now, the binder right before the result.
    assert_eq!(cx.store().term(result), Some(Term::Var(Ix(0))));
    let text = print_open_term(
        cx.store(),
        cx.signature(),
        &|name| m.b.text(name),
        &[name],
        quoted,
        PrintOptions::default(),
    );
    assert_eq!(text, "function (p: Ptr(u64, heap, whole)) -> p.deref");
}

#[test]
fn the_coercions_are_written_as_their_value() {
    let mut m = Memory::new();
    // In the scope [x, xs].
    let x = m.b.var(1);
    let full = m.init_of(m.u64_ty, x);
    let xs = m.b.var(0);
    let content = m.cells_of(m.u64_ty, xs);
    let empty = m.uninit_of(m.u64_ty);
    let shown: Vec<String> = [full, content, empty]
        .into_iter()
        .map(|term| print_memory(&mut m, &["x", "xs"], term, PrintOptions::default()))
        .collect();
    assert_eq!(shown, vec!["x", "xs", "Uninit"]);
}

#[test]
fn places_are_written_as_the_source_reaches_them() {
    let mut m = Memory::new();
    // In the scope [p, i, x].
    let p = m.b.cell(2);
    let p_val = m.b.val_place(p);
    let len = m.b.proj_place(p_val, 1, "len");
    let read_len = m.b.read(len);
    let i = m.b.var(1);
    let at_i = m.b.index_place(p_val, i);
    let read_at_i = m.b.read(at_i);
    let inner = m.b.val(p_val);
    let five = m.b.u64_lit(5);
    let write = m.b.write(p_val, five);
    let x = m.b.cell(0);
    let owner = m.b.lend(LendKind::Mut, x);
    let reader = m.b.lend(LendKind::Ref, len);
    let shown: Vec<String> = [read_len, read_at_i, inner, write, owner, reader]
        .into_iter()
        .map(|term| print_memory(&mut m, &["p", "i", "x"], term, PrintOptions::default()))
        .collect();
    assert_eq!(
        shown,
        vec![
            "p.len",
            "p[i]",
            "p.deref.deref",
            "p.deref = 5",
            "mut x",
            "ref p.len"
        ]
    );
}

#[test]
fn the_memory_types_and_literals_print() {
    let mut m = Memory::new();
    // In the scope [a, x], `a` of type `Place`.
    let three = m.b.nat_lit(3);
    let array = m.b.array(m.u64_ty, three);
    let cell = m.b.abstract_place(1);
    let reader = m.b.ref_ty(m.u64_ty, cell);
    let owner = m.b.mut_ty(m.u64_ty, cell);
    let one = m.b.u64_lit(1);
    let two = m.b.u64_lit(2);
    let list = m.b.list(m.u64_ty, &[one, two]);
    let x = m.b.var(0);
    let copies = m.b.repeat(m.u64_ty, x, three);
    let sum = m.b.u64_lit(3);
    let computed = m.b.const_of(x, sum);
    let shown: Vec<String> = [array, reader, owner, list, copies, computed]
        .into_iter()
        .map(|term| print_memory(&mut m, &["a", "x"], term, PrintOptions::default()))
        .collect();
    assert_eq!(
        shown,
        vec![
            "Array(u64, 3)",
            "Ref u64",
            "Mut u64",
            "[1, 2]",
            "[x; 3]",
            "const x"
        ]
    );
}

#[test]
fn a_place_parameter_is_never_written() {
    let mut m = Memory::new();
    // Cursor = type (T: Type, P: Place) { ... }, the place hidden.
    let sort = m.b.sort();
    let t = m.b.erased("T", sort);
    let p = m.b.made(Mark::Erased, m.place_ty);
    let cursor = m.b.declare_type("Cursor", &[t, p], &[]);
    let head = m.b.type_con(cursor);
    let a = m.b.var(0);
    let applied = m.b.app(head, &[m.u64_ty, a]);
    let alloc = m.b.var(0);
    let ptr = m.ptr_of(m.u64_ty, m.heap, alloc);
    let every = PrintOptions {
        implicits: true,
        ..PrintOptions::default()
    };
    assert_eq!(
        print_memory(&mut m, &["a"], applied, PrintOptions::default()),
        "Cursor(u64)"
    );
    assert_eq!(print_memory(&mut m, &["a"], applied, every), "Cursor(u64)");
    assert_eq!(
        print_memory(&mut m, &["a"], ptr, every),
        "Ptr(u64, heap, whole)"
    );
}

#[test]
fn a_twin_argument_of_a_call_is_left_out() {
    // f = function (q: Ptr(u64, heap, whole, a), 0 q_in: Cell(u64), x: u64)
    // -> u64, called under [a, q] as `f(q, .Init(3), 5)`.
    let mut m = Memory::new();
    let alloc = m.b.var(0);
    let ptr_ty = m.ptr_of(m.u64_ty, m.heap, alloc);
    let q = m.b.binder(Mark::Many, "q", ptr_ty);
    let cell_ty = m.cell_of(m.u64_ty);
    let q_place = m.b.cell(0);
    let q_in = m.b.twin("q_in", cell_ty, Place::Val(q_place));
    let x = m.b.binder(Mark::Many, "x", m.u64_ty);
    let f_ty = m.b.pi(&[q, q_in, x], m.u64_ty);
    let f = m.b.declare("f", f_ty);
    let head = m.b.global(f);
    let address = m.b.var(0);
    let three = m.b.u64_lit(3);
    let full = m.init_of(m.u64_ty, three);
    let five = m.b.u64_lit(5);
    let call = m.b.app(head, &[address, full, five]);
    assert_eq!(
        print_memory(&mut m, &["a", "q"], call, PrintOptions::default()),
        "f(q, 5)"
    );
}

#[test]
fn a_twin_argument_of_a_call_stays_left_out_when_the_implicits_are_shown() {
    // The same call as above with every hidden argument asked for: the twin
    // is not one the program wrote, so it stays hidden. `q` is written where
    // its allocation is a variable, and the twin argument is not.
    let mut m = Memory::new();
    let alloc = m.b.var(0);
    let ptr_ty = m.ptr_of(m.u64_ty, m.heap, alloc);
    let q = m.b.binder(Mark::Many, "q", ptr_ty);
    let cell_ty = m.cell_of(m.u64_ty);
    let q_place = m.b.cell(0);
    let q_in = m.b.twin("q_in", cell_ty, Place::Val(q_place));
    let x = m.b.binder(Mark::Many, "x", m.u64_ty);
    let f_ty = m.b.pi(&[q, q_in, x], m.u64_ty);
    let f = m.b.declare("f", f_ty);
    let head = m.b.global(f);
    let address = m.b.var(0);
    let three = m.b.u64_lit(3);
    let full = m.init_of(m.u64_ty, three);
    let five = m.b.u64_lit(5);
    let call = m.b.app(head, &[address, full, five]);
    let every = PrintOptions {
        implicits: true,
        ..PrintOptions::default()
    };
    assert_eq!(print_memory(&mut m, &["a", "q"], call, every), "f(q, 5)");
    // The binder of the twin is hidden in the type of `f` too.
    let f_ty = m.b.pi(&[q, q_in, x], m.u64_ty);
    let shown = print_memory(&mut m, &["a"], f_ty, every);
    assert!(!shown.contains("q_in"), "{shown}");
}

#[test]
fn the_twin_of_a_lend_is_written_as_its_deref() {
    // function (r: Ref u64, 0 r_in: Content(u64)) -> replicate(1, r_in), where
    // the source names the content a lend lends by `r.deref`, as it does for a
    // pointer.
    let mut m = Memory::new();
    let cell = m.b.abstract_place(0);
    let reader = m.b.ref_ty(m.u64_ty, cell);
    let r = m.b.binder(Mark::Many, "r", reader);
    let cell_ty = m.cell_of(m.u64_ty);
    let r_place = m.b.cell(0);
    let r_in = m.b.twin("r_in", cell_ty, Place::Val(r_place));
    let replicate = m.b.global(m.replicate);
    let twin = m.b.var(0);
    let one = m.b.nat_lit(1);
    let result = m.b.app(replicate, &[cell_ty, one, twin]);
    let function = m.b.pi(&[r, r_in], result);
    assert_eq!(
        print_memory(&mut m, &["a"], function, PrintOptions::default()),
        "function (r: Ref u64) -> replicate(1, r.deref)"
    );
}

#[test]
fn a_place_the_program_wrote_is_shown_and_one_the_checker_made_is_not() {
    let mut m = Memory::new();
    let who = m.b.erased("who", m.place_ty);
    let x = m.b.binder(Mark::Many, "x", m.u64_ty);
    let written = m.b.pi(&[who, x], m.u64_ty);
    let made = m.b.made(Mark::Erased, m.place_ty);
    let y = m.b.binder(Mark::Many, "y", m.u64_ty);
    let hidden = m.b.pi(&[made, y], m.u64_ty);
    assert_eq!(
        print_memory(&mut m, &[], written, PrintOptions::default()),
        "function (who: 0 Place, x: u64) -> u64"
    );
    assert_eq!(
        print_memory(&mut m, &[], hidden, PrintOptions::default()),
        "function (y: u64) -> u64"
    );
}

#[test]
fn a_concrete_place_is_written_as_its_path() {
    let mut m = Memory::new();
    let p = m.b.cell(0);
    let pointee = m.b.val_place(p);
    let cell = m.b.place_term(p);
    let content = m.b.place_term(pointee);
    assert_eq!(
        print_memory(&mut m, &["p"], cell, PrintOptions::default()),
        "p"
    );
    assert_eq!(
        print_memory(&mut m, &["p"], content, PrintOptions::default()),
        "p.deref"
    );
}

// ---- places, in the spelling of places -------------------------------------------

#[test]
fn a_lend_type_is_written_with_the_place_it_names() {
    // In the scope [x, p, r, buf], `r` a lend, `buf` an array.
    let mut m = Memory::new();
    let x = m.b.cell(3);
    let of_x = m.b.ref_ty(m.u64_ty, x);
    let writer = m.b.mut_ty(m.u64_ty, x);
    let r = m.b.cell(1);
    let behind_r = m.b.val_place(r);
    let of_deref = m.b.ref_ty(m.u64_ty, behind_r);
    let buf = m.b.cell(0);
    let three = m.b.nat_lit(3);
    let at_three = m.b.index_place(buf, three);
    let of_element = m.b.mut_ty(m.u64_ty, at_three);
    // A lend of a lend is the lend of the variable that holds the lend.
    let of_variable = m.b.ref_ty(m.u64_ty, r);
    let shown: Vec<String> = [of_x, writer, of_deref, of_element, of_variable]
        .into_iter()
        .map(|term| {
            print_memory(
                &mut m,
                &["x", "p", "r", "buf"],
                term,
                PrintOptions::default(),
            )
        })
        .collect();
    assert_eq!(
        shown,
        vec!["Ref x", "Mut x", "Ref r.deref", "Mut buf[3]", "Ref r"]
    );
}

#[test]
fn a_lend_type_over_a_variable_of_type_place_is_written_with_its_type() {
    // In the scope [a], `a` of type `Place`: the cell is any cell of that
    // content, and the source writes the type.
    let mut m = Memory::new();
    let a = m.b.abstract_place(0);
    let reader = m.b.ref_ty(m.u64_ty, a);
    let three = m.b.nat_lit(3);
    let array = m.b.array(m.u64_ty, three);
    let of_array = m.b.mut_ty(array, a);
    let inside = m.b.ref_ty(reader, a);
    let shown: Vec<String> = [reader, of_array, inside]
        .into_iter()
        .map(|term| print_memory(&mut m, &["a"], term, PrintOptions::default()))
        .collect();
    assert_eq!(shown, vec!["Ref u64", "Mut Array(u64, 3)", "Ref Ref u64"]);
}

#[test]
fn the_frozen_reader_is_written_ref_const() {
    let mut m = Memory::new();
    let fixed = m.b.place(Place::Static);
    let frozen = m.b.ref_ty(m.u64_ty, fixed);
    let three = m.b.nat_lit(3);
    let array = m.b.array(m.u64_ty, three);
    let of_array = m.b.ref_ty(array, fixed);
    let shown: Vec<String> = [frozen, of_array]
        .into_iter()
        .map(|term| print_memory(&mut m, &[], term, PrintOptions::default()))
        .collect();
    assert_eq!(shown, vec!["Ref Const u64", "Ref Const Array(u64, 3)"]);
}

#[test]
fn the_array_is_written_as_a_former_and_the_content_by_its_name() {
    // In the scope [n].
    let mut m = Memory::new();
    let n = m.b.var(0);
    let array = m.b.array(m.u64_ty, n);
    let nested = m.b.array(array, n);
    let content = m.cell_of(m.u64_ty);
    let contents = m.list_of(content);
    let shown: Vec<String> = [array, nested, content, contents]
        .into_iter()
        .map(|term| print_memory(&mut m, &["n"], term, PrintOptions::default()))
        .collect();
    assert_eq!(
        shown,
        vec![
            "Array(u64, n)",
            "Array(Array(u64, n), n)",
            "Content(u64)",
            "List(Content(u64))"
        ]
    );
}

#[test]
fn the_cell_a_pointer_or_a_lend_points_to_is_written_deref() {
    // In the scope [p, r], `p` a pointer and `r` a lend: a field goes through
    // a pointer, so `deref` is written only where the whole cell is meant.
    let mut m = Memory::new();
    let p = m.b.cell(1);
    let r = m.b.cell(0);
    let pointee = m.b.val_place(p);
    let behind_r = m.b.val_place(r);
    let field = m.b.proj_place(pointee, 1, "len");
    let content_of_p = m.b.val(p);
    let content_of_r = m.b.val(r);
    let cell_of_p = m.b.place_term(pointee);
    let cell_of_r = m.b.place_term(behind_r);
    let len = m.b.read(field);
    let shown: Vec<String> = [content_of_p, content_of_r, cell_of_p, cell_of_r, len]
        .into_iter()
        .map(|term| print_memory(&mut m, &["p", "r"], term, PrintOptions::default()))
        .collect();
    assert_eq!(
        shown,
        vec!["p.deref", "r.deref", "p.deref", "r.deref", "p.len"]
    );
}

#[test]
fn a_place_given_by_a_match_is_written_as_the_match() {
    // In the scope [x, y, l]: the cell of `x` for `.Nil` and of `y` for
    // `.Cons`, written as the `match` it is, and under a lend type.
    let mut m = Memory::new();
    let l = m.b.var(0);
    let nil_cell = m.b.cell(2);
    let cons_cell = m.b.cell(3);
    let for_nil = m.b.place_term(nil_cell);
    let for_cons = m.b.place_term(cons_cell);
    let branches = m.b.match_on(
        l,
        m.list,
        m.place_ty,
        &[(m.nil, for_nil), (m.cons, for_cons)],
    );
    let given = m.b.place(Place::Term(branches));
    let as_term = m.b.place_term(given);
    let reader = m.b.ref_ty(m.u64_ty, given);
    let scope = ["x", "y", "l"];
    let options = PrintOptions::default();
    let bare = print_memory(&mut m, &scope, branches, options);
    assert_eq!(bare, "match l { Nil => x, Cons(head, tail) => y, }");
    assert_eq!(print_memory(&mut m, &scope, as_term, options), bare);
    assert_eq!(
        print_memory(&mut m, &scope, reader, options),
        format!("Ref ({bare})")
    );
    // As the source writes it.
    let surface = PrintOptions {
        surface: true,
        ..options
    };
    assert_eq!(
        print_memory(&mut m, &scope, as_term, surface),
        "match l { .Nil { x } .Cons(head, tail) { y } }"
    );
}

#[test]
fn a_static_place_is_written_when_it_stands_alone() {
    let mut m = Memory::new();
    let fixed = m.b.place(Place::Static);
    let term = m.b.place_term(fixed);
    assert_eq!(
        print_memory(&mut m, &[], term, PrintOptions::default()),
        "static"
    );
}
