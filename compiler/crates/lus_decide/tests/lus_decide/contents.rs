//! The steps of the contents (`lang.md` 3.1, "Contents").
//!
//! Every test is written against a small signature that declares what the
//! steps read: `Natural`, `NaturalLessOrEqual`, `NaturalLess`, `Not`, `Equal` with `symmetry`, `transitivity` and `congruence`,
//! `List` and `Cell`, the functions of the prelude over them, and the sixteen
//! lemmas. The functions and the lemmas are declared and not defined, as the
//! steps only ever read their calls and apply the lemmas. Each proof term a
//! step builds is typed by the core and compared with the equation it has to
//! prove.

use lus_core::check::typing::{Locals, type_of};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::eval::{Cx, eval};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::Builder;
use lus_core::value::Value;
use lus_decide::contents::{
    ContentNames, Lemma, Normal, Reach, Rule, Scope, Tree, full, full_content, normalize, proof_of,
    reach,
};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Lvl, Mark, Origin, TermId, TypeConId};
use lus_term::library::{Found, Known};

// ---- a small language of terms with names ----------------------------------------

/// A term written with names, turned into de Bruijn indices by [`Sig::term`].
#[derive(Clone)]
enum E {
    V(&'static str),
    G(GlobalId, Vec<E>),
    C(CtorId, Vec<E>),
    T(TypeConId, Vec<E>),
    Sort,
    Pi(Vec<(&'static str, E)>, Box<E>),
    Lam(Vec<(&'static str, E)>, Box<E>),
}

use E::{C, G, Sort, T, V};

fn pi(binders: &[(&'static str, E)], result: E) -> E {
    E::Pi(binders.to_vec(), Box::new(result))
}

fn lam(binders: &[(&'static str, E)], body: E) -> E {
    E::Lam(binders.to_vec(), Box::new(body))
}

/// Binders written with names.
type Telescope = Vec<(&'static str, E)>;

/// The value, or a test that fails saying what the core said.
fn ok<X>(result: Result<X, CoreError>) -> X {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// The signature every test reads, with the ids of what it declares.
struct Sig {
    b: Builder,
    nat: TypeConId,
    le: GlobalId,
    add: GlobalId,
    sub: GlobalId,
    lt: GlobalId,
    not: GlobalId,
    eq: TypeConId,
    list: TypeConId,
    cell: TypeConId,
    uninit: CtorId,
    init: CtorId,
    length: GlobalId,
    append: GlobalId,
    replicate: GlobalId,
    take: GlobalId,
    drop: GlobalId,
    set_nth: GlobalId,
    nth: GlobalId,
    cells: GlobalId,
    content_at: GlobalId,
    update: GlobalId,
    dec: TypeConId,
    eq_nat: GlobalId,
    full: TypeConId,
}

impl Sig {
    fn term(&mut self, names: &mut Vec<&'static str>, e: &E) -> TermId {
        match e {
            V(name) => {
                let at = names
                    .iter()
                    .rposition(|n| n == name)
                    .unwrap_or_else(|| panic!("no binder {name}"));
                let ix = names.len() - 1 - at;
                self.b.var(u32::try_from(ix).unwrap_or(0))
            }
            G(id, args) => {
                let head = self.b.global(*id);
                self.applied(names, head, args)
            }
            C(id, args) => {
                let head = self.b.ctor(*id);
                self.applied(names, head, args)
            }
            T(id, args) => {
                let head = self.b.type_con(*id);
                self.applied(names, head, args)
            }
            Sort => self.b.sort(),
            E::Pi(binders, result) | E::Lam(binders, result) => {
                let depth = names.len();
                let mut made = Vec::new();
                for (name, ty) in binders {
                    let ty = self.term(names, ty);
                    made.push(self.b.binder(Mark::Many, name, ty));
                    names.push(name);
                }
                let body = self.term(names, result);
                names.truncate(depth);
                if matches!(e, E::Pi(..)) {
                    self.b.pi(&made, body)
                } else {
                    self.b.lam(&made, body)
                }
            }
        }
    }

    fn applied(&mut self, names: &mut Vec<&'static str>, head: TermId, args: &[E]) -> TermId {
        if args.is_empty() {
            return head;
        }
        let args: Vec<TermId> = args.iter().map(|arg| self.term(names, arg)).collect();
        self.b.app(head, &args)
    }

    fn closed(&mut self, e: &E) -> TermId {
        self.term(&mut Vec::new(), e)
    }

    fn declare(&mut self, name: &str, ty: E) -> GlobalId {
        let ty = self.closed(&ty);
        self.b.declare(name, ty)
    }

    fn new() -> Sig {
        let mut b = Builder::new();
        let nat = b.declare_type("Natural", &[], &[]);
        let nat_ty = b.type_con(nat);
        let zero = b.declare_ctor(nat, "Zero", &[], &[]);
        let pred = b.binder(Mark::Many, "predecessor", nat_ty);
        let succ = b.declare_ctor(nat, "Successor", &[pred], &[]);
        let empty = b.declare_type("Empty", &[], &[]);
        let sort = b.sort();
        let t_param = b.erased("T", sort);
        let t_var = b.var(0);
        let left = b.binder(Mark::Many, "left", t_var);
        let t_var = b.var(1);
        let right = b.binder(Mark::Many, "right", t_var);
        let eq = b.declare_type("Equal", &[t_param, left], &[right]);
        let left_var = b.var(0);
        b.declare_ctor(eq, "Reflexivity", &[], &[left_var]);
        let sort = b.sort();
        let t_param = b.erased("T", sort);
        let list = b.declare_type("List", &[t_param], &[]);
        let nil = b.declare_ctor(list, "Nil", &[], &[]);
        let t_var = b.var(0);
        let head = b.binder(Mark::Many, "head", t_var);
        let list_head = b.type_con(list);
        let t_var = b.var(1);
        let list_t = b.app(list_head, &[t_var]);
        let tail = b.binder(Mark::Many, "tail", list_t);
        let cons = b.declare_ctor(list, "Prepend", &[head, tail], &[]);
        let sort = b.sort();
        let t_param = b.erased("T", sort);
        let cell = b.declare_type("Content", &[t_param], &[]);
        let uninit = b.declare_ctor(cell, "Uninitialized", &[], &[]);
        let t_var = b.var(0);
        let value = b.binder(Mark::Many, "value", t_var);
        let init = b.declare_ctor(cell, "Initialized", &[value], &[]);

        let mut s = Sig {
            b,
            nat,
            le: GlobalId::new(0),
            add: GlobalId::new(0),
            sub: GlobalId::new(0),
            lt: GlobalId::new(0),
            not: GlobalId::new(0),
            eq,
            list,
            cell,
            uninit,
            init,
            length: GlobalId::new(0),
            append: GlobalId::new(0),
            replicate: GlobalId::new(0),
            take: GlobalId::new(0),
            drop: GlobalId::new(0),
            set_nth: GlobalId::new(0),
            nth: GlobalId::new(0),
            cells: GlobalId::new(0),
            content_at: GlobalId::new(0),
            update: GlobalId::new(0),
            dec: nat,
            eq_nat: GlobalId::new(0),
            full: nat,
        };
        let natt = || T(nat, vec![]);
        s.add = s.declare("natural_sum", pi(&[("a", natt()), ("b", natt())], natt()));
        s.sub = s.declare("sub", pi(&[("a", natt()), ("b", natt())], natt()));
        // `NaturalLessOrEqual` is declared with no body: everything here reads
        // it by its head.
        s.le = s.declare(
            "NaturalLessOrEqual",
            pi(&[("m", natt()), ("n", natt())], Sort),
        );
        let le = s.le;
        let lt_ty = s.closed(&pi(&[("m", natt()), ("n", natt())], Sort));
        let lt_body = s.closed(&lam(
            &[("m", natt()), ("n", natt())],
            G(le, vec![C(succ, vec![V("m")]), V("n")]),
        ));
        s.lt = s.b.define("NaturalLess", lt_ty, lt_body);
        let not_ty = s.closed(&pi(&[("P", Sort)], Sort));
        let not_body = s.closed(&lam(
            &[("P", Sort)],
            pi(&[("proof", V("P"))], T(empty, vec![])),
        ));
        s.not = s.b.define("Not", not_ty, not_body);
        // Dec(P) { Yes(proof: P), No(refutation: Not(P)) }
        let sort = s.b.sort();
        let p_param = s.b.erased("P", sort);
        s.dec = s.b.declare_type("Decision", &[p_param], &[]);
        let p_var = s.b.var(0);
        let proof = s.b.binder(Mark::Erased, "proof", p_var);
        s.b.declare_ctor(s.dec, "Yes", &[proof], &[]);
        let not_head = s.b.global(s.not);
        let p_var = s.b.var(0);
        let not_p = s.b.app(not_head, &[p_var]);
        let refutation = s.b.binder(Mark::Erased, "refutation", not_p);
        s.b.declare_ctor(s.dec, "No", &[refutation], &[]);
        let eqt = |t: E, a: E, b: E| T(eq, vec![t, a, b]);
        let sym = s.declare(
            "sym",
            pi(
                &[
                    ("T", Sort),
                    ("a", V("T")),
                    ("b", V("T")),
                    ("e", eqt(V("T"), V("a"), V("b"))),
                ],
                eqt(V("T"), V("b"), V("a")),
            ),
        );
        let trans = s.declare(
            "trans",
            pi(
                &[
                    ("T", Sort),
                    ("a", V("T")),
                    ("b", V("T")),
                    ("c", V("T")),
                    ("ab", eqt(V("T"), V("a"), V("b"))),
                    ("bc", eqt(V("T"), V("b"), V("c"))),
                ],
                eqt(V("T"), V("a"), V("c")),
            ),
        );
        let cong_ty = {
            // cong(A, B, f: function (x: A) -> B, a, b, eq: Eq(A, a, b)) -> Eq(B, f(a), f(b))
            let mut names: Vec<&'static str> = Vec::new();
            let mut made = Vec::new();
            for (name, ty) in [
                ("A", Sort),
                ("B", Sort),
                ("f", pi(&[("x", V("A"))], V("B"))),
                ("a", V("A")),
                ("b", V("A")),
                ("equal", eqt(V("A"), V("a"), V("b"))),
            ] {
                let ty = s.term(&mut names, &ty);
                made.push(s.b.binder(Mark::Many, name, ty));
                names.push(name);
            }
            let b_ty = s.term(&mut names, &V("B"));
            let f = s.term(&mut names, &V("f"));
            let a = s.term(&mut names, &V("a"));
            let fa = s.b.app(f, &[a]);
            let f = s.term(&mut names, &V("f"));
            let bb = s.term(&mut names, &V("b"));
            let fb = s.b.app(f, &[bb]);
            let eq_head = s.b.type_con(eq);
            let result = s.b.app(eq_head, &[b_ty, fa, fb]);
            s.b.pi(&made, result)
        };
        let cong = s.b.declare("cong", cong_ty);
        let dec = s.dec;
        s.eq_nat = s.declare(
            "decide_natural_equal",
            pi(
                &[("a", natt()), ("b", natt())],
                T(dec, vec![eqt(natt(), V("a"), V("b"))]),
            ),
        );

        let listt = |t: E| T(list, vec![t]);
        let cellt = |t: E| T(cell, vec![t]);
        let cellst = |t: E| listt(cellt(t));
        s.length = s.declare(
            "length",
            pi(&[("T", Sort), ("items", listt(V("T")))], natt()),
        );
        s.append = s.declare(
            "append",
            pi(
                &[
                    ("T", Sort),
                    ("left", listt(V("T"))),
                    ("right", listt(V("T"))),
                ],
                listt(V("T")),
            ),
        );
        s.replicate = s.declare(
            "replicate",
            pi(
                &[("T", Sort), ("count", natt()), ("item", V("T"))],
                listt(V("T")),
            ),
        );
        s.take = s.declare(
            "take",
            pi(
                &[("T", Sort), ("count", natt()), ("items", listt(V("T")))],
                listt(V("T")),
            ),
        );
        s.drop = s.declare(
            "drop",
            pi(
                &[("T", Sort), ("count", natt()), ("items", listt(V("T")))],
                listt(V("T")),
            ),
        );
        s.set_nth = s.declare(
            "set_nth",
            pi(
                &[
                    ("T", Sort),
                    ("items", listt(V("T"))),
                    ("i", natt()),
                    ("value", V("T")),
                ],
                listt(V("T")),
            ),
        );
        let (lt, length) = (s.lt, s.length);
        let ltv = |a: E, b: E| G(lt, vec![a, b]);
        let len = |t: E, x: E| G(length, vec![t, x]);
        s.nth = s.declare(
            "nth",
            pi(
                &[
                    ("T", Sort),
                    ("items", listt(V("T"))),
                    ("index", natt()),
                    ("in_bounds", ltv(V("index"), len(V("T"), V("items")))),
                ],
                V("T"),
            ),
        );
        s.cells = s.declare(
            "cells",
            pi(&[("T", Sort), ("items", listt(V("T")))], cellst(V("T"))),
        );
        s.content_at = s.declare(
            "content_at",
            pi(
                &[("T", Sort), ("cells", cellst(V("T"))), ("i", natt())],
                cellt(V("T")),
            ),
        );
        s.update = s.declare(
            "update",
            pi(
                &[
                    ("T", Sort),
                    ("cells", cellst(V("T"))),
                    ("i", natt()),
                    ("value", cellt(V("T"))),
                ],
                cellst(V("T")),
            ),
        );
        s.lemmas();

        // Full = type (T: Type, content: Content(T)) {
        //     Full(value: T): Self(.Initialized(value)),
        // };
        let sort = s.b.sort();
        let t_param = s.b.erased("T", sort);
        let cell_head = s.b.type_con(cell);
        let t_var = s.b.var(0);
        let content_ty = s.b.app(cell_head, &[t_var]);
        let content = s.b.binder(Mark::Many, "content", content_ty);
        s.full = s.b.declare_type("Full", &[t_param], &[content]);
        let t_var = s.b.var(0);
        let value = s.b.binder(Mark::Many, "value", t_var);
        let init_head = s.b.ctor(init);
        let (t_var, value_var) = (s.b.var(1), s.b.var(0));
        let held = s.b.app(init_head, &[t_var, value_var]);
        let full_of = s.b.declare_ctor(s.full, "Full", &[value], &[held]);
        let cast_ty = {
            // cast(T, from: T, to: T, Family: function (x: T) -> Type,
            //      value: Family(from), eq: Eq(T, from, to)) -> Family(to)
            let mut names: Vec<&'static str> = Vec::new();
            let mut made = Vec::new();
            for (name, ty) in [
                ("T", Sort),
                ("from", V("T")),
                ("to", V("T")),
                ("Family", pi(&[("x", V("T"))], Sort)),
            ] {
                let ty = s.term(&mut names, &ty);
                made.push(s.b.binder(Mark::Many, name, ty));
                names.push(name);
            }
            let family = s.term(&mut names, &V("Family"));
            let from = s.term(&mut names, &V("from"));
            let value_ty = s.b.app(family, &[from]);
            made.push(s.b.binder(Mark::Many, "value", value_ty));
            names.push("value");
            let eq_ty = s.term(&mut names, &eqt(V("T"), V("from"), V("to")));
            made.push(s.b.binder(Mark::Many, "equal", eq_ty));
            names.push("equal");
            let family = s.term(&mut names, &V("Family"));
            let to = s.term(&mut names, &V("to"));
            let result = s.b.app(family, &[to]);
            s.b.pi(&made, result)
        };
        let cast = s.b.declare("cast", cast_ty);

        let builtins = s.b.signature.builtins_mut();
        builtins.set(Known::PreludeFull, Found::Type(s.full));
        builtins.set(Known::PreludeFullFull, Found::Ctor(full_of));
        builtins.set(Known::PreludeCast, Found::Global(cast));
        builtins.set(Known::PreludeNatural, Found::Type(nat));
        builtins.set(Known::PreludeNaturalZero, Found::Ctor(zero));
        builtins.set(Known::PreludeNaturalSuccessor, Found::Ctor(succ));
        builtins.set(Known::PreludeNaturalSum, Found::Global(s.add));
        builtins.set(Known::PreludeTruncatedDifference, Found::Global(s.sub));
        builtins.set(Known::PreludeNaturalLessOrEqual, Found::Global(s.le));
        builtins.set(Known::PreludeNaturalLess, Found::Global(s.lt));
        builtins.set(Known::PreludeEqual, Found::Type(eq));
        builtins.set(Known::PreludeNot, Found::Global(s.not));
        builtins.set(Known::PreludeSymmetry, Found::Global(sym));
        builtins.set(Known::PreludeTransitivity, Found::Global(trans));
        builtins.set(Known::PreludeCongruence, Found::Global(cong));
        builtins.set(Known::PreludeContent, Found::Type(cell));
        builtins.set(Known::PreludeContents, Found::Global(s.cells));
        builtins.set(Known::PreludeContentUninitialized, Found::Ctor(uninit));
        builtins.set(Known::PreludeContentInitialized, Found::Ctor(init));
        builtins.set(Known::PreludeList, Found::Type(list));
        builtins.set(Known::PreludeListNil, Found::Ctor(nil));
        builtins.set(Known::PreludeListPrepend, Found::Ctor(cons));
        builtins.set(Known::PreludeContentAt, Found::Global(s.content_at));
        builtins.set(Known::PreludeUpdate, Found::Global(s.update));
        builtins.set(Known::PreludeAppend, Found::Global(s.append));
        builtins.set(Known::PreludeReplicate, Found::Global(s.replicate));
        builtins.set(Known::PreludeTake, Found::Global(s.take));
        builtins.set(Known::PreludeDrop, Found::Global(s.drop));
        builtins.set(Known::PreludeLength, Found::Global(s.length));
        builtins.set(Known::PreludeSetNth, Found::Global(s.set_nth));
        builtins.set(Known::PreludeDecideNaturalEqual, Found::Global(s.eq_nat));
        s
    }

    /// The sixteen lemmas, with the types the prelude gives them, each set
    /// as the builtin of its name.
    fn lemmas(&mut self) {
        let (nat, le, eq, list, cell) = (self.nat, self.le, self.eq, self.list, self.cell);
        let (lt, not, length, add, sub) = (self.lt, self.not, self.length, self.add, self.sub);
        let (append, replicate, take, drop, set_nth, nth, cells, content_at, update) = (
            self.append,
            self.replicate,
            self.take,
            self.drop,
            self.set_nth,
            self.nth,
            self.cells,
            self.content_at,
            self.update,
        );
        let init = self.init;
        let natt = || T(nat, vec![]);
        let listt = |t: E| T(list, vec![t]);
        let cellt = |t: E| T(cell, vec![t]);
        let cellst = || listt(cellt(V("T")));
        let eqt = |t: E, a: E, b: E| T(eq, vec![t, a, b]);
        let eqc = |a: E, b: E| eqt(cellt(V("T")), a, b);
        let eqn = |a: E, b: E| eqt(natt(), a, b);
        let ltv = |a: E, b: E| G(lt, vec![a, b]);
        let lev = |a: E, b: E| G(le, vec![a, b]);
        let len = |t: E, x: E| G(length, vec![t, x]);
        let lenc = |x: E| len(cellt(V("T")), x);
        let at = |c: E, i: E| G(content_at, vec![V("T"), c, i]);
        let upd = |c: E, i: E, v: E| G(update, vec![V("T"), c, i, v]);
        let app_ = |l: E, r: E| G(append, vec![cellt(V("T")), l, r]);
        let t = ("T", Sort);
        let lemmas: Vec<(&str, Telescope, E)> = vec![
            (
                "update_writes_its_index",
                vec![
                    t.clone(),
                    ("cells", cellst()),
                    ("i", natt()),
                    ("value", cellt(V("T"))),
                    ("in_range", ltv(V("i"), lenc(V("cells")))),
                ],
                eqc(at(upd(V("cells"), V("i"), V("value")), V("i")), V("value")),
            ),
            (
                "update_keeps_other_indices",
                vec![
                    t.clone(),
                    ("cells", cellst()),
                    ("i", natt()),
                    ("j", natt()),
                    ("value", cellt(V("T"))),
                    ("other", G(not, vec![eqn(V("i"), V("j"))])),
                ],
                eqc(
                    at(upd(V("cells"), V("i"), V("value")), V("j")),
                    at(V("cells"), V("j")),
                ),
            ),
            (
                "append_keeps_left_contents",
                vec![
                    t.clone(),
                    ("left", cellst()),
                    ("right", cellst()),
                    ("i", natt()),
                    ("in_left", ltv(V("i"), lenc(V("left")))),
                ],
                eqc(
                    at(app_(V("left"), V("right")), V("i")),
                    at(V("left"), V("i")),
                ),
            ),
            (
                "append_shifts_right_contents",
                vec![
                    t.clone(),
                    ("left", cellst()),
                    ("right", cellst()),
                    ("i", natt()),
                    ("past", lev(lenc(V("left")), V("i"))),
                ],
                eqc(
                    at(app_(V("left"), V("right")), V("i")),
                    at(V("right"), G(sub, vec![V("i"), lenc(V("left"))])),
                ),
            ),
            (
                "every_content_of_replicate_is_value",
                vec![
                    t.clone(),
                    ("n", natt()),
                    ("value", cellt(V("T"))),
                    ("i", natt()),
                    ("in_range", ltv(V("i"), V("n"))),
                ],
                eqc(
                    at(
                        G(replicate, vec![cellt(V("T")), V("n"), V("value")]),
                        V("i"),
                    ),
                    V("value"),
                ),
            ),
            (
                "contents_hold_initialized_elements",
                vec![
                    t.clone(),
                    ("items", listt(V("T"))),
                    ("i", natt()),
                    ("in_bounds", ltv(V("i"), len(V("T"), V("items")))),
                ],
                eqc(
                    at(G(cells, vec![V("T"), V("items")]), V("i")),
                    C(
                        init,
                        vec![
                            V("T"),
                            G(nth, vec![V("T"), V("items"), V("i"), V("in_bounds")]),
                        ],
                    ),
                ),
            ),
            (
                "take_keeps_contents_below_count",
                vec![
                    t.clone(),
                    ("cells", cellst()),
                    ("n", natt()),
                    ("i", natt()),
                    ("in_range", ltv(V("i"), V("n"))),
                ],
                eqc(
                    at(G(take, vec![cellt(V("T")), V("n"), V("cells")]), V("i")),
                    at(V("cells"), V("i")),
                ),
            ),
            (
                "drop_shifts_contents_by_count",
                vec![t.clone(), ("cells", cellst()), ("n", natt()), ("i", natt())],
                eqc(
                    at(G(drop, vec![cellt(V("T")), V("n"), V("cells")]), V("i")),
                    at(V("cells"), G(add, vec![V("n"), V("i")])),
                ),
            ),
            (
                "update_keeps_length",
                vec![
                    t.clone(),
                    ("cells", cellst()),
                    ("i", natt()),
                    ("value", cellt(V("T"))),
                ],
                eqn(lenc(upd(V("cells"), V("i"), V("value"))), lenc(V("cells"))),
            ),
            (
                "length_of_append_is_sum_of_lengths",
                vec![t.clone(), ("left", listt(V("T"))), ("right", listt(V("T")))],
                eqn(
                    len(V("T"), G(append, vec![V("T"), V("left"), V("right")])),
                    G(add, vec![len(V("T"), V("left")), len(V("T"), V("right"))]),
                ),
            ),
            (
                "length_of_take_is_count",
                vec![
                    t.clone(),
                    ("items", listt(V("T"))),
                    ("count", natt()),
                    ("fits", lev(V("count"), len(V("T"), V("items")))),
                ],
                eqn(
                    len(V("T"), G(take, vec![V("T"), V("count"), V("items")])),
                    V("count"),
                ),
            ),
            (
                "length_of_take_is_minimum",
                vec![t.clone(), ("items", listt(V("T"))), ("count", natt())],
                eqn(
                    len(V("T"), G(take, vec![V("T"), V("count"), V("items")])),
                    G(
                        sub,
                        vec![
                            len(V("T"), V("items")),
                            G(sub, vec![len(V("T"), V("items")), V("count")]),
                        ],
                    ),
                ),
            ),
            (
                "length_of_drop_is_difference",
                vec![t.clone(), ("items", listt(V("T"))), ("count", natt())],
                eqn(
                    len(V("T"), G(drop, vec![V("T"), V("count"), V("items")])),
                    G(sub, vec![len(V("T"), V("items")), V("count")]),
                ),
            ),
            (
                "contents_keep_length",
                vec![t.clone(), ("items", listt(V("T")))],
                eqn(
                    lenc(G(cells, vec![V("T"), V("items")])),
                    len(V("T"), V("items")),
                ),
            ),
            (
                "length_of_replicate_is_count",
                vec![t.clone(), ("count", natt()), ("item", V("T"))],
                eqn(
                    len(V("T"), G(replicate, vec![V("T"), V("count"), V("item")])),
                    V("count"),
                ),
            ),
            (
                "setting_element_keeps_length",
                vec![
                    t.clone(),
                    ("items", listt(V("T"))),
                    ("i", natt()),
                    ("value", V("T")),
                ],
                eqn(
                    len(
                        V("T"),
                        G(set_nth, vec![V("T"), V("items"), V("i"), V("value")]),
                    ),
                    len(V("T"), V("items")),
                ),
            ),
            (
                "update_inside_items_sets_element",
                vec![
                    t,
                    ("items", listt(V("T"))),
                    ("spare", cellst()),
                    ("i", natt()),
                    ("value", V("T")),
                    ("in_range", ltv(V("i"), len(V("T"), V("items")))),
                ],
                eqt(
                    cellst(),
                    upd(
                        app_(G(cells, vec![V("T"), V("items")]), V("spare")),
                        V("i"),
                        C(init, vec![V("T"), V("value")]),
                    ),
                    app_(
                        G(
                            cells,
                            vec![
                                V("T"),
                                G(set_nth, vec![V("T"), V("items"), V("i"), V("value")]),
                            ],
                        ),
                        V("spare"),
                    ),
                ),
            ),
        ];
        let mut ids = Vec::new();
        for (name, binders, result) in lemmas {
            ids.push(self.declare(name, pi(&binders, result)));
        }
        let steps = [
            Known::PreludeUpdateWritesItsIndex,
            Known::PreludeUpdateKeepsOtherIndices,
            Known::PreludeAppendKeepsLeftContents,
            Known::PreludeAppendShiftsRightContents,
            Known::PreludeEveryContentOfReplicateIsValue,
            Known::PreludeContentsHoldInitializedElements,
            Known::PreludeTakeKeepsContentsBelowCount,
            Known::PreludeDropShiftsContentsByCount,
            Known::PreludeUpdateKeepsLength,
            Known::PreludeLengthOfAppendIsSumOfLengths,
            Known::PreludeLengthOfTakeIsCount,
            Known::PreludeLengthOfTakeIsMinimum,
            Known::PreludeLengthOfDropIsDifference,
            Known::PreludeContentsKeepLength,
            Known::PreludeLengthOfReplicateIsCount,
            Known::PreludeSettingElementKeepsLength,
            Known::PreludeUpdateInsideItemsSetsElement,
        ];
        let builtins = self.b.signature.builtins_mut();
        for (known, id) in steps.into_iter().zip(ids) {
            builtins.set(known, Found::Global(id));
        }
    }
}

// ---- a scope --------------------------------------------------------------------

/// The signature moved into a context, the ids of the steps, and the binders
/// of one test.
struct Fx<'r> {
    s: Sig,
    cx: Cx<'r>,
    levels: LevelGraph,
    names: ContentNames,
    locals: Locals<'r>,
    bound: Vec<&'static str>,
    hypotheses: Vec<(TermId, Value<'r>)>,
}

impl<'r> Fx<'r> {
    /// A context under `binders`; the ones marked `true` are hypotheses.
    fn with(region: &'r Region, mut s: Sig, binders: &[(&'static str, E, bool)]) -> Fx<'r> {
        let mut bound: Vec<&'static str> = Vec::new();
        let mut types = Vec::new();
        for (name, ty, _) in binders {
            types.push(s.term(&mut bound, ty));
            bound.push(name);
        }
        let levels = s.b.level_graph();
        let cx = s.b.take_cx(region);
        let names = ContentNames::from_builtins(cx.signature().builtins())
            .unwrap_or_else(|| panic!("the names of the steps are not all set"));
        let mut locals = Locals::new(region);
        for ty in &types {
            let value = ok(eval(&cx, locals.env(), *ty));
            locals.push_bound(value);
        }
        let mut fx = Fx {
            s,
            cx,
            levels,
            names,
            locals,
            bound,
            hypotheses: Vec::new(),
        };
        for (at, (name, _, hypothesis)) in binders.iter().enumerate() {
            if *hypothesis {
                let proof = fx.term(&V(name));
                let ty = fx.locals.ty(Lvl(u32::try_from(at).unwrap_or(0))).cloned();
                fx.hypotheses
                    .push((proof, ty.unwrap_or_else(|| panic!("no type"))));
            }
        }
        fx
    }

    /// A term under the binders of the test, added to the context's store.
    fn term(&mut self, e: &E) -> TermId {
        let mut names = self.bound.clone();
        term_in(&mut self.cx, &mut names, e)
    }

    fn value(&mut self, e: &E) -> Value<'r> {
        let term = self.term(e);
        ok(eval(&self.cx, self.locals.env(), term))
    }

    fn show(&mut self, value: &Value<'r>) -> String {
        let term = ok(quote(
            &mut self.cx,
            self.locals.depth(),
            value,
            QuoteMode::Folded,
        ));
        self.s.b.print_in(&self.cx, term)
    }

    fn same(&mut self, a: &Value<'r>, b: &Value<'r>) -> bool {
        let at = ConvAt {
            depth: self.locals.depth(),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        ok(convert(
            &mut self.cx,
            &mut self.levels,
            at,
            a,
            b,
            &mut NoSolving,
        ))
        .is_equal()
    }

    /// Runs `inside` with the scope of the test.
    fn scoped<X>(
        &mut self,
        inside: impl FnOnce(&mut Cx<'r>, &mut Scope<'_, 'r>) -> Result<X, CoreError>,
    ) -> X {
        let mut scope = ok(Scope::new(
            &self.cx,
            &self.names,
            &mut self.levels,
            &mut self.locals,
            &self.hypotheses,
        ));
        ok(inside(&mut self.cx, &mut scope))
    }

    fn normalize(&mut self, e: &E) -> Normal<'r> {
        let value = self.value(e);
        self.scoped(|cx, scope| normalize(cx, scope, &value))
    }

    /// The proof of a normal form, typed and compared with the equation it
    /// proves.
    fn proved(&mut self, normal: &Normal<'r>) {
        let proof = self.scoped(|cx, scope| proof_of(cx, scope, normal));
        let Some(proof) = proof else {
            panic!("no proof term");
        };
        let from = normal.from;
        let to = normal.term;
        self.typed(proof, &from, &to);
    }

    /// Checks that `proof` has the type `Equal(A, from, to)` for the `A` of
    /// `from`.
    fn typed(&mut self, proof: TermId, from: &Value<'r>, to: &Value<'r>) {
        let proved = ok(type_of(
            &mut self.cx,
            &mut self.levels,
            &mut self.locals,
            proof,
        ));
        let from_term = ok(quote(
            &mut self.cx,
            self.locals.depth(),
            from,
            QuoteMode::Folded,
        ));
        let ty = ok(type_of(
            &mut self.cx,
            &mut self.levels,
            &mut self.locals,
            from_term,
        ));
        let head = self.cx.store_mut().add(
            lus_term::term::Term::own_type_con(self.s.eq),
            Origin::CHECKER,
        );
        let args = [
            ok(quote(
                &mut self.cx,
                self.locals.depth(),
                &ty,
                QuoteMode::Folded,
            )),
            from_term,
            ok(quote(
                &mut self.cx,
                self.locals.depth(),
                to,
                QuoteMode::Folded,
            )),
        ];
        let range = self.cx.store_mut().add_terms(&args);
        let wanted = self
            .cx
            .store_mut()
            .add(lus_term::term::Term::App(head, range), Origin::CHECKER);
        let wanted = ok(eval(&self.cx, self.locals.env(), wanted));
        if !self.same(&proved, &wanted) {
            let (a, b) = (self.show(&proved), self.show(&wanted));
            panic!("the proof proves {a}, not {b}");
        }
    }

    /// Every step's own proof, typed against its redex and its contractum.
    fn steps_typed(&mut self, normal: &Normal<'r>) {
        for step in &normal.steps {
            self.typed(step.proof, &step.redex, &step.contractum);
        }
    }

    fn rules(normal: &Normal<'r>) -> Vec<Rule> {
        normal.steps.iter().map(|step| step.rule).collect()
    }
}

fn term_in(cx: &mut Cx, names: &mut Vec<&'static str>, e: &E) -> TermId {
    let add = |cx: &mut Cx, term: lus_term::term::Term| cx.store_mut().add(term, Origin::CHECKER);
    let applied = |cx: &mut Cx, names: &mut Vec<&'static str>, head: TermId, args: &[E]| {
        if args.is_empty() {
            return head;
        }
        let args: Vec<TermId> = args.iter().map(|arg| term_in(cx, names, arg)).collect();
        let range = cx.store_mut().add_terms(&args);
        cx.store_mut()
            .add(lus_term::term::Term::App(head, range), Origin::CHECKER)
    };
    use lus_term::term::Term;
    match e {
        V(name) => {
            let at = names
                .iter()
                .rposition(|n| n == name)
                .unwrap_or_else(|| panic!("no binder {name}"));
            let ix = u32::try_from(names.len() - 1 - at).unwrap_or(0);
            add(cx, Term::Var(lus_term::ids::Ix(ix)))
        }
        G(id, args) => {
            let head = add(cx, Term::own_global(*id));
            applied(cx, names, head, args)
        }
        C(id, args) => {
            let head = add(cx, Term::own_ctor(*id));
            applied(cx, names, head, args)
        }
        T(id, args) => {
            let head = add(cx, Term::own_type_con(*id));
            applied(cx, names, head, args)
        }
        Sort | E::Pi(..) | E::Lam(..) => panic!("a test writes no type or literal in a content"),
    }
}

// ---- shorthands over one signature -------------------------------------------------

/// The shorthands a test writes its terms with.
struct W {
    nat: TypeConId,
    le: GlobalId,
    lt: GlobalId,
    not: GlobalId,
    eq: TypeConId,
    list: TypeConId,
    cell: TypeConId,
    uninit: CtorId,
    init: CtorId,
    length: GlobalId,
    append: GlobalId,
    replicate: GlobalId,
    take: GlobalId,
    drop: GlobalId,
    set_nth: GlobalId,
    cells: GlobalId,
    content_at: GlobalId,
    update: GlobalId,
    add: GlobalId,
    sub: GlobalId,
    eq_nat: GlobalId,
    dec: TypeConId,
}

impl W {
    fn of(s: &Sig) -> W {
        W {
            nat: s.nat,
            le: s.le,
            lt: s.lt,
            not: s.not,
            eq: s.eq,
            list: s.list,
            cell: s.cell,
            uninit: s.uninit,
            init: s.init,
            length: s.length,
            append: s.append,
            replicate: s.replicate,
            take: s.take,
            drop: s.drop,
            set_nth: s.set_nth,
            cells: s.cells,
            content_at: s.content_at,
            update: s.update,
            add: s.add,
            sub: s.sub,
            eq_nat: s.eq_nat,
            dec: s.dec,
        }
    }
    fn nat(&self) -> E {
        T(self.nat, vec![])
    }
    fn list(&self, t: E) -> E {
        T(self.list, vec![t])
    }
    fn cell(&self, t: E) -> E {
        T(self.cell, vec![t])
    }
    fn cells_ty(&self) -> E {
        self.list(self.cell(V("T")))
    }
    fn lt(&self, a: E, b: E) -> E {
        G(self.lt, vec![a, b])
    }
    fn eqn(&self, a: E, b: E) -> E {
        T(self.eq, vec![self.nat(), a, b])
    }
    fn eq(&self, t: E, a: E, b: E) -> E {
        T(self.eq, vec![t, a, b])
    }
    fn ne(&self, a: E, b: E) -> E {
        G(self.not, vec![self.eqn(a, b)])
    }
    fn le(&self, a: E, b: E) -> E {
        G(self.le, vec![a, b])
    }
    fn length(&self, t: E, x: E) -> E {
        G(self.length, vec![t, x])
    }
    fn at(&self, c: E, i: E) -> E {
        G(self.content_at, vec![V("T"), c, i])
    }
    fn update(&self, c: E, i: E, v: E) -> E {
        G(self.update, vec![V("T"), c, i, v])
    }
    fn init(&self, v: E) -> E {
        C(self.init, vec![V("T"), v])
    }
    fn uninit(&self) -> E {
        C(self.uninit, vec![V("T")])
    }
    fn cells(&self, items: E) -> E {
        G(self.cells, vec![V("T"), items])
    }
    fn append(&self, l: E, r: E) -> E {
        G(self.append, vec![self.cell(V("T")), l, r])
    }
    fn replicate(&self, n: E, x: E) -> E {
        G(self.replicate, vec![self.cell(V("T")), n, x])
    }
    fn take(&self, n: E, c: E) -> E {
        G(self.take, vec![self.cell(V("T")), n, c])
    }
    fn drop(&self, n: E, c: E) -> E {
        G(self.drop, vec![self.cell(V("T")), n, c])
    }
    fn set_nth(&self, items: E, i: E, v: E) -> E {
        G(self.set_nth, vec![V("T"), items, i, v])
    }
    fn add(&self, a: E, b: E) -> E {
        G(self.add, vec![a, b])
    }
    fn sub(&self, a: E, b: E) -> E {
        G(self.sub, vec![a, b])
    }
}

/// The signature and its shorthands, before the binders of a test.
fn start() -> (Sig, W) {
    let s = Sig::new();
    let w = W::of(&s);
    (s, w)
}

/// True when the value is a call of `nth`.
fn is_nth<'r>(fx: &mut Fx<'r>, value: &Value<'r>) -> bool {
    fx.show(value).starts_with("nth(")
}

// ---- the names ------------------------------------------------------------------

#[test]
fn every_name_of_the_steps_is_read_from_the_signature() {
    let region = Region::new();
    let (s, w) = start();
    let fx = Fx::with(&region, s, &[]);
    assert_eq!(fx.names.content_at, w.content_at);
    assert_eq!(fx.names.update, w.update);
    assert_eq!(fx.names.length, w.length);
    assert_eq!(fx.names.init, w.init);
    assert_eq!(fx.names.uninit, w.uninit);
    assert_eq!(fx.names.list, w.list);
    assert_eq!(fx.names.eq_nat, w.eq_nat);
    for lemma in Lemma::ALL.into_iter().chain([Lemma::LengthTakeAny]) {
        let id = fx.names.lemma(lemma);
        let decl = id
            .and_then(|id| fx.cx.signature().global(id))
            .map(|decl| decl.name);
        let name = decl.map(|name| fx.s.b.text(name));
        assert_eq!(name.as_deref(), Some(lemma.name()));
    }
}

#[test]
fn a_signature_without_the_lemmas_gives_no_names() {
    let b = Builder::new();
    assert!(ContentNames::from_builtins(b.signature.builtins()).is_none());
    let (mut s, _) = start();
    s.b.signature
        .builtins_mut()
        .clear(Known::PreludeLengthOfDropIsDifference);
    assert!(ContentNames::from_builtins(s.b.signature.builtins()).is_none());
}

// ---- a read over a write ------------------------------------------------------------

#[test]
fn a_read_over_a_write_at_the_same_index_is_the_value_written() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("v", w.cell(V("T")), false),
            ("h", w.lt(V("i"), w.length(w.cell(V("T")), V("c"))), true),
        ],
    );
    let normal = fx.normalize(&w.at(w.update(V("c"), V("i"), V("v")), V("i")));
    let v = fx.value(&V("v"));
    assert!(fx.same(&normal.term, &v), "{}", fx.show(&normal.term));
    assert_eq!(
        Fx::rules(&normal),
        vec![Rule::Lemma(Lemma::ContentAtUpdateSame)]
    );
    assert_eq!(normal.steps.first().map(|step| step.sides.len()), Some(1));
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

#[test]
fn a_read_over_a_write_at_an_index_decided_equal_goes_through_cong() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("v", w.cell(V("T")), false),
            ("e", w.eqn(V("i"), V("j")), true),
            ("h", w.lt(V("i"), w.length(w.cell(V("T")), V("c"))), true),
        ],
    );
    let normal = fx.normalize(&w.at(w.update(V("c"), V("i"), V("v")), V("j")));
    let v = fx.value(&V("v"));
    assert!(fx.same(&normal.term, &v), "{}", fx.show(&normal.term));
    assert_eq!(normal.steps.first().map(|step| step.sides.len()), Some(2));
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

#[test]
fn a_read_over_a_write_at_another_index_is_the_cell_before() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("v", w.cell(V("T")), false),
            ("h", w.ne(V("i"), V("j")), true),
        ],
    );
    let normal = fx.normalize(&w.at(w.update(V("c"), V("i"), V("v")), V("j")));
    let before = fx.value(&w.at(V("c"), V("j")));
    assert!(fx.same(&normal.term, &before), "{}", fx.show(&normal.term));
    assert_eq!(
        Fx::rules(&normal),
        vec![Rule::Lemma(Lemma::ContentAtUpdateOther)]
    );
    assert!(normal.undecided.is_none());
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

/// A condition that names no binder, and that its own terms do not decide,
/// still reads the hypotheses in scope: the read at `j` over a write at
/// `k`, two numbers the signature declares and does not define, takes
/// `Not(Equal(k, j))` from `h` (`lang.md` 3.1).
#[test]
fn a_closed_condition_its_terms_do_not_decide_reads_the_hypotheses() {
    let region = Region::new();
    let (mut s, w) = start();
    let k = s.declare("k", w.nat());
    let j = s.declare("j", w.nat());
    let (k, j) = (G(k, vec![]), G(j, vec![]));
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("v", w.cell(V("T")), false),
            ("h", w.ne(k.clone(), j.clone()), true),
        ],
    );
    let normal = fx.normalize(&w.at(w.update(V("c"), k, V("v")), j.clone()));
    let before = fx.value(&w.at(V("c"), j));
    assert!(fx.same(&normal.term, &before), "{}", fx.show(&normal.term));
    assert_eq!(
        Fx::rules(&normal),
        vec![Rule::Lemma(Lemma::ContentAtUpdateOther)]
    );
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

#[test]
fn a_read_whose_index_is_decided_neither_way_takes_no_step_and_says_so() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("v", w.cell(V("T")), false),
        ],
    );
    let normal = fx.normalize(&w.at(w.update(V("c"), V("i"), V("v")), V("j")));
    assert!(normal.steps.is_empty());
    let Some((written, read)) = normal.undecided else {
        panic!("the undecided pair is not reported");
    };
    let (i, j) = (fx.value(&V("i")), fx.value(&V("j")));
    assert!(fx.same(&written, &i) && fx.same(&read, &j));
    fx.proved(&normal);
}

// ---- a swap -----------------------------------------------------------------------

/// Checks the proof of every leaf of a tree under the hypotheses of the
/// splits above it.
fn leaves_typed<'r>(fx: &mut Fx<'r>, w: &W, tree: &Tree<'r>) -> usize {
    match tree {
        Tree::Leaf { normal, proof } => {
            fx.typed(*proof, &normal.from, &normal.term);
            1
        }
        Tree::Split {
            left,
            right,
            same,
            other,
        } => {
            let mut count = 0;
            for (holds, side) in [(true, same), (false, other)] {
                let (a, b) = (*left, *right);
                let ty = {
                    let nat = fx.value(&w.nat());
                    let eq_head = lus_term::term::Term::own_type_con(w.eq);
                    let head = fx.cx.store_mut().add(eq_head, Origin::CHECKER);
                    let d = fx.locals.depth();
                    let args = [
                        ok(quote(&mut fx.cx, d, &nat, QuoteMode::Folded)),
                        ok(quote(&mut fx.cx, d, &a, QuoteMode::Folded)),
                        ok(quote(&mut fx.cx, d, &b, QuoteMode::Folded)),
                    ];
                    let range = fx.cx.store_mut().add_terms(&args);
                    let mut term = fx
                        .cx
                        .store_mut()
                        .add(lus_term::term::Term::App(head, range), Origin::CHECKER);
                    if !holds {
                        let not = fx
                            .cx
                            .store_mut()
                            .add(lus_term::term::Term::own_global(w.not), Origin::CHECKER);
                        let range = fx.cx.store_mut().add_terms(&[term]);
                        term = fx
                            .cx
                            .store_mut()
                            .add(lus_term::term::Term::App(not, range), Origin::CHECKER);
                    }
                    ok(eval(&fx.cx, fx.locals.env(), term))
                };
                let before = fx.locals.len();
                fx.locals.push_bound(ty);
                // The branch of the split states what it matched:
                // `Equal(Decision(P), decide_natural_equal(a, b), .Yes(field))`, or `.No`.
                let matched = {
                    let d = fx.locals.depth();
                    let (a, b) = (
                        ok(quote(&mut fx.cx, d, left, QuoteMode::Folded)),
                        ok(quote(&mut fx.cx, d, right, QuoteMode::Folded)),
                    );
                    let store = fx.cx.store_mut();
                    let nat_head =
                        store.add(lus_term::term::Term::own_type_con(w.nat), Origin::CHECKER);
                    let eq_head =
                        store.add(lus_term::term::Term::own_type_con(w.eq), Origin::CHECKER);
                    let args = store.add_terms(&[nat_head, a, b]);
                    let p = store.add(lus_term::term::Term::App(eq_head, args), Origin::CHECKER);
                    let dec_head =
                        store.add(lus_term::term::Term::own_type_con(w.dec), Origin::CHECKER);
                    let args = store.add_terms(&[p]);
                    let decision_ty =
                        store.add(lus_term::term::Term::App(dec_head, args), Origin::CHECKER);
                    let eq_nat =
                        store.add(lus_term::term::Term::own_global(w.eq_nat), Origin::CHECKER);
                    let args = store.add_terms(&[a, b]);
                    let decision =
                        store.add(lus_term::term::Term::App(eq_nat, args), Origin::CHECKER);
                    let ctors = fx
                        .cx
                        .signature()
                        .type_con(w.dec)
                        .map(|decl| decl.ctors.to_vec());
                    let Some(&[yes, no]) = ctors.as_deref() else {
                        panic!("Decision has two constructors");
                    };
                    let store = fx.cx.store_mut();
                    let ctor = store.add(
                        lus_term::term::Term::own_ctor(if holds { yes } else { no }),
                        Origin::CHECKER,
                    );
                    let field_var = store.add(
                        lus_term::term::Term::Var(lus_term::ids::Ix(0)),
                        Origin::CHECKER,
                    );
                    let args = store.add_terms(&[p, field_var]);
                    let taken = store.add(lus_term::term::Term::App(ctor, args), Origin::CHECKER);
                    let eq_head =
                        store.add(lus_term::term::Term::own_type_con(w.eq), Origin::CHECKER);
                    let args = store.add_terms(&[decision_ty, decision, taken]);
                    let term = store.add(lus_term::term::Term::App(eq_head, args), Origin::CHECKER);
                    ok(eval(&fx.cx, fx.locals.env(), term))
                };
                fx.locals.push_bound(matched);
                count += leaves_typed(fx, w, side);
                fx.locals.truncate(before);
            }
            count
        }
    }
}

#[test]
fn a_swap_of_two_cells_is_full_at_both_by_a_split() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("a", V("T"), false),
            ("b", V("T"), false),
            ("hi", w.lt(V("i"), w.length(w.cell(V("T")), V("c"))), true),
            ("hj", w.lt(V("j"), w.length(w.cell(V("T")), V("c"))), true),
        ],
    );
    // tmp = a[i]; a[i] = a[j]; a[j] = tmp, with a[i] holding `a` and a[j]
    // holding `b` before.
    let swapped = w.update(
        w.update(V("c"), V("i"), w.init(V("b"))),
        V("j"),
        w.init(V("a")),
    );
    let read_i = fx.value(&w.at(swapped.clone(), V("i")));
    let init = w.init;
    let answer = fx.scoped(|cx, scope| reach(cx, scope, &read_i, init));
    let Reach::Holds { tree, .. } = answer else {
        panic!("the swap is not full at i: {answer:?}");
    };
    let Tree::Split { same, other, .. } = &tree else {
        panic!("no split");
    };
    let (Tree::Leaf { normal: same, .. }, Tree::Leaf { normal: other, .. }) = (&**same, &**other)
    else {
        panic!("a side split again");
    };
    let (a, b) = (fx.value(&w.init(V("a"))), fx.value(&w.init(V("b"))));
    assert!(fx.same(&same.term, &a), "{}", fx.show(&same.term));
    assert!(fx.same(&other.term, &b), "{}", fx.show(&other.term));
    assert_eq!(leaves_typed(&mut fx, &w, &tree), 2);

    let read_j = fx.value(&w.at(swapped, V("j")));
    let answer = fx.scoped(|cx, scope| reach(cx, scope, &read_j, init));
    let Reach::Holds {
        tree: Tree::Leaf { normal, .. },
        ..
    } = answer
    else {
        panic!("a[j] is read without a split: {answer:?}");
    };
    assert!(fx.same(&normal.term, &a));
}

#[test]
fn a_swap_leaves_a_third_cell_as_it_was() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("k", w.nat(), false),
            ("a", V("T"), false),
            ("b", V("T"), false),
            ("hi", w.ne(V("i"), V("k")), true),
            ("hj", w.ne(V("j"), V("k")), true),
        ],
    );
    let swapped = w.update(
        w.update(V("c"), V("i"), w.init(V("b"))),
        V("j"),
        w.init(V("a")),
    );
    let normal = fx.normalize(&w.at(swapped, V("k")));
    let before = fx.value(&w.at(V("c"), V("k")));
    assert!(fx.same(&normal.term, &before), "{}", fx.show(&normal.term));
    assert_eq!(normal.steps.len(), 2);
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

// ---- parent[x] = parent[parent[x]] ---------------------------------------------------

#[test]
fn a_write_of_a_cell_read_through_another_is_read_back() {
    let region = Region::new();
    let (s, w) = start();
    let len = |w: &W| w.length(V("T"), V("items"));
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("items", w.list(V("T")), false),
            ("x", w.nat(), false),
            ("hx", w.lt(V("x"), len(&w)), true),
            ("y", w.nat(), false),
            ("hy", w.lt(V("y"), len(&w)), true),
            ("u", w.nat(), false),
            ("hu", w.ne(V("x"), V("u")), true),
            ("hub", w.lt(V("u"), len(&w)), true),
        ],
    );
    // parent[x], then parent[parent[x]], which is at `y`.
    let parent = fx.value(&w.cells(V("items")));
    let (x, y, u) = (fx.value(&V("x")), fx.value(&V("y")), fx.value(&V("u")));
    let first = fx.scoped(|cx, scope| full(cx, scope, &parent, &x));
    let Some((px, proof)) = first else {
        panic!("parent[x] is not full");
    };
    assert!(is_nth(&mut fx, &px));
    let read_x = fx.value(&w.at(w.cells(V("items")), V("x")));
    let init_px = {
        let t = fx.value(&V("T"));
        let head = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::own_ctor(w.init), Origin::CHECKER);
        let d = fx.locals.depth();
        let args = [
            ok(quote(&mut fx.cx, d, &t, QuoteMode::Folded)),
            ok(quote(&mut fx.cx, d, &px, QuoteMode::Folded)),
        ];
        let range = fx.cx.store_mut().add_terms(&args);
        let term = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::App(head, range), Origin::CHECKER);
        ok(eval(&fx.cx, fx.locals.env(), term))
    };
    fx.typed(proof, &read_x, &init_px);
    let second = fx.scoped(|cx, scope| full(cx, scope, &parent, &y));
    let Some((ppx, _)) = second else {
        panic!("parent[parent[x]] is not full");
    };
    // parent[x] = parent[parent[x]]
    let written = {
        let d = fx.locals.depth();
        let ppx_term = ok(quote(&mut fx.cx, d, &ppx, QuoteMode::Folded));
        let t = fx.term(&V("T"));
        let init_head = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::own_ctor(w.init), Origin::CHECKER);
        let range = fx.cx.store_mut().add_terms(&[t, ppx_term]);
        let cell = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::App(init_head, range), Origin::CHECKER);
        let (t, c, i) = (
            fx.term(&V("T")),
            fx.term(&w.cells(V("items"))),
            fx.term(&V("x")),
        );
        let head = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::own_global(w.update), Origin::CHECKER);
        let range = fx.cx.store_mut().add_terms(&[t, c, i, cell]);
        let term = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::App(head, range), Origin::CHECKER);
        ok(eval(&fx.cx, fx.locals.env(), term))
    };
    let again = fx.scoped(|cx, scope| full(cx, scope, &written, &x));
    let Some((back, _)) = again else {
        panic!("parent[x] is not full after the write");
    };
    assert!(fx.same(&back, &ppx), "{}", fx.show(&back));
    let untouched = fx.scoped(|cx, scope| full(cx, scope, &written, &u));
    let Some((other, _)) = untouched else {
        panic!("parent[u] is not full after the write");
    };
    assert!(is_nth(&mut fx, &other));
}

// ---- get after set on a ArrayList's content ---------------------------------------------------

/// The content of a `ArrayList` after `set(index, x)`:
/// `update(append(cells(items), [.Uninitialized; spare]), index, .Initialized(x))`.
fn vec_after_set(w: &W) -> E {
    w.update(
        w.append(w.cells(V("items")), w.replicate(V("spare"), w.uninit())),
        V("index"),
        w.init(V("x")),
    )
}

fn vec_scope<'r>(region: &'r Region, s: Sig, w: &W, more: &[(&'static str, E, bool)]) -> Fx<'r> {
    let mut binders = vec![
        ("T", Sort, false),
        ("items", w.list(V("T")), false),
        ("spare", w.nat(), false),
        ("index", w.nat(), false),
        ("x", V("T"), false),
        (
            "in_bounds",
            w.lt(V("index"), w.length(V("T"), V("items"))),
            true,
        ),
    ];
    binders.extend_from_slice(more);
    Fx::with(region, s, &binders)
}

#[test]
fn get_after_set_on_a_vec_reads_what_was_set() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = vec_scope(&region, s, &w, &[]);
    let content = fx.value(&vec_after_set(&w));
    let index = fx.value(&V("index"));
    let got = fx.scoped(|cx, scope| full(cx, scope, &content, &index));
    let Some((value, proof)) = got else {
        panic!("the cell set is not full");
    };
    let x = fx.value(&V("x"));
    assert!(fx.same(&value, &x), "{}", fx.show(&value));
    let read = fx.value(&w.at(vec_after_set(&w), V("index")));
    let init_x = fx.value(&w.init(V("x")));
    fx.typed(proof, &read, &init_x);
}

#[test]
fn get_after_set_at_another_index_reads_the_item() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = vec_scope(
        &region,
        s,
        &w,
        &[
            ("j", w.nat(), false),
            ("apart", w.ne(V("index"), V("j")), true),
            ("j_in", w.lt(V("j"), w.length(V("T"), V("items"))), true),
        ],
    );
    let normal = fx.normalize(&w.at(vec_after_set(&w), V("j")));
    assert_eq!(
        Fx::rules(&normal),
        vec![
            Rule::Lemma(Lemma::ContentAtUpdateOther),
            Rule::Lemma(Lemma::ContentAtAppendLeft),
            Rule::Lemma(Lemma::ContentAtContents),
        ]
    );
    // The printer hides `.Initialized` (`lang.md` 2.10), so the head is read off
    // the value.
    let shown = fx.show(&normal.term);
    assert!(
        matches!(normal.term, Value::Ctor(id, ..) if id == w.init) && shown.starts_with("nth("),
        "{shown}"
    );
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

#[test]
fn a_read_past_the_items_of_a_vec_is_uninit() {
    let region = Region::new();
    let (s, w) = start();
    let len = w.length(V("T"), V("items"));
    let mut fx = vec_scope(
        &region,
        s,
        &w,
        &[
            ("m", w.nat(), false),
            ("past", w.le(len.clone(), V("m")), true),
            ("room", w.lt(V("m"), w.add(len, V("spare"))), true),
        ],
    );
    let normal = fx.normalize(&w.at(
        w.append(w.cells(V("items")), w.replicate(V("spare"), w.uninit())),
        V("m"),
    ));
    let uninit = fx.value(&w.uninit());
    assert!(fx.same(&normal.term, &uninit), "{}", fx.show(&normal.term));
    assert_eq!(
        Fx::rules(&normal),
        vec![
            Rule::Lemma(Lemma::ContentAtAppendRight),
            Rule::Lemma(Lemma::LengthContents),
            Rule::Lemma(Lemma::ContentAtReplicate),
        ]
    );
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

#[test]
fn a_store_in_the_items_of_a_vec_is_a_set_nth() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = vec_scope(&region, s, &w, &[]);
    let normal = fx.normalize(&vec_after_set(&w));
    assert_eq!(Fx::rules(&normal), vec![Rule::Lemma(Lemma::SetNthAppend)]);
    let wanted = fx.value(&w.append(
        w.cells(w.set_nth(V("items"), V("index"), V("x"))),
        w.replicate(V("spare"), w.uninit()),
    ));
    assert!(fx.same(&normal.term, &wanted), "{}", fx.show(&normal.term));
    fx.proved(&normal);
}

#[test]
fn the_length_of_a_vec_after_set_is_its_items_and_its_spare() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = vec_scope(&region, s, &w, &[]);
    let normal = fx.normalize(&w.length(w.cell(V("T")), vec_after_set(&w)));
    let wanted = fx.value(&w.add(w.length(V("T"), V("items")), V("spare")));
    assert!(fx.same(&normal.term, &wanted), "{}", fx.show(&normal.term));
    assert_eq!(
        Fx::rules(&normal),
        vec![
            Rule::Lemma(Lemma::LengthUpdate),
            Rule::Lemma(Lemma::LengthAppend),
            Rule::Lemma(Lemma::LengthContents),
            Rule::Lemma(Lemma::LengthReplicate),
        ]
    );
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

#[test]
fn the_length_of_a_set_nth_is_the_length_of_the_items() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = vec_scope(&region, s, &w, &[]);
    let normal = fx.normalize(&w.length(V("T"), w.set_nth(V("items"), V("index"), V("x"))));
    let wanted = fx.value(&w.length(V("T"), V("items")));
    assert!(fx.same(&normal.term, &wanted));
    assert_eq!(Fx::rules(&normal), vec![Rule::Lemma(Lemma::LengthSetNth)]);
    fx.proved(&normal);
}

// ---- the pieces of a split ----------------------------------------------------------------

fn pieces_scope<'r>(region: &'r Region, s: Sig, w: &W, more: &[(&'static str, E, bool)]) -> Fx<'r> {
    let mut binders = vec![
        ("T", Sort, false),
        ("items", w.list(V("T")), false),
        ("cut", w.nat(), false),
        ("fits", w.le(V("cut"), w.length(V("T"), V("items"))), true),
        ("i", w.nat(), false),
    ];
    binders.extend_from_slice(more);
    Fx::with(region, s, &binders)
}

#[test]
fn a_read_of_the_right_piece_of_a_split_reads_past_the_cut() {
    let region = Region::new();
    let (s, w) = start();
    let rest = w.sub(w.length(V("T"), V("items")), V("cut"));
    let mut fx = pieces_scope(&region, s, &w, &[("in_right", w.lt(V("i"), rest), true)]);
    let right = fx.value(&w.drop(V("cut"), w.cells(V("items"))));
    let i = fx.value(&V("i"));
    let got = fx.scoped(|cx, scope| full(cx, scope, &right, &i));
    let Some((value, proof)) = got else {
        panic!("the right piece is not full");
    };
    let shown = fx.show(&value);
    assert!(
        shown.starts_with("nth(") && shown.contains("natural_sum("),
        "{shown}"
    );
    let read = fx.value(&w.at(w.drop(V("cut"), w.cells(V("items"))), V("i")));
    let init = {
        let t = fx.value(&V("T"));
        let d = fx.locals.depth();
        let head = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::own_ctor(w.init), Origin::CHECKER);
        let args = [
            ok(quote(&mut fx.cx, d, &t, QuoteMode::Folded)),
            ok(quote(&mut fx.cx, d, &value, QuoteMode::Folded)),
        ];
        let range = fx.cx.store_mut().add_terms(&args);
        let term = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::App(head, range), Origin::CHECKER);
        ok(eval(&fx.cx, fx.locals.env(), term))
    };
    fx.typed(proof, &read, &init);
}

#[test]
fn a_read_of_the_left_piece_of_a_split_reads_the_same_cell() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = pieces_scope(&region, s, &w, &[("in_left", w.lt(V("i"), V("cut")), true)]);
    let normal = fx.normalize(&w.at(w.take(V("cut"), w.cells(V("items"))), V("i")));
    assert_eq!(
        Fx::rules(&normal),
        vec![
            Rule::Lemma(Lemma::ContentAtTake),
            Rule::Lemma(Lemma::ContentAtContents)
        ]
    );
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

#[test]
fn the_lengths_of_the_pieces_are_the_cut_and_the_rest() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = pieces_scope(&region, s, &w, &[]);
    let left = fx.normalize(&w.length(w.cell(V("T")), w.take(V("cut"), w.cells(V("items")))));
    let cut = fx.value(&V("cut"));
    assert!(fx.same(&left.term, &cut), "{}", fx.show(&left.term));
    assert_eq!(
        left.steps.first().map(|step| step.rule),
        Some(Rule::Lemma(Lemma::LengthTake))
    );
    fx.proved(&left);
    let right = fx.normalize(&w.length(w.cell(V("T")), w.drop(V("cut"), w.cells(V("items")))));
    let rest = fx.value(&w.sub(w.length(V("T"), V("items")), V("cut")));
    assert!(fx.same(&right.term, &rest), "{}", fx.show(&right.term));
    fx.proved(&right);
}

// ---- hypotheses and the closure --------------------------------------------------------

#[test]
fn a_content_stated_by_a_hypothesis_is_read_through_it() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("items", w.list(V("T")), false),
            ("c", w.cells_ty(), false),
            (
                "full",
                w.eq(w.cells_ty(), V("c"), w.cells(V("items"))),
                true,
            ),
            ("i", w.nat(), false),
            ("hi", w.lt(V("i"), w.length(V("T"), V("items"))), true),
        ],
    );
    let normal = fx.normalize(&w.at(V("c"), V("i")));
    assert_eq!(
        Fx::rules(&normal),
        vec![Rule::Hypothesis(0), Rule::Lemma(Lemma::ContentAtContents)]
    );
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

#[test]
fn an_uninit_cell_is_not_full() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("n", w.nat(), false),
            ("i", w.nat(), false),
            ("hi", w.lt(V("i"), V("n")), true),
        ],
    );
    let content = fx.value(&w.replicate(V("n"), w.uninit()));
    let i = fx.value(&V("i"));
    let got = fx.scoped(|cx, scope| full(cx, scope, &content, &i));
    assert!(got.is_none());
}

// ---- the limit of splits -----------------------------------------------------------------

/// Writes of `a` at `count` indices that nothing decides, over a full array,
/// read at `j`.
fn many_writes(region: &Region, count: usize) -> (Fx<'_>, Value<'_>, CtorId) {
    const INDICES: [&str; 10] = ["i0", "i1", "i2", "i3", "i4", "i5", "i6", "i7", "i8", "i9"];
    let (s, w) = start();
    let mut binders = vec![
        ("T", Sort, false),
        ("items", w.list(V("T")), false),
        ("a", V("T"), false),
        ("j", w.nat(), false),
        ("hj", w.lt(V("j"), w.length(V("T"), V("items"))), true),
    ];
    let mut content = w.cells(V("items"));
    for name in INDICES.iter().take(count) {
        binders.push((name, w.nat(), false));
        content = w.update(content, V(name), w.init(V("a")));
    }
    let init = w.init;
    let mut fx = Fx::with(region, s, &binders);
    let read = fx.value(&w.at(content, V("j")));
    (fx, read, init)
}

fn splits_of(tree: &Tree) -> u32 {
    match tree {
        Tree::Leaf { .. } => 0,
        Tree::Split { same, other, .. } => 1 + splits_of(same) + splits_of(other),
    }
}

#[test]
fn nine_splits_are_taken_under_the_work_of_a_definition() {
    let region = Region::new();
    let (mut fx, read, init) = many_writes(&region, 9);
    let answer = fx.scoped(|cx, scope| reach(cx, scope, &read, init));
    let Reach::Holds { tree, .. } = answer else {
        panic!("nine splits are refused: {answer:?}");
    };
    assert_eq!(splits_of(&tree), 9);
}

#[test]
fn a_split_past_the_work_of_a_definition_is_the_limit() {
    // Each split is charged to the work of the definition (`lang.md` 4.6):
    // with work for three, the fourth is the limit.
    let region = Region::new();
    let (mut fx, read, init) = many_writes(&region, 9);
    // The work runs out in a split, or in the evaluation that reads one:
    // either way the question is not answered.
    let limited = fx.scoped(|cx, scope| {
        cx.set_work(3 * lus_core::eval::SEARCH_STEP);
        match reach(cx, scope, &read, init) {
            Ok(Reach::Limit { pairs }) => Ok(!pairs.is_empty()),
            Err(CoreError::TooDeep) => Ok(true),
            Ok(_) => Ok(false),
            Err(other) => Err(other),
        }
    });
    assert!(limited, "a split past the work is taken");
}

#[test]
fn a_side_that_does_not_give_the_constructor_fails_with_its_cases() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("a", V("T"), false),
            ("hi", w.lt(V("i"), w.length(w.cell(V("T")), V("c"))), true),
        ],
    );
    // Under `i != j` the cell is `c`'s, which nothing says is full.
    let read = fx.value(&w.at(w.update(V("c"), V("i"), w.init(V("a"))), V("j")));
    let init = w.init;
    let answer = fx.scoped(|cx, scope| reach(cx, scope, &read, init));
    let Reach::Fails { cases, .. } = answer else {
        panic!("the side under i != j holds: {answer:?}");
    };
    assert_eq!(cases.len(), 1);
    assert_eq!(cases.first().map(|case| case.2), Some(false));
}

#[test]
fn two_stores_then_a_read_of_the_first_reads_what_it_stored() {
    let region = Region::new();
    // The inner store is read over, not turned into a `set_nth`, which would
    // leave `nth(set_nth(items, index, x), index, _)` where `x` is known.
    let (s, w) = start();
    let mut fx = vec_scope(
        &region,
        s,
        &w,
        &[
            ("j", w.nat(), false),
            ("y", V("T"), false),
            ("apart", w.ne(V("j"), V("index")), true),
        ],
    );
    let twice = w.update(vec_after_set(&w), V("j"), w.init(V("y")));
    let normal = fx.normalize(&w.at(twice, V("index")));
    let init_x = fx.value(&w.init(V("x")));
    assert!(fx.same(&normal.term, &init_x), "{}", fx.show(&normal.term));
    assert_eq!(
        Fx::rules(&normal),
        vec![
            Rule::Lemma(Lemma::ContentAtUpdateOther),
            Rule::Lemma(Lemma::ContentAtUpdateSame),
        ]
    );
    fx.steps_typed(&normal);
    fx.proved(&normal);
}

// ---- the proof of a split -----------------------------------------------------------------

/// `.Initialized(v)` as a value of the test, for a value `v` of the scope.
fn init_of<'r>(fx: &mut Fx<'r>, w: &W, v: &Value<'r>) -> Value<'r> {
    let t = fx.value(&V("T"));
    let d = fx.locals.depth();
    let head = fx
        .cx
        .store_mut()
        .add(lus_term::term::Term::own_ctor(w.init), Origin::CHECKER);
    let args = [
        ok(quote(&mut fx.cx, d, &t, QuoteMode::Folded)),
        ok(quote(&mut fx.cx, d, v, QuoteMode::Folded)),
    ];
    let range = fx.cx.store_mut().add_terms(&args);
    let term = fx
        .cx
        .store_mut()
        .add(lus_term::term::Term::App(head, range), Origin::CHECKER);
    ok(eval(&fx.cx, fx.locals.env(), term))
}

fn is_match(fx: &Fx<'_>, proof: TermId) -> bool {
    matches!(
        fx.cx.store().term(proof),
        Some(lus_term::term::Term::Match(_))
    )
}

#[test]
fn a_split_whose_sides_agree_has_one_proof_typed_by_the_core() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("a", V("T"), false),
            ("hi", w.lt(V("i"), w.length(w.cell(V("T")), V("c"))), true),
        ],
    );
    // a[i] = a; a[j] = a; then a[i] is `a` whether or not `i` is `j`.
    let twice = w.update(
        w.update(V("c"), V("i"), w.init(V("a"))),
        V("j"),
        w.init(V("a")),
    );
    let read = fx.value(&w.at(twice, V("i")));
    let init = w.init;
    let answer = fx.scoped(|cx, scope| reach(cx, scope, &read, init));
    let Reach::Holds {
        tree,
        joined: Some(joined),
    } = answer
    else {
        panic!("the two sides do not join: {answer:?}");
    };
    assert_eq!(splits_of(&tree), 1);
    let init_a = fx.value(&w.init(V("a")));
    assert!(fx.same(&joined.term, &init_a), "{}", fx.show(&joined.term));
    assert!(is_match(&fx, joined.proof));
    fx.typed(joined.proof, &read, &init_a);

    let got = fx.scoped(|cx, scope| full_content(cx, scope, &read));
    let Some((value, proof)) = got else {
        panic!("the cell is not full");
    };
    let a = fx.value(&V("a"));
    assert!(fx.same(&value, &a));
    fx.typed(proof, &read, &init_a);
}

#[test]
fn a_split_whose_sides_differ_has_no_single_value() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("a", V("T"), false),
            ("b", V("T"), false),
            ("hi", w.lt(V("i"), w.length(w.cell(V("T")), V("c"))), true),
        ],
    );
    let swapped = w.update(
        w.update(V("c"), V("i"), w.init(V("b"))),
        V("j"),
        w.init(V("a")),
    );
    let read = fx.value(&w.at(swapped, V("i")));
    let init = w.init;
    let answer = fx.scoped(|cx, scope| reach(cx, scope, &read, init));
    let Reach::Holds { joined, .. } = answer else {
        panic!("a side is not full: {answer:?}");
    };
    assert!(joined.is_none());
    let got = fx.scoped(|cx, scope| full_content(cx, scope, &read));
    assert!(got.is_none());
}

#[test]
fn a_read_after_a_swap_at_an_index_undecided_against_both() {
    let region = Region::new();
    let (s, w) = start();
    let len = w.length(V("T"), V("items"));
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("items", w.list(V("T")), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("k", w.nat(), false),
            ("a", V("T"), false),
            ("b", V("T"), false),
            ("hk", w.lt(V("k"), len), true),
        ],
    );
    // a[i] and a[j] swapped, holding `b` and `a`; a[k] is one of the two or
    // what it was, and each side is full with a value of its own.
    let swapped = w.update(
        w.update(w.cells(V("items")), V("i"), w.init(V("b"))),
        V("j"),
        w.init(V("a")),
    );
    let read = fx.value(&w.at(swapped.clone(), V("k")));
    let init = w.init;
    let answer = fx.scoped(|cx, scope| reach(cx, scope, &read, init));
    let Reach::Holds { tree, joined } = answer else {
        panic!("a side is not full: {answer:?}");
    };
    assert_eq!(splits_of(&tree), 2);
    assert!(joined.is_none());
    assert_eq!(leaves_typed(&mut fx, &w, &tree), 3);
    let (content, k) = (fx.value(&swapped), fx.value(&V("k")));
    let got = fx.scoped(|cx, scope| full(cx, scope, &content, &k));
    assert!(got.is_none(), "a read with three values is full");
}

#[test]
fn a_swap_of_equal_cells_read_at_an_undecided_index_is_full() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("n", w.nat(), false),
            ("i", w.nat(), false),
            ("j", w.nat(), false),
            ("k", w.nat(), false),
            ("a", V("T"), false),
            ("hi", w.lt(V("i"), V("n")), true),
            ("hk", w.lt(V("k"), V("n")), true),
        ],
    );
    let content = w.update(
        w.update(w.replicate(V("n"), w.init(V("a"))), V("i"), w.init(V("a"))),
        V("j"),
        w.init(V("a")),
    );
    let read = fx.value(&w.at(content.clone(), V("k")));
    let (content, k) = (fx.value(&content), fx.value(&V("k")));
    let got = fx.scoped(|cx, scope| full(cx, scope, &content, &k));
    let Some((value, proof)) = got else {
        panic!("the cell is not full");
    };
    let a = fx.value(&V("a"));
    assert!(fx.same(&value, &a), "{}", fx.show(&value));
    assert!(is_match(&fx, proof));
    let init_a = fx.value(&w.init(V("a")));
    fx.typed(proof, &read, &init_a);
}

#[test]
fn a_value_read_and_written_at_an_undecided_index_is_read_again() {
    let region = Region::new();
    // x = a[k]; a[i] = x; a[k] is x on both sides of `i == k`: the bound of
    // the read under `i != k` is decided without the split, so it is the
    // bound of the first read.
    let (s, w) = start();
    let len = || w.length(V("T"), V("items"));
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("items", w.list(V("T")), false),
            ("k", w.nat(), false),
            ("hk", w.lt(V("k"), len()), true),
            ("i", w.nat(), false),
            ("hi", w.lt(V("i"), len()), true),
        ],
    );
    let (parent, k) = (fx.value(&w.cells(V("items"))), fx.value(&V("k")));
    let first = fx.scoped(|cx, scope| full(cx, scope, &parent, &k));
    let Some((x, _)) = first else {
        panic!("a[k] is not full");
    };
    let init_x = init_of(&mut fx, &w, &x);
    let written = {
        let d = fx.locals.depth();
        let cell = ok(quote(&mut fx.cx, d, &init_x, QuoteMode::Folded));
        let (t, c, i) = (
            fx.term(&V("T")),
            fx.term(&w.cells(V("items"))),
            fx.term(&V("i")),
        );
        let head = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::own_global(w.update), Origin::CHECKER);
        let range = fx.cx.store_mut().add_terms(&[t, c, i, cell]);
        let term = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::App(head, range), Origin::CHECKER);
        ok(eval(&fx.cx, fx.locals.env(), term))
    };
    let again = fx.scoped(|cx, scope| full(cx, scope, &written, &k));
    let Some((back, proof)) = again else {
        panic!("a[k] is not full after the write");
    };
    assert!(fx.same(&back, &x), "{}", fx.show(&back));
    assert!(is_match(&fx, proof));
    let read = {
        let d = fx.locals.depth();
        let content = ok(quote(&mut fx.cx, d, &written, QuoteMode::Folded));
        let (t, k) = (fx.term(&V("T")), fx.term(&V("k")));
        let head = fx.cx.store_mut().add(
            lus_term::term::Term::own_global(w.content_at),
            Origin::CHECKER,
        );
        let range = fx.cx.store_mut().add_terms(&[t, content, k]);
        let term = fx
            .cx
            .store_mut()
            .add(lus_term::term::Term::App(head, range), Origin::CHECKER);
        ok(eval(&fx.cx, fx.locals.env(), term))
    };
    fx.typed(proof, &read, &init_x);
}

// ---- the hypotheses in normal form ---------------------------------------------------------

#[test]
fn full_content_reads_a_hypothesis_brought_to_normal_form() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("items", w.list(V("T")), false),
            ("i", w.nat(), false),
            ("hi", w.lt(V("i"), w.length(V("T"), V("items"))), true),
            ("x", w.cell(V("T")), false),
            (
                "h",
                w.eq(w.cell(V("T")), V("x"), w.at(w.cells(V("items")), V("i"))),
                true,
            ),
        ],
    );
    // `x` is `content_at(cells(items), i)`, which is full only after a step.
    let x = fx.value(&V("x"));
    let got = fx.scoped(|cx, scope| full_content(cx, scope, &x));
    let Some((value, proof)) = got else {
        panic!("the cell the hypothesis states is not full");
    };
    assert!(is_nth(&mut fx, &value), "{}", fx.show(&value));
    let init = init_of(&mut fx, &w, &value);
    fx.typed(proof, &x, &init);
}

#[test]
fn full_content_reads_a_hypothesis_whose_left_side_takes_a_step() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("c", w.cells_ty(), false),
            ("i", w.nat(), false),
            ("hi", w.lt(V("i"), w.length(w.cell(V("T")), V("c"))), true),
            ("v", w.cell(V("T")), false),
            ("y", w.cell(V("T")), false),
            ("a", V("T"), false),
            (
                "h",
                w.eq(
                    w.cell(V("T")),
                    w.at(w.update(V("c"), V("i"), V("v")), V("i")),
                    w.init(V("a")),
                ),
                true,
            ),
            ("same", w.eq(w.cell(V("T")), V("y"), V("v")), true),
        ],
    );
    // `h` says the cell written is `.Initialized(a)`; its left side is `v` after a
    // step, so `y`, which is `v`, is full.
    let y = fx.value(&V("y"));
    let got = fx.scoped(|cx, scope| full_content(cx, scope, &y));
    let Some((value, proof)) = got else {
        panic!("the cell is not full");
    };
    let a = fx.value(&V("a"));
    assert!(fx.same(&value, &a), "{}", fx.show(&value));
    let init_a = fx.value(&w.init(V("a")));
    fx.typed(proof, &y, &init_a);
}

// ---- the goal `Full` ------------------------------------------------------------------------

/// The goal `Full(T, content)` decided where the test stands: its proof,
/// typed by the core and compared with the goal.
fn decided_full(fx: &mut Fx<'_>, content: &E) -> Option<TermId> {
    let full = fx.s.full;
    let goal = fx.value(&T(full, vec![V("T"), content.clone()]));
    let found = fx.scoped(|cx, scope| lus_decide::full::decide(cx, scope, &goal))?;
    let proof = ok(lus_decide::full::proof(&mut fx.cx, &found, None))?;
    let proved = ok(type_of(&mut fx.cx, &mut fx.levels, &mut fx.locals, proof));
    if !fx.same(&proved, &goal) {
        let (a, b) = (fx.show(&proved), fx.show(&goal));
        panic!("the proof proves {a}, not {b}");
    }
    Some(proof)
}

#[test]
fn a_content_that_is_a_value_is_full() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(&region, s, &[("T", Sort, false), ("v", V("T"), false)]);
    assert!(decided_full(&mut fx, &w.init(V("v"))).is_some());
}

#[test]
fn a_content_the_steps_bring_to_a_value_is_full() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[
            ("T", Sort, false),
            ("p_in", w.cell(V("T")), false),
            ("p_val", V("T"), false),
            (
                "entry",
                w.eq(w.cell(V("T")), V("p_in"), w.init(V("p_val"))),
                true,
            ),
        ],
    );
    // The closure over `entry` gives `p_in` the constructor `.Initialized`.
    assert!(decided_full(&mut fx, &V("p_in")).is_some());
}

#[test]
fn a_content_that_is_empty_or_stuck_is_not_full() {
    let region = Region::new();
    let (s, w) = start();
    let mut fx = Fx::with(
        &region,
        s,
        &[("T", Sort, false), ("held", w.cell(V("T")), false)],
    );
    assert!(decided_full(&mut fx, &w.uninit()).is_none());
    assert!(decided_full(&mut fx, &V("held")).is_none());
    // A type that is no `Full` is no goal of this form.
    let other = fx.value(&w.cell(V("T")));
    assert!(ok(lus_decide::full::full_goal(&fx.cx, &other)).is_none());
    let got = fx.scoped(|cx, scope| lus_decide::full::decide(cx, scope, &other));
    assert!(got.is_none());
}
