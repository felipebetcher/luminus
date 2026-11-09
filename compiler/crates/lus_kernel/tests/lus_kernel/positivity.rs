//! Strict positivity (`lang.md` 2.4) on type formers built by hand: a type
//! occurs in its fields only at the head or to the right of an arrow, and a
//! parameter the table marks positive is used only there too.

use lus_core::eval::Cx;
use lus_core::meta::MetaStore;
use lus_core::region::Region;
use lus_core::testing::{Arm, Builder};
use lus_kernel::positivity::check_positivity;
use lus_kernel::{Kernel, Refusal, Why};
use lus_term::check::CheckInfo;
use lus_term::ids::{CtorId, GlobalId, Mark, Origin, TermId, TypeConId};
use lus_term::term::{PiClass, Term};

/// A builder that holds `Natural`, which the fields below use.
struct Types {
    b: Builder,
    nat: TypeConId,
}

impl Types {
    fn new() -> Self {
        let mut b = Builder::new();
        let nat = b.declare_type("Natural", &[], &[]);
        let nat_ty = b.type_con(nat);
        b.declare_ctor(nat, "zero", &[], &[]);
        let pred = b.binder(Mark::Many, "predecessor", nat_ty);
        b.declare_ctor(nat, "successor", &[pred], &[]);
        Types { b, nat }
    }

    /// A type former with one parameter `T: Type`.
    fn with_param(&mut self, name: &str) -> TypeConId {
        let sort = self.b.sort();
        let param = self.b.erased("T", sort);
        self.b.declare_type(name, &[param], &[])
    }

    /// `List(T) { nil; cons(free head: T, free tail: List(T)) }`.
    fn list(&mut self) -> TypeConId {
        let list = self.with_param("List");
        self.b.declare_ctor(list, "nil", &[], &[]);
        let head_ty = self.b.var(0);
        let head = self.b.binder(Mark::Many, "head", head_ty);
        let former = self.b.type_con(list);
        let param = self.b.var(1);
        let tail_ty = self.b.app(former, &[param]);
        let tail = self.b.binder(Mark::Many, "tail", tail_ty);
        self.b.declare_ctor(list, "cons", &[head, tail], &[]);
        list
    }

    /// `function (x: domain) -> Natural`, standing at `origin`.
    fn arrow_from(&mut self, domain: Term, origin: Origin) -> lus_term::ids::TermId {
        let domain = self.b.add(domain);
        let x = self.b.binder(Mark::Many, "x", domain);
        let nat = self.b.type_con(self.nat);
        let telescope = self.b.telescope(&[x]);
        self.b
            .add_at(Term::Pi(telescope, nat, PiClass::Computed), origin)
    }

    /// The check of `id`, with the table of positive parameters given for
    /// each type former that has an entry.
    fn check(&self, id: TypeConId, table: &[(TypeConId, Vec<bool>)]) -> Result<(), Refusal> {
        let mut info = CheckInfo::default();
        let count = self.b.signature.type_con_count() as usize;
        info.positive_params = vec![Vec::new(); count];
        for (former, row) in table {
            if let Some(slot) = info.positive_params.get_mut(former.index() as usize) {
                *slot = row.clone();
            }
        }
        let mut kernel = Kernel::new(&self.b.store, &self.b.signature, &info);
        check_positivity(&mut kernel, id)
    }
}

fn why(result: Result<(), Refusal>) -> Option<Why> {
    result.err().map(|refusal| refusal.why)
}

#[test]
fn a_list_is_positive_in_itself_and_in_its_parameter() {
    let mut types = Types::new();
    let list = types.list();
    assert_eq!(types.check(list, &[(list, vec![true])]), Ok(()));
    assert_eq!(types.check(list, &[(list, vec![false])]), Ok(()));
}

#[test]
fn a_type_to_the_left_of_an_arrow_is_refused() {
    // type Bad { bad(f: function (x: Bad) -> Natural) }
    let mut types = Types::new();
    let bad = types.b.declare_type("Bad", &[], &[]);
    let field_ty = types.arrow_from(Term::own_type_con(bad), Origin(7));
    let f = types.b.binder(Mark::Many, "f", field_ty);
    let ctor = types.b.declare_ctor(bad, "bad", &[f], &[]);
    let refused = types.check(bad, &[]).err();
    assert_eq!(
        refused.as_ref().map(|refusal| refusal.why),
        Some(Why::Positivity { ctor, field: 0 })
    );
    assert_eq!(
        refused.as_ref().map(|refusal| refusal.origin),
        Some(Origin(7))
    );
}

#[test]
fn a_type_to_the_right_of_an_arrow_passes() {
    // type Tree { leaf; node(kids: function (x: Natural) -> Tree) }, as `Accessible`.
    let mut types = Types::new();
    let tree = types.b.declare_type("Tree", &[], &[]);
    types.b.declare_ctor(tree, "leaf", &[], &[]);
    let nat = types.b.type_con(types.nat);
    let x = types.b.binder(Mark::Many, "x", nat);
    let result = types.b.type_con(tree);
    let kids_ty = types.b.pi(&[x], result);
    let kids = types.b.binder(Mark::Many, "kids", kids_ty);
    types.b.declare_ctor(tree, "node", &[kids], &[]);
    assert_eq!(types.check(tree, &[]), Ok(()));
}

#[test]
fn a_parameter_used_in_a_domain_is_not_positive() {
    // type P(T: Type) { mk(f: function (x: T) -> Natural) }
    let mut types = Types::new();
    let p = types.with_param("P");
    let field_ty = types.arrow_from(Term::Var(lus_term::ids::Ix(0)), Origin(5));
    let f = types.b.binder(Mark::Many, "f", field_ty);
    let mk = types.b.declare_ctor(p, "mk", &[f], &[]);
    // Not marked, it passes: nothing uses it as positive.
    assert_eq!(types.check(p, &[(p, vec![false])]), Ok(()));
    // Marked, it is refused at the field.
    let refused = types.check(p, &[(p, vec![true])]).err();
    assert_eq!(
        refused.as_ref().map(|refusal| refusal.why),
        Some(Why::Positivity { ctor: mk, field: 0 })
    );
    assert_eq!(
        refused.as_ref().map(|refusal| refusal.origin),
        Some(Origin(5))
    );
}

#[test]
fn a_parameter_not_marked_positive_takes_no_occurrence() {
    // type Rose { rose(kids: List(Rose)) }, with and without `List`'s entry.
    let mut types = Types::new();
    let list = types.list();
    let rose = types.b.declare_type("Rose", &[], &[]);
    let former = types.b.type_con(list);
    let itself = types.b.type_con(rose);
    let kids_ty = types.b.app(former, &[itself]);
    let kids = types.b.binder(Mark::Many, "kids", kids_ty);
    let ctor = types.b.declare_ctor(rose, "rose", &[kids], &[]);
    assert_eq!(types.check(rose, &[(list, vec![true])]), Ok(()));
    assert_eq!(
        why(types.check(rose, &[(list, vec![false])])),
        Some(Why::Positivity { ctor, field: 0 })
    );
    // No entry at all is no mark.
    assert_eq!(
        why(types.check(rose, &[])),
        Some(Why::Positivity { ctor, field: 0 })
    );
}

#[test]
fn a_type_in_an_index_is_refused() {
    // Idx : (i: Type) -> Type, an index and no parameter; R { r(x: Idx(R)) }.
    let mut types = Types::new();
    let sort = types.b.sort();
    let index = types.b.erased("i", sort);
    let idx = types.b.declare_type("Idx", &[], &[index]);
    let r = types.b.declare_type("R", &[], &[]);
    let former = types.b.type_con(idx);
    let itself = types.b.type_con(r);
    let x_ty = types.b.app(former, &[itself]);
    let x = types.b.binder(Mark::Many, "x", x_ty);
    let ctor = types.b.declare_ctor(r, "r", &[x], &[]);
    assert_eq!(
        why(types.check(r, &[(idx, vec![])])),
        Some(Why::Positivity { ctor, field: 0 })
    );
}

#[test]
fn a_type_in_itself_applied_is_refused() {
    // List(T) { .., cons(head: T, tail: List(List(T))) } has the type in a
    // parameter of the type being defined.
    let mut types = Types::new();
    let list = types.with_param("Nest");
    let head_ty = types.b.var(0);
    let head = types.b.binder(Mark::Many, "head", head_ty);
    let former = types.b.type_con(list);
    let param = types.b.var(1);
    let inner = types.b.app(former, &[param]);
    let former = types.b.type_con(list);
    let tail_ty = types.b.app(former, &[inner]);
    let tail = types.b.binder(Mark::Many, "tail", tail_ty);
    let ctor = types.b.declare_ctor(list, "cons", &[head, tail], &[]);
    assert_eq!(
        why(types.check(list, &[(list, vec![true])])),
        Some(Why::Positivity { ctor, field: 1 })
    );
}

#[test]
fn a_declared_former_is_positive_in_its_type_parameters_only() {
    // axiom Pointer: function (T: Type) -> Type; Node { node(next: Pointer(Node)) }.
    let mut types = Types::new();
    let sort = types.b.sort();
    let t = types.b.erased("T", sort);
    let result = types.b.sort();
    let ref_ty = types.b.pi(&[t], result);
    let reference = types.b.declare("Pointer", ref_ty);
    let node = types.b.declare_type("Node", &[], &[]);
    let head = types.b.global(reference);
    let itself = types.b.type_con(node);
    let next_ty = types.b.app(head, &[itself]);
    let next = types.b.binder(Mark::Many, "next", next_ty);
    types.b.declare_ctor(node, "node", &[next], &[]);
    assert_eq!(types.check(node, &[]), Ok(()));

    // axiom Pool: function (f: function (n: Natural) -> Type) -> Type; a field
    // Pool(function (n) { Self }) puts the type in an argument that is no
    // `Type`.
    let nat = types.b.type_con(types.nat);
    let n = types.b.binder(Mark::Many, "n", nat);
    let result = types.b.sort();
    let family = types.b.pi(&[n], result);
    let f = types.b.erased("f", family);
    let result = types.b.sort();
    let pool_ty = types.b.pi(&[f], result);
    let pool = types.b.declare("Pool", pool_ty);
    let shared = types.b.declare_type("Shared", &[], &[]);
    let nat = types.b.type_con(types.nat);
    let n = types.b.binder(Mark::Many, "n", nat);
    let itself = types.b.type_con(shared);
    let lambda = types.b.lam(&[n], itself);
    let head = types.b.global(pool);
    let field_ty = types.b.app(head, &[lambda]);
    let field = types.b.binder(Mark::Many, "pool", field_ty);
    let ctor = types.b.declare_ctor(shared, "shared", &[field], &[]);
    assert_eq!(
        why(types.check(shared, &[])),
        Some(Why::Positivity { ctor, field: 0 })
    );
}

#[test]
fn two_types_of_a_cycle_are_selves_in_each_other() {
    // A { a(f: function (x: B) -> Natural) }, B { b(y: A) }.
    let mut types = Types::new();
    let a = types.b.declare_type("A", &[], &[]);
    let b = types.b.declare_type("B", &[], &[]);
    let field_ty = types.arrow_from(Term::own_type_con(b), Origin(3));
    let f = types.b.binder(Mark::Many, "f", field_ty);
    let ctor = types.b.declare_ctor(a, "a", &[f], &[]);
    let y_ty = types.b.type_con(a);
    let y = types.b.binder(Mark::Many, "y", y_ty);
    types.b.declare_ctor(b, "b", &[y], &[]);
    assert_eq!(
        why(types.check(a, &[])),
        Some(Why::Positivity { ctor, field: 0 })
    );
    // `B` alone is positive in itself and in `A`: its field is `A` at the
    // head.
    assert_eq!(types.check(b, &[]), Ok(()));
}

#[test]
fn a_type_to_the_left_of_an_arrow_of_another_type_is_not_a_self() {
    // B { b(f: function (x: A) -> Natural) } with `A` not mentioning `B`.
    let mut types = Types::new();
    let a = types.b.declare_type("A", &[], &[]);
    types.b.declare_ctor(a, "a", &[], &[]);
    let b = types.b.declare_type("B", &[], &[]);
    let field_ty = types.arrow_from(Term::own_type_con(a), Origin(3));
    let f = types.b.binder(Mark::Many, "f", field_ty);
    types.b.declare_ctor(b, "b", &[f], &[]);
    assert_eq!(types.check(b, &[]), Ok(()));
}

#[test]
fn a_former_the_signature_does_not_hold_is_malformed() {
    let types = Types::new();
    assert_eq!(
        why(types.check(TypeConId::new(40), &[])),
        Some(Why::Malformed)
    );
}

#[test]
fn a_type_under_a_definition_that_unfolds_to_an_arrow_is_refused() {
    // Not = function (T: Type) -> Type { function (x: T) -> Natural };
    // type Bad { bad(n: Not(Bad)) } is refused once `Not` is unfolded.
    let mut types = Types::new();
    let sort = types.b.sort();
    let t = types.b.erased("T", sort);
    let result = types.b.sort();
    let not_ty = types.b.pi(&[t], result);
    let arrow = types.arrow_from(Term::Var(lus_term::ids::Ix(0)), Origin(2));
    let sort = types.b.sort();
    let t = types.b.erased("T", sort);
    let not_body = types.b.lam(&[t], arrow);
    let not = types.b.define("Not", not_ty, not_body);
    let bad = types.b.declare_type("Bad", &[], &[]);
    let head = types.b.global(not);
    let itself = types.b.type_con(bad);
    let field_ty = types.b.app(head, &[itself]);
    let n = types.b.binder(Mark::Many, "n", field_ty);
    let ctor: CtorId = types.b.declare_ctor(bad, "bad", &[n], &[]);
    assert_eq!(
        why(types.check(bad, &[])),
        Some(Why::Positivity { ctor, field: 0 })
    );
}

#[test]
fn a_type_in_the_cells_of_an_array_is_positive() {
    // type Rows { none; rows(cells: Array(Rows, 2)) }
    let mut types = Types::new();
    let rows = types.b.declare_type("Rows", &[], &[]);
    types.b.declare_ctor(rows, "none", &[], &[]);
    let elem = types.b.type_con(rows);
    let two = types.b.nat_lit(2);
    let cells_ty = types.b.array(elem, two);
    let cells = types.b.binder(Mark::Many, "cells", cells_ty);
    types.b.declare_ctor(rows, "rows", &[cells], &[]);
    assert_eq!(types.check(rows, &[]), Ok(()));
}

#[test]
fn a_parameter_in_the_cells_of_an_array_is_positive() {
    // type Buf(T: Type) { buf(cells: Array(T, 4)) }, marked positive in `T`.
    let mut types = Types::new();
    let buf = types.with_param("Buf");
    let elem = types.b.var(0);
    let four = types.b.nat_lit(4);
    let cells_ty = types.b.array(elem, four);
    let cells = types.b.binder(Mark::Many, "cells", cells_ty);
    types.b.declare_ctor(buf, "buffer", &[cells], &[]);
    assert_eq!(types.check(buf, &[(buf, vec![true])]), Ok(()));
}

#[test]
fn an_array_of_a_type_to_the_left_of_an_arrow_is_refused() {
    // type Bad { bad(f: function (x: Array(Bad, 2)) -> Natural) }
    let mut types = Types::new();
    let bad = types.b.declare_type("Bad", &[], &[]);
    let elem = types.b.type_con(bad);
    let two = types.b.nat_lit(2);
    let field_ty = types.arrow_from(Term::Array(elem, two), Origin(9));
    let f = types.b.binder(Mark::Many, "f", field_ty);
    let ctor = types.b.declare_ctor(bad, "bad", &[f], &[]);
    assert_eq!(
        why(types.check(bad, &[])),
        Some(Why::Positivity { ctor, field: 0 })
    );
}

// ---- under a stuck `match` --------------------------------------------------

/// `Kind { a; b }`, two constructors with no field, for a `match` to choose
/// between.
struct Kind {
    former: TypeConId,
    a: CtorId,
    b: CtorId,
}

impl Types {
    fn kind(&mut self) -> Kind {
        let former = self.b.declare_type("Kind", &[], &[]);
        let a = self.b.declare_ctor(former, "a", &[], &[]);
        let b = self.b.declare_ctor(former, "b", &[], &[]);
        Kind { former, a, b }
    }

    /// `match scrutinee { a => on_a; b => on_b }` at the type `Type`.
    fn choose(&mut self, kind: &Kind, scrutinee: TermId, on_a: TermId, on_b: TermId) -> TermId {
        let motive = self.b.sort();
        self.b.match_on(
            scrutinee,
            kind.former,
            motive,
            &[(kind.a, on_a), (kind.b, on_b)],
        )
    }

    /// `Node { node(kind: Kind, box: field) }`, the type of `box` made by
    /// `field` once `Node` is declared, under the variable `kind`.
    fn node(
        &mut self,
        kind: &Kind,
        field: impl FnOnce(&mut Types, TypeConId) -> TermId,
    ) -> (TypeConId, CtorId) {
        let node = self.b.declare_type("Node", &[], &[]);
        let kind_ty = self.b.type_con(kind.former);
        let first = self.b.binder(Mark::Many, "kind", kind_ty);
        let box_ty = field(self, node);
        let second = self.b.binder(Mark::Many, "box", box_ty);
        let ctor = self.b.declare_ctor(node, "node", &[first, second], &[]);
        (node, ctor)
    }

    /// Whether the checker's own pass refuses `id`. Every type former is
    /// checked in the order it was declared, as the elaborator gives them, so
    /// that the table of positive parameters holds each one before a field
    /// reads it.
    fn core_refuses(&self, id: TypeConId) -> bool {
        let region = Region::new();
        let cx = Cx::new(
            &region,
            self.b.store.clone(),
            self.b.signature.clone(),
            MetaStore::new(),
        );
        let mut info = CheckInfo::default();
        let mut refused = false;
        for index in 0..self.b.signature.type_con_count() {
            let former = TypeConId::new(index);
            let errors = lus_core::check::positivity::check(&cx, &[former], &mut info)
                .unwrap_or_else(|error| panic!("{error}"));
            refused |= former == id && !errors.is_empty();
        }
        refused
    }
}

#[test]
fn a_type_in_a_branch_of_a_stuck_match_passes() {
    // Node { node(kind: Kind, box: match kind { a => Natural; b => Node }) }
    let mut types = Types::new();
    let kind = types.kind();
    let (node, _) = types.node(&kind, |types, node| {
        let scrutinee = types.b.var(0);
        let nat = types.b.type_con(types.nat);
        let itself = types.b.type_con(node);
        types.choose(&kind, scrutinee, nat, itself)
    });
    assert_eq!(types.check(node, &[]), Ok(()));
    assert!(!types.core_refuses(node));
}

#[test]
fn a_type_to_the_left_of_an_arrow_in_a_branch_is_refused() {
    // Node { node(kind: Kind, box: match kind { a => Natural; b => function (x: Node) -> Natural }) }
    let mut types = Types::new();
    let kind = types.kind();
    let (node, ctor) = types.node(&kind, |types, node| {
        let scrutinee = types.b.var(0);
        let nat = types.b.type_con(types.nat);
        let arrow = types.arrow_from(Term::own_type_con(node), Origin(4));
        types.choose(&kind, scrutinee, nat, arrow)
    });
    assert_eq!(
        why(types.check(node, &[])),
        Some(Why::Positivity { ctor, field: 1 })
    );
    assert!(types.core_refuses(node));
}

#[test]
fn a_type_in_the_scrutinee_is_refused() {
    // pick: function (T: Type) -> Kind, declared, so the `match` is stuck on
    // it; Node { node(kind: Kind, box: match pick(Node) { a => Natural; b => Node }) }
    let mut types = Types::new();
    let kind = types.kind();
    let sort = types.b.sort();
    let t = types.b.erased("T", sort);
    let kind_ty = types.b.type_con(kind.former);
    let pick_ty = types.b.pi(&[t], kind_ty);
    let pick = types.b.declare("pick", pick_ty);
    let (node, ctor) = types.node(&kind, |types, node| {
        let head = types.b.global(pick);
        let itself = types.b.type_con(node);
        let scrutinee = types.b.app(head, &[itself]);
        let nat = types.b.type_con(types.nat);
        let itself = types.b.type_con(node);
        types.choose(&kind, scrutinee, nat, itself)
    });
    assert_eq!(
        why(types.check(node, &[])),
        Some(Why::Positivity { ctor, field: 1 })
    );
    assert!(types.core_refuses(node));
}

#[test]
fn a_match_on_a_value_whose_type_holds_the_type_is_refused() {
    // Wrap(T) { wrap(x: T) }, positive in `T`;
    // Node { node(w: Wrap(Node), box: match w { wrap(x) => Node }) }.
    // The scrutinee names no type, but its type holds `Node`, so a value
    // being defined would choose the branch.
    let mut types = Types::new();
    let wrap = types.with_param("Wrap");
    let x_ty = types.b.var(0);
    let x = types.b.binder(Mark::Many, "x", x_ty);
    let wrapped = types.b.declare_ctor(wrap, "wrap", &[x], &[]);
    let node = types.b.declare_type("Node", &[], &[]);
    let former = types.b.type_con(wrap);
    let itself = types.b.type_con(node);
    let w_ty = types.b.app(former, &[itself]);
    let w = types.b.binder(Mark::Many, "w", w_ty);
    let scrutinee = types.b.var(0);
    let motive = types.b.sort();
    let itself = types.b.type_con(node);
    let box_ty = types
        .b
        .match_on(scrutinee, wrap, motive, &[(wrapped, itself)]);
    let field = types.b.binder(Mark::Many, "box", box_ty);
    let ctor = types.b.declare_ctor(node, "node", &[w, field], &[]);
    assert_eq!(
        why(types.check(node, &[(wrap, vec![true])])),
        Some(Why::Positivity { ctor, field: 1 })
    );
    assert!(types.core_refuses(node));
}

#[test]
fn a_global_whose_type_holds_the_type_is_refused_in_the_scrutinee() {
    // pick: function (k: Kind) -> Node, declared;
    // Node { node(kind: Kind, box: match pick(kind).kind { a => Natural; b => Node }) }.
    // Nothing in the scrutinee names `Node`, but it reads a `Node` that
    // `pick` makes.
    let mut types = Types::new();
    let kind = types.kind();
    let (node, ctor) = types.node(&kind, |types, node| {
        let kind_ty = types.b.type_con(kind.former);
        let k = types.b.binder(Mark::Many, "k", kind_ty);
        let itself = types.b.type_con(node);
        let pick_ty = types.b.pi(&[k], itself);
        let pick = types.b.declare("pick", pick_ty);
        let head = types.b.global(pick);
        let argument = types.b.var(0);
        let made = types.b.app(head, &[argument]);
        let scrutinee = types.b.proj(made, 0, "kind");
        let nat = types.b.type_con(types.nat);
        let itself = types.b.type_con(node);
        types.choose(&kind, scrutinee, nat, itself)
    });
    assert_eq!(
        why(types.check(node, &[])),
        Some(Why::Positivity { ctor, field: 1 })
    );
    assert!(types.core_refuses(node));
}

#[test]
fn a_type_in_the_type_of_a_stuck_match_is_refused() {
    // Node { node(kind: Kind, box: match kind { a => Natural; b => Node }) },
    // the `match` written at the type `Node`.
    let mut types = Types::new();
    let kind = types.kind();
    let (node, ctor) = types.node(&kind, |types, node| {
        let scrutinee = types.b.var(0);
        let motive = types.b.type_con(node);
        let nat = types.b.type_con(types.nat);
        let itself = types.b.type_con(node);
        types.b.match_on(
            scrutinee,
            kind.former,
            motive,
            &[(kind.a, nat), (kind.b, itself)],
        )
    });
    assert_eq!(
        why(types.check(node, &[])),
        Some(Why::Positivity { ctor, field: 1 })
    );
    assert!(types.core_refuses(node));
}

#[test]
fn a_type_in_a_hypothesis_of_a_branch_is_refused() {
    // Node { node(kind: Kind, box: match kind { a => Natural; b with (h: Node) => Node }) }
    let mut types = Types::new();
    let kind = types.kind();
    let (node, ctor) = types.node(&kind, |types, node| {
        let scrutinee = types.b.var(0);
        let nat = types.b.type_con(types.nat);
        let itself = types.b.type_con(node);
        let chosen = types.choose(&kind, scrutinee, nat, itself);
        let held = types.b.type_con(node);
        let h = types.b.erased("h", held);
        types.b.with_hypotheses(chosen, 1, &[h])
    });
    assert_eq!(
        why(types.check(node, &[])),
        Some(Why::Positivity { ctor, field: 1 })
    );
    assert!(types.core_refuses(node));
}

#[test]
fn a_call_of_a_definition_inside_its_own_body_is_read_by_its_parameters() {
    // Below = function (n: Natural) -> Type { match n { zero => Node; succ(m) => Below(m) } };
    // Node { node(n: Natural, box: Below(n)) }
    // `Below(m)` in the body of `Below` is not opened again: `Below` reads
    // `n` as a scrutinee, and `m` holds no `Node`. Its body, read with `n` a
    // variable, holds `Node` where a field may stand, so `Below(n)` is `Node`
    // at every `n`, and the field is positive.
    let mut types = Types::new();
    let node = types.b.declare_type("Node", &[], &[]);
    let ctors = types
        .b
        .signature
        .type_con(types.nat)
        .map(|decl| decl.ctors.clone())
        .unwrap_or_default();
    let [zero, succ] = ctors.as_slice() else {
        panic!("`Natural` has two constructors");
    };
    // The global made next is `Below`, which its own body calls.
    let below = GlobalId::new(types.b.signature.global_count());
    let scrutinee = types.b.var(0);
    let motive = types.b.sort();
    let itself = types.b.type_con(node);
    let head = types.b.global(below);
    let m = types.b.var(0);
    let again = types.b.app(head, &[m]);
    let arms = [
        Arm {
            ctor: Some(*zero),
            names: &[],
            body: itself,
        },
        Arm {
            ctor: Some(*succ),
            names: &["m"],
            body: again,
        },
    ];
    let body = types
        .b
        .match_full(scrutinee, Some(types.nat), "n", motive, &arms, None);
    let nat = types.b.type_con(types.nat);
    let n = types.b.binder(Mark::Many, "n", nat);
    let lambda = types.b.lam(&[n], body);
    let nat = types.b.type_con(types.nat);
    let n = types.b.binder(Mark::Many, "n", nat);
    let sort = types.b.sort();
    let below_ty = types.b.pi(&[n], sort);
    assert_eq!(types.b.define("Below", below_ty, lambda), below);
    let nat = types.b.type_con(types.nat);
    let n = types.b.binder(Mark::Many, "n", nat);
    let head = types.b.global(below);
    let argument = types.b.var(0);
    let box_ty = types.b.app(head, &[argument]);
    let field = types.b.binder(Mark::Many, "box", box_ty);
    let _ = types.b.declare_ctor(node, "node", &[n, field], &[]);
    assert_eq!(types.check(node, &[]), Ok(()));
    assert!(!types.core_refuses(node));
}
