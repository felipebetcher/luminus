//! What a type and a binder say about how they are written: the class of a
//! sort, of a function type and of a tuple type, and the written mark, the
//! key, the role and the default of a binder, and the hypotheses of a branch.
//! Each one is followed through conversion, quoting, zonking, printing and
//! evaluation.

use lus_core::conv::{Conv, ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval};
use lus_core::ids::{Class, Lvl, Mark, Origin, PlaceId, TermId};
use lus_core::level::LevelGraph;
use lus_core::meta::MetaMode;
use lus_core::quote::{QuoteMode, quote};
use lus_core::term::{Binder, PiClass, Place, Role, SortClass, Term, Written};
use lus_core::testing::{Builder, Prelude};
use lus_core::value::{Env, Value};
use lus_core::zonk::zonk;

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

/// A context of `depth` fresh variables.
fn context(depth: u32) -> Env {
    (0..depth).fold(Env::empty(), |env, level| env.push(Value::var(Lvl(level))))
}

/// Whether two closed terms convert, asked both ways; the two must agree.
fn converts(p: Prelude, left: TermId, right: TermId) -> bool {
    let mut p = p;
    let mut levels: LevelGraph = p.b.level_graph();
    let mut cx = p.b.take_cx();
    let left = ok(eval(&cx, &Env::empty(), left));
    let right = ok(eval(&cx, &Env::empty(), right));
    let at = ConvAt {
        depth: Lvl(0),
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let there = ok(convert(
        &mut cx,
        &mut levels,
        at,
        &left,
        &right,
        &mut NoSolving,
    ));
    let back = ok(convert(
        &mut cx,
        &mut levels,
        at,
        &right,
        &left,
        &mut NoSolving,
    ));
    let equal = matches!(there, Conv::Equal);
    assert_eq!(
        equal,
        matches!(back, Conv::Equal),
        "the two directions disagree"
    );
    equal
}

/// A term quoted back from its value, printed.
fn requoted(b: &mut Builder, term: TermId) -> (Cx, TermId) {
    let mut cx = b.take_cx();
    let value = ok(eval(&cx, &Env::empty(), term));
    let quoted = ok(quote(&mut cx, Lvl(0), &value, QuoteMode::Folded));
    (cx, quoted)
}

// ---- conversion ---------------------------------------------------------------

#[test]
fn two_sorts_of_one_level_convert_whatever_types_they_admit() {
    // `X : c Type` is a refinement that `class::fits` decides, never
    // conversion.
    let mut p = Prelude::new(true);
    let level = p.b.level();
    let many = p.b.add(Term::Sort(level, SortClass::Many));
    let any = p.b.add(Term::Sort(level, SortClass::Any));
    assert!(converts(p, many, any));
}

#[test]
fn a_function_type_written_zero_or_that_runs_is_another_type() {
    for (left, right, expected) in [(0, 1, false), (0, 2, false), (1, 2, false), (0, 3, true)] {
        let mut p = Prelude::new(true);
        let types = four_function_types(&mut p);
        assert_eq!(converts(p, types[left], types[right]), expected);
    }
}

/// `function (x: Nat) -> Nat` computed, written `0`, running, and computed
/// again.
fn four_function_types(p: &mut Prelude) -> [TermId; 4] {
    let classes = [
        PiClass::Computed,
        PiClass::Zero,
        PiClass::Runs,
        PiClass::Computed,
    ];
    classes.map(|class| {
        let x = p.b.binder(Mark::Many, "x", p.nat_ty);
        p.b.pi_of(&[x], p.nat_ty, class)
    })
}

#[test]
fn a_tuple_type_with_a_written_class_is_another_type() {
    let mut p = Prelude::new(true);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let plain = p.b.tuple_ty(&[x]);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let zero = p.b.tuple_ty_of(&[x], Some(Class::Zero));
    assert!(!converts(p, plain, zero));
}

#[test]
fn a_key_is_compared_and_a_role_and_a_default_are_not() {
    // function (n: Nat) -> Nat against the same with `const n`, with
    // another role, and with a default.
    let variants: [fn(Binder, TermId) -> Binder; 3] = [
        |binder, _| Binder {
            key: true,
            ..binder
        },
        |binder, _| Binder {
            role: Role::Named,
            ..binder
        },
        |binder, default| Binder {
            default: Some(default),
            role: Role::Defaulted,
            ..binder
        },
    ];
    let expected = [false, true, true];
    for (variant, expected) in variants.into_iter().zip(expected) {
        let mut p = Prelude::new(true);
        let n = p.b.binder(Mark::Many, "n", p.nat_ty);
        let plain = p.b.pi(&[n], p.nat_ty);
        let default = p.b.nat_lit(4);
        let n = p.b.binder(Mark::Many, "n", p.nat_ty);
        let other = p.b.pi(&[variant(n, default)], p.nat_ty);
        assert_eq!(converts(p, plain, other), expected);
    }
}

#[test]
fn a_binder_written_again_elsewhere_keeps_all_it_says() {
    // A binder whose type is read again in another scope, as a lambda does
    // with the binders of its expected type, is the same key, the same role,
    // the same twin and the same mark.
    let mut b = Builder::new();
    let sort = b.sort_of(SortClass::One);
    let default = b.u64_lit(8);
    let n = b.written(Written::Once, "n", sort);
    let n = Binder {
        key: true,
        implicit: true,
        default: Some(default),
        role: Role::Defaulted,
        twin_of: Some(Place::Val(PlaceId::new(3))),
        ..n
    };
    let other_ty = b.sort();
    let other_default = b.u64_lit(9);
    let name = b.name("m");
    let moved = n
        .with_name(name)
        .with_ty(other_ty)
        .with_default(Some(other_default));
    assert_eq!(
        moved,
        Binder {
            name,
            ty: other_ty,
            default: Some(other_default),
            ..n
        }
    );
    assert_eq!(n.with_ty(n.ty), n);
}

#[test]
fn a_written_mark_is_compared() {
    let mut p = Prelude::new(true);
    let n = p.b.written(Written::None, "n", p.nat_ty);
    let plain = p.b.pi(&[n], p.nat_ty);
    let n = p.b.written(Written::Once, "n", p.nat_ty);
    let once = p.b.pi(&[n], p.nat_ty);
    assert!(!converts(p, plain, once));
}

// ---- quoting and printing -----------------------------------------------------------

#[test]
fn quoting_keeps_every_class_and_every_part_of_a_binder() {
    let mut b = Builder::new();
    let sort = b.sort_of(SortClass::One);
    let t = b.erased("T", sort);
    let default = b.u64_lit(8);
    let n = b.binder(Mark::Many, "n", sort);
    let n = Binder {
        key: true,
        default: Some(default),
        role: Role::Defaulted,
        ..n
    };
    let t_var = b.var(1);
    let x = b.written(Written::Once, "x", t_var);
    let t_var = b.var(2);
    let y = b.binder(Mark::Many, "y", t_var);
    let pair = b.tuple_ty_of(&[y], Some(Class::Zero));
    let ty = b.pi_of(&[t, n, x], pair, PiClass::Zero);
    let before = b.print(ty);
    let (cx, quoted) = requoted(&mut b, ty);
    assert_eq!(b.print_in(&cx, quoted), before);
    assert_eq!(
        before,
        "0 function (T: 0 1 Type, n: const 1 Type = 8, x: 1 T) -> 0 (y: T)"
    );
    // The role rides along too, which printing does not show.
    let Some(Term::Pi(telescope, _, class)) = cx.store().term(quoted) else {
        panic!("not a function type");
    };
    assert_eq!(class, PiClass::Zero);
    let roles: Vec<Role> = cx
        .store()
        .telescope(telescope)
        .unwrap_or(&[])
        .iter()
        .map(|binder| binder.role)
        .collect();
    assert_eq!(
        roles,
        vec![Role::Positional, Role::Defaulted, Role::Positional]
    );
}

#[test]
fn every_class_of_a_sort_prints_in_front_of_type() {
    let mut b = Builder::new();
    let texts: Vec<String> = [
        SortClass::Any,
        SortClass::Zero,
        SortClass::One,
        SortClass::Many,
    ]
    .into_iter()
    .map(|class| {
        let sort = b.sort_of(class);
        b.print(sort)
    })
    .collect();
    assert_eq!(texts, vec!["Type", "0 Type", "1 Type", "* Type"]);
}

#[test]
fn a_function_type_that_runs_prints_as_any_function_type() {
    // What makes it run is its `mut` parameter, which is written already.
    let mut b = Builder::new();
    let sort = b.sort();
    let ty = b.pi_of(&[], sort, PiClass::Runs);
    assert_eq!(b.print(ty), "function () -> Type");
}

/// `match n { zero => 0, succ(m) with (h: Eq(Nat, n, succ(m))) => m }` under
/// `n`, where the second branch has the hypothesis it owes (`lang.md` 2.6).
/// `Eq` is declared here and made the builtin.
fn with_hypothesis(p: &mut Prelude) -> TermId {
    // Eq = type Eq(T: Type, left: T, right: T) { refl: Eq(T, left, left); };
    let sort = p.b.sort();
    let t_param = p.b.erased("T", sort);
    let t_var = p.b.var(0);
    let left = p.b.erased("left", t_var);
    let t_again = p.b.var(1);
    let right = p.b.erased("right", t_again);
    let eq = p.b.declare_type("Eq", &[t_param, left], &[right]);
    let left_in_result = p.b.var(0);
    p.b.declare_ctor(eq, "refl", &[], &[left_in_result]);
    p.b.signature.builtins_mut().eq = Some(eq);

    let scrutinee = p.b.var(0);
    let zero_body = p.b.nat_lit(0);
    // Under [n, m, h]: the body is `m`.
    let succ_body = p.b.var(1);
    let motive = p.nat_ty;
    let term = p.b.match_on(
        scrutinee,
        p.nat,
        motive,
        &[(p.zero, zero_body), (p.succ, succ_body)],
    );
    // Under [n, m]: `n` is index 1 and `m` is index 0.
    let head = p.b.type_con(eq);
    let n = p.b.var(1);
    let m = p.b.var(0);
    let succ_m = p.successor(m);
    let fact = p.b.app(head, &[p.nat_ty, n, succ_m]);
    let h = p.b.erased("h", fact);
    p.b.with_hypotheses(term, 1, &[h])
}

#[test]
fn a_branch_prints_its_hypotheses_after_its_pattern() {
    let mut p = Prelude::new(true);
    let term = with_hypothesis(&mut p);
    let n = p.b.name("n");
    let text = lus_core::print::print_open_term(
        &p.b.store,
        &p.b.signature,
        &|name| p.b.text(name),
        &[n],
        term,
        lus_core::print::PrintOptions::default(),
    );
    assert_eq!(
        text,
        "match n { zero => 0, succ(pred) with (h: 0 Eq(Nat, n, succ(pred))) => pred, }"
    );
}

#[test]
fn a_match_in_an_error_prints_as_the_source_writes_it() {
    // In an error a `match` is in the grammar of `lang.md` 2.1: a branch is a
    // pattern with its dot and a block, with no `=>`, no `,` and no
    // hypothesis, and a catch-all is `_ { body }`.
    let mut p = Prelude::new(true);
    let term = with_hypothesis(&mut p);
    let n = p.b.name("n");
    let surface = lus_core::print::PrintOptions {
        surface: true,
        ..lus_core::print::PrintOptions::default()
    };
    let text = lus_core::print::print_open_term(
        &p.b.store,
        &p.b.signature,
        &|name| p.b.text(name),
        &[n],
        term,
        surface,
    );
    assert_eq!(text, "match n { .zero { 0 } .succ(pred) { pred } }");

    // A catch-all, and a branch that gives its positional field a name.
    let scrutinee = p.b.var(0);
    let field = p.b.var(0);
    let other = p.b.nat_lit(1);
    let arms = [lus_core::testing::Arm {
        ctor: Some(p.succ),
        names: &["m"],
        body: field,
    }];
    let term =
        p.b.match_full(scrutinee, Some(p.nat), "n", p.nat_ty, &arms, Some(other));
    let text = lus_core::print::print_open_term(
        &p.b.store,
        &p.b.signature,
        &|name| p.b.text(name),
        &[n],
        term,
        surface,
    );
    assert_eq!(text, "match n { .succ(m) { m } _ { 1 } }");
}

#[test]
fn quoting_and_zonking_keep_the_hypotheses_of_a_stuck_branch() {
    let mut p = Prelude::new(true);
    let term = with_hypothesis(&mut p);
    let n = p.b.name("n");
    let mut cx = p.b.take_cx();
    let print = |cx: &Cx, term: TermId| {
        lus_core::print::print_open_term(
            cx.store(),
            cx.signature(),
            &|name| p.b.text(name),
            &[n],
            term,
            lus_core::print::PrintOptions::default(),
        )
    };
    let before = print(&cx, term);
    let value = ok(eval(&cx, &context(1), term));
    let quoted = ok(quote(&mut cx, Lvl(1), &value, QuoteMode::Folded));
    assert_eq!(print(&cx, quoted), before);
    let zonked = ok(zonk(&mut cx, Lvl(1), term));
    assert_eq!(zonked, term);
}

#[test]
fn zonking_reaches_a_meta_in_a_hypothesis_and_in_a_default() {
    let mut p = Prelude::new(true);
    // A hypothesis `h: ?0`.
    let scrutinee = p.b.var(0);
    let zero_body = p.b.nat_lit(0);
    let succ_body = p.b.var(1);
    let term = p.b.match_on(
        scrutinee,
        p.nat,
        p.nat_ty,
        &[(p.zero, zero_body), (p.succ, succ_body)],
    );
    let hole = p.b.meta(0);
    let h = p.b.erased("h", hole);
    let term = p.b.with_hypotheses(term, 1, &[h]);
    // A default `?0` on a binder.
    let default = p.b.meta(0);
    let x = p.b.binder(Mark::Many, "x", p.nat_ty);
    let x = Binder {
        default: Some(default),
        ..x
    };
    let ty = p.b.pi(&[x], p.nat_ty);
    let n = p.b.name("n");
    let mut cx = p.b.take_cx();
    let meta = cx.metas_mut().fresh(
        Value::Sort(lus_core::ids::LevelId::new(0), SortClass::Any),
        MetaMode::Erased,
        Origin::CHECKER,
    );
    let solution = ok(eval(&cx, &Env::empty(), p.nat_ty));
    assert!(cx.metas_mut().solve(meta, solution).is_ok());
    let zonked = ok(zonk(&mut cx, Lvl(1), term));
    let text = lus_core::print::print_open_term(
        cx.store(),
        cx.signature(),
        &|name| p.b.text(name),
        &[n],
        zonked,
        lus_core::print::PrintOptions::default(),
    );
    assert_eq!(
        text,
        "match n { zero => 0, succ(pred) with (h: 0 Nat) => pred, }"
    );
    let zonked = ok(zonk(&mut cx, Lvl(0), ty));
    assert_eq!(p.b.print_in(&cx, zonked), "function (x: Nat = Nat) -> Nat");
}

// ---- evaluation ------------------------------------------------------------------

#[test]
fn a_branch_with_hypotheses_is_taken_by_evaluation() {
    // A constructor that reaches the branch settles its hypothesis, and
    // `refl` stands for its proof: `3` takes the branch of `succ` with `m`
    // as `2`.
    let mut p = Prelude::new(true);
    let term = with_hypothesis(&mut p);
    let three = p.b.nat_lit(3);
    let zero = p.b.nat_lit(0);
    let cx = p.b.take_cx();
    let taken = ok(eval(
        &cx,
        &Env::empty().push(ok(eval(&cx, &Env::empty(), three))),
        term,
    ));
    assert!(matches!(taken, Value::Nat(value) if value == 2u32.into()));
    // The branch with none is taken as before.
    let taken = ok(eval(
        &cx,
        &Env::empty().push(ok(eval(&cx, &Env::empty(), zero))),
        term,
    ));
    assert!(matches!(taken, Value::Nat(_)));
}
