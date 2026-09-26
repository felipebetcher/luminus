//! `match`, index unification in the elaborator, and pattern binding
//! (`lang.md` 2.6 and 2.7).
//!
//! The types a test matches on are put behind the `axiom`s of a prelude
//! written here, exactly as `elab_lib` puts `Nat` behind its own: the fixture
//! stays the same whichever implementation supplies `type`.
//!
//! A test that has to know what a term MEANS and not only what it prints
//! evaluates it with [`evaluating`], which calls a definition on numbers and
//! writes the normal form out.

mod elab_lib;

use lus_core::eval::eval;
use lus_core::ids::{CtorId, Ix, Lvl, Mark, Origin, TermId, TypeConId};
use lus_core::nat::BigUint;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::{CtorDecl, GlobalDecl, GlobalKind, TypeConDecl};
use lus_core::term::{Binder, PiClass, SortClass, Term, Unfold, Written};
use lus_core::value::Env;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::ctx::{CtorInfo, Ctx, TypeInfo};
use lus_elab::items::ItemRef;
use lus_elab::session::Session;
use lus_elab::top::Elaboration;
use lus_elab::{dump, top};
use lus_syntax::intern::Symbol;

/// The `prelude` every test of this file gets. Each `axiom` has an inductive
/// type put behind it by [`prepare`].
const PRELUDE: &str = "\
pub axiom Nat: Type;
pub axiom Empty: Type;
pub axiom Option: function (T: Type) -> Type;
pub axiom Eq: function (T: Type, left: T, right: T) -> Type;
pub axiom Vec: function (T: Type, len: Nat) -> Type;
pub axiom Le: function (m: Nat, n: Nat) -> Type;
pub axiom add: function (* a: Nat, * b: Nat) -> Nat;
pub axiom up: function (* n: Nat) -> Nat;
pub axiom same: function (T: Type, * x: T) -> Eq(T, x, x);
pub axiom rebuild: function (T: Type, k: Nat, * h: T, * t: Vec(T, k)) -> Vec(T, up(k));
pub axiom told: function (l: Nat, r: Nat, * e: Eq(Nat, add(l, r), add(l, r))) -> Nat;
pub axiom Copy: function (T: Type) -> Type;
pub sum = function sum(* a: Nat, * b: Nat) -> Nat {
    match a { zero => b, succ(a1) => succ(sum(a1, b)), };
};
";

/// The `machine` every test gets, which nothing here uses but the run reads.
const MACHINE: &str = "pub extern u64: Type;\n";

/// What one run left.
struct Out {
    diagnostics: Vec<Diagnostic>,
    dump: String,
    /// What the probe of [`evaluating`] computed, when a test asked for one.
    value: Option<String>,
}

impl Out {
    /// The code of each error, in order.
    fn codes(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect()
    }

    /// The only error of the run.
    fn only(&self) -> &Diagnostic {
        assert_eq!(
            self.diagnostics.len(),
            1,
            "expected one error, found {:?}",
            self.codes()
        );
        &self.diagnostics[0]
    }

    /// One data field of the only error, as text.
    fn field(&self, key: &str) -> Vec<String> {
        let Some((_, value)) = self.only().data.iter().find(|(name, _)| *name == key) else {
            return Vec::new();
        };
        match value {
            Data::Str(text) => vec![text.clone()],
            Data::List(items) => items
                .iter()
                .map(|item| match item {
                    Data::Str(text) => text.clone(),
                    other => format!("{other:?}"),
                })
                .collect(),
            Data::Map(entries) => entries.iter().map(|(name, _)| name.clone()).collect(),
        }
    }

    /// The 1-based line the only error points at.
    fn line(&self, source: &str) -> usize {
        let offset = self.only().loc.span.start as usize;
        source
            .get(..offset.min(source.len()))
            .unwrap_or("")
            .lines()
            .count()
            .max(1)
    }

    /// The body of one definition of the dump, as it was written out.
    fn body(&self, name: &str) -> String {
        let head = format!("{name} = ");
        self.dump
            .lines()
            .find_map(|line| line.strip_prefix(head.as_str()))
            .unwrap_or_default()
            .to_string()
    }
}

/// One file `main.lus` over the prelude of this file.
fn main(text: &str) -> Out {
    run(&[("main.lus", text)])
}

/// The same, and then `name(args)` evaluated to its normal form, so that a
/// test can say what a term means and not only what it prints.
fn evaluating(text: &str, name: &str, args: &[u64]) -> Out {
    run_probing(&[("main.lus", text)], Some((name, args)))
}

/// The same as [`main`], with files of the caller's own.
fn run(files: &[(&str, &str)]) -> Out {
    run_probing(files, None)
}

fn run_probing(files: &[(&str, &str)], probe: Option<(&str, &[u64])>) -> Out {
    let mut all: Vec<(&str, &str)> =
        vec![("lib/prelude.lus", PRELUDE), ("lib/machine.lus", MACHINE)];
    all.extend_from_slice(files);
    let mut session = elab_lib::session(&all);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| format!("{}: {}", diag.code, diag.message))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let names = Names::intern(&mut session);
    let mut elaboration = top::elaborate_with(&session, move |ctx| prepare(ctx, &names));
    let module = session.module_by_name("main");
    let dump = match module {
        Some(module) => dump::print_module(&mut elaboration, module),
        None => String::new(),
    };
    let value = probe.and_then(|(name, args)| evaluated(&mut elaboration, name, args));
    Out {
        diagnostics: elaboration.diagnostics().to_vec(),
        dump,
        value,
    }
}

/// `name(args)` in what the run built, evaluated whole and written out. It is
/// how a test tells a term that means the right thing from one that only
/// prints the right way.
fn evaluated(run: &mut Elaboration, name: &str, args: &[u64]) -> Option<String> {
    let global = run
        .definitions()
        .iter()
        .find(|defined| run.ctx().text_of(defined.name) == name)?
        .global;
    let ctx = run.ctx_mut();
    let head = ctx.add(Term::Global(global), Origin::CHECKER);
    let mut written = Vec::with_capacity(args.len());
    for number in args {
        let id = ctx.cx_mut().store_mut().add_nat(BigUint::from(*number));
        written.push(ctx.add(Term::Nat(id), Origin::CHECKER));
    }
    let range = ctx.cx_mut().store_mut().add_terms(&written);
    let call = ctx.add(Term::App(head, range), Origin::CHECKER);
    let value = eval(ctx.cx(), &Env::empty(), call).ok()?;
    let term = quote(ctx.cx_mut(), Lvl(0), &value, QuoteMode::Unfolded).ok()?;
    Some(ctx.print(term, &[]))
}

// ---- the types behind the axioms --------------------------------------------

/// The names of the constructors, interned before the run: nothing of the
/// source writes them until inductive declarations do.
struct Names {
    zero: Symbol,
    succ: Symbol,
    none: Symbol,
    some: Symbol,
    refl: Symbol,
    nil: Symbol,
    cons: Symbol,
    le_refl: Symbol,
    le_step: Symbol,
}

impl Names {
    fn intern(session: &mut Session) -> Names {
        Names {
            zero: session.interner.intern("zero"),
            succ: session.interner.intern("succ"),
            none: session.interner.intern("none"),
            some: session.interner.intern("some"),
            refl: session.interner.intern("refl"),
            nil: session.interner.intern("nil"),
            cons: session.interner.intern("cons"),
            le_refl: session.interner.intern("le_refl"),
            le_step: session.interner.intern("le_step"),
        }
    }
}

/// Puts an inductive type behind each `axiom` of the prelude, as the library
/// build them from `type`.
fn prepare(ctx: &mut Ctx, names: &Names) {
    let nat = with_nat(ctx, names);
    with_empty(ctx);
    with_option(ctx, names);
    with_eq(ctx, names);
    with_vec(ctx, names, nat);
    with_le(ctx, names, nat);
    with_up(ctx, nat);
}

/// `up = function (* n: Nat) -> Nat { succ(n); };`. A constructor written in
/// an expression is source syntax, so a test that needs one calls this instead.
fn with_up(ctx: &mut Ctx, nat: Option<TypeConId>) {
    let (Some(nat), Some(item)) = (nat, item_named(ctx, "up")) else {
        return;
    };
    let Some(succ) = ctx.cx().signature().builtins().succ else {
        return;
    };
    let nat_ty = ctx.add(Term::TypeCon(nat), Origin::CHECKER);
    let n = binder(ctx, Mark::Many, "n", nat_ty, false);
    let result = ctx.add(Term::TypeCon(nat), Origin::CHECKER);
    let telescope = ctx.cx_mut().store_mut().add_telescope(&[n]);
    let ty = ctx.add(
        Term::Pi(telescope, result, PiClass::Computed),
        Origin::CHECKER,
    );
    let applied = applied(ctx, Term::Ctor(succ), &[0]);
    let body = ctx.add(Term::Lam(telescope, applied), Origin::CHECKER);
    let name = ctx.made_name("up");
    ctx.declare_global(
        Some(item),
        GlobalDecl {
            name,
            ty,
            body: Some(body),
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        },
    );
}

/// `Nat = type Nat { zero; succ(* pred: Nat); };`, and the builtins.
fn with_nat(ctx: &mut Ctx, names: &Names) -> Option<TypeConId> {
    let nat = former(ctx, "Nat", &[], &[])?;
    let nat_ty = ctx.add(Term::TypeCon(nat), Origin::CHECKER);
    let zero = ctor(ctx, nat, "zero", &[], &[]);
    let pred = binder(ctx, Mark::Many, "pred", nat_ty, false);
    let succ = ctor(ctx, nat, "succ", &[pred], &[]);
    visible(ctx, nat, &[(names.zero, zero), (names.succ, succ)]);
    let builtins = ctx.cx_mut().signature_mut().builtins_mut();
    builtins.nat = Some(nat);
    builtins.zero = zero;
    builtins.succ = succ;
    Some(nat)
}

/// `Empty = type Empty { };`: a type with no constructor and so no value.
fn with_empty(ctx: &mut Ctx) {
    if let Some(empty) = former(ctx, "Empty", &[], &[]) {
        visible(ctx, empty, &[]);
    }
}

/// `Option = type Option(T: Type) { none; some(value: T); };`
fn with_option(ctx: &mut Ctx, names: &Names) {
    let sort = a_sort(ctx);
    let param = binder(ctx, Mark::Erased, "T", sort, false);
    let Some(option) = former(ctx, "Option", &[param], &[]) else {
        return;
    };
    let none = ctor(ctx, option, "none", &[], &[]);
    // Under the parameters, `T` is index 0.
    let t = ctx.add(Term::Var(Ix(0)), Origin::CHECKER);
    let value = binder(ctx, Mark::Many, "value", t, false);
    let some = ctor(ctx, option, "some", &[value], &[]);
    visible(ctx, option, &[(names.none, none), (names.some, some)]);
}

/// `Eq = type Eq(T: Type, left: T, right: T) { refl: Eq(T, left, left); };`,
/// whose parameters are `T` and `left` and whose index is `right`.
fn with_eq(ctx: &mut Ctx, names: &Names) {
    let sort = a_sort(ctx);
    let t_param = binder(ctx, Mark::Erased, "T", sort, false);
    let t = ctx.add(Term::Var(Ix(0)), Origin::CHECKER);
    let left = binder(ctx, Mark::Erased, "left", t, false);
    // The index stands under the parameters, where `T` is index 1.
    let t_again = ctx.add(Term::Var(Ix(1)), Origin::CHECKER);
    let right = binder(ctx, Mark::Erased, "right", t_again, false);
    let Some(eq) = former(ctx, "Eq", &[t_param, left], &[right]) else {
        return;
    };
    // `refl : Eq(T, left, left)`: the one index is `left`, index 0 under the
    // parameters and no field.
    let same = ctx.add(Term::Var(Ix(0)), Origin::CHECKER);
    let refl = ctor(ctx, eq, "refl", &[], &[same]);
    visible(ctx, eq, &[(names.refl, refl)]);
}

/// `Vec = type Vec(T: Type, len: Nat) { nil: Vec(T, zero);
/// cons(0 len: Nat, head: T, tail: Vec(T, len)): Vec(T, succ(len)); };`
fn with_vec(ctx: &mut Ctx, names: &Names, nat: Option<TypeConId>) {
    let Some(nat) = nat else {
        return;
    };
    let sort = a_sort(ctx);
    let t_param = binder(ctx, Mark::Erased, "T", sort, false);
    let nat_ty = ctx.add(Term::TypeCon(nat), Origin::CHECKER);
    let len_index = binder(ctx, Mark::Erased, "len", nat_ty, false);
    let Some(vec) = former(ctx, "Vec", &[t_param], &[len_index]) else {
        return;
    };
    let zero = ctx.cx().signature().builtins().zero;
    let succ = ctx.cx().signature().builtins().succ;
    let (Some(zero), Some(succ)) = (zero, succ) else {
        return;
    };
    let nothing = ctx.add(Term::Ctor(zero), Origin::CHECKER);
    let nil = ctor(ctx, vec, "nil", &[], &[nothing]);

    // `len` is erased and its name occurs in the type of `tail`, so it is an
    // implicit field (lang.md 2.3) and a pattern leaves it out.
    let nat_ty = ctx.add(Term::TypeCon(nat), Origin::CHECKER);
    let len = binder(ctx, Mark::Erased, "len", nat_ty, true);
    // Under [T, len], `T` is index 1.
    let t = ctx.add(Term::Var(Ix(1)), Origin::CHECKER);
    let head = binder(ctx, Mark::Many, "head", t, false);
    // Under [T, len, head]: `T` is 2 and `len` is 1.
    let tail_ty = applied(ctx, Term::TypeCon(vec), &[2, 1]);
    let tail = binder(ctx, Mark::Many, "tail", tail_ty, false);
    // Under [T, len, head, tail]: `len` is 2.
    let result = applied(ctx, Term::Ctor(succ), &[2]);
    let cons = ctor(ctx, vec, "cons", &[len, head, tail], &[result]);
    visible(ctx, vec, &[(names.nil, nil), (names.cons, cons)]);
}

/// `Le = type Le(m: Nat, n: Nat) { le_refl: Le(m, m);
/// le_step(0 k: Nat, rest: Le(m, k)): Le(m, succ(k)); };`
fn with_le(ctx: &mut Ctx, names: &Names, nat: Option<TypeConId>) {
    let Some(nat) = nat else {
        return;
    };
    let nat_ty = ctx.add(Term::TypeCon(nat), Origin::CHECKER);
    let m = binder(ctx, Mark::Erased, "m", nat_ty, false);
    let nat_ty = ctx.add(Term::TypeCon(nat), Origin::CHECKER);
    let n = binder(ctx, Mark::Erased, "n", nat_ty, false);
    let Some(le) = former(ctx, "Le", &[m], &[n]) else {
        return;
    };
    let Some(succ) = ctx.cx().signature().builtins().succ else {
        return;
    };
    // `le_refl : Le(m, m)`: the index is `m`, index 0 under the parameters.
    let same = ctx.add(Term::Var(Ix(0)), Origin::CHECKER);
    let le_refl = ctor(ctx, le, "le_refl", &[], &[same]);

    let nat_ty = ctx.add(Term::TypeCon(nat), Origin::CHECKER);
    let k = binder(ctx, Mark::Erased, "k", nat_ty, true);
    // Under [m, k]: `m` is 1 and `k` is 0.
    let rest_ty = applied(ctx, Term::TypeCon(le), &[1, 0]);
    let rest = binder(ctx, Mark::Many, "rest", rest_ty, false);
    // Under [m, k, rest]: `k` is 1.
    let result = applied(ctx, Term::Ctor(succ), &[1]);
    let le_step = ctor(ctx, le, "le_step", &[k, rest], &[result]);
    visible(
        ctx,
        le,
        &[(names.le_refl, le_refl), (names.le_step, le_step)],
    );
}

// ---- the small pieces every type is built from ------------------------------

/// Declares a type former and gives the `axiom` of that name in the prelude a
/// body: the former applied to its own parameters and indices.
fn former(ctx: &mut Ctx, text: &str, params: &[Binder], indices: &[Binder]) -> Option<TypeConId> {
    let item = item_named(ctx, text)?;
    let name = ctx.made_name(text);
    let level = ctx.fresh_level();
    let params_id = ctx.cx_mut().store_mut().add_telescope(params);
    let indices_id = ctx.cx_mut().store_mut().add_telescope(indices);
    let type_con = ctx.cx_mut().signature_mut().add_type_con(TypeConDecl {
        name,
        params: params_id,
        indices: indices_id,
        level,
        class: None,
        ctors: Vec::new(),
    });
    let sort = ctx.add(Term::Sort(level, SortClass::Any), Origin::CHECKER);
    let head = ctx.add(Term::TypeCon(type_con), Origin::CHECKER);
    let all: Vec<Binder> = params.iter().chain(indices.iter()).copied().collect();
    let (ty, body) = if all.is_empty() {
        (sort, head)
    } else {
        let telescope = ctx.cx_mut().store_mut().add_telescope(&all);
        let ty = ctx.add(
            Term::Pi(telescope, sort, PiClass::Computed),
            Origin::CHECKER,
        );
        let places: Vec<u32> = (0..all.len())
            .map(|at| u32::try_from(all.len() - 1 - at).unwrap_or(0))
            .collect();
        let applied = applied_head(ctx, head, &places);
        let body = ctx.add(Term::Lam(telescope, applied), Origin::CHECKER);
        (ty, body)
    };
    ctx.declare_global(
        Some(item),
        GlobalDecl {
            name,
            ty,
            body: Some(body),
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        },
    );
    Some(type_con)
}

/// Declares the next constructor of a type former.
fn ctor(
    ctx: &mut Ctx,
    type_con: TypeConId,
    text: &str,
    fields: &[Binder],
    result_indices: &[TermId],
) -> Option<CtorId> {
    let name = ctx.made_name(text);
    let fields = ctx.cx_mut().store_mut().add_telescope(fields);
    let result_indices = ctx.cx_mut().store_mut().add_terms(result_indices);
    ctx.cx_mut()
        .signature_mut()
        .add_ctor(CtorDecl {
            name,
            type_con,
            fields,
            result_indices,
            number: 0,
        })
        .ok()
}

/// Says what `lus_elab` knows about a type: who defines it, that it is
/// exported, and its constructors by name.
fn visible(ctx: &mut Ctx, type_con: TypeConId, ctors: &[(Symbol, Option<CtorId>)]) {
    let Some(module) = ctx.session().module_by_name("prelude") else {
        return;
    };
    let infos: Vec<CtorInfo> = ctors
        .iter()
        .filter_map(|(sym, ctor)| {
            Some(CtorInfo {
                sym: *sym,
                ctor: (*ctor)?,
                is_pub: true,
            })
        })
        .collect();
    ctx.declare_type(
        type_con,
        None,
        TypeInfo {
            module,
            is_pub: true,
            ctors: infos,
        },
    );
}

/// One binder of a telescope.
fn binder(ctx: &mut Ctx, mark: Mark, text: &str, ty: TermId, implicit: bool) -> Binder {
    let name = ctx.made_name(text);
    Binder::new(name, ty, Written::from_mark(mark), implicit)
}

/// A head applied to the variables at those de Bruijn indices.
fn applied(ctx: &mut Ctx, head: Term, places: &[u32]) -> TermId {
    let head = ctx.add(head, Origin::CHECKER);
    applied_head(ctx, head, places)
}

/// The same, with the head already in the store.
fn applied_head(ctx: &mut Ctx, head: TermId, places: &[u32]) -> TermId {
    let mut args = Vec::with_capacity(places.len());
    for place in places {
        args.push(ctx.add(Term::Var(Ix(*place)), Origin::CHECKER));
    }
    let range = ctx.cx_mut().store_mut().add_terms(&args);
    ctx.add(Term::App(head, range), Origin::CHECKER)
}

/// `Type` at a fresh level.
fn a_sort(ctx: &mut Ctx) -> TermId {
    let level = ctx.fresh_level();
    ctx.add(Term::Sort(level, SortClass::Any), Origin::CHECKER)
}

/// The item of that name in the prelude of a test.
fn item_named(ctx: &Ctx, text: &str) -> Option<ItemRef> {
    let session = ctx.session();
    let module = session.module_by_name("prelude")?;
    let index = session
        .items(module)
        .iter()
        .position(|item| session.interner.get(item.name.sym) == text)?;
    Some(ItemRef {
        module,
        index: u32::try_from(index).ok()?,
    })
}

// ---- a match on a type with no indices --------------------------------------
//
// A constructor written in an expression means a body writes a number
// (`lang.md` 2.11) or calls `up`, which is `succ` behind a name.

#[test]
#[ignore = "LATER: E3a"]
fn a_match_on_nat_takes_both_branches() {
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   match n { zero => n, succ(p) => p, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (* n: Nat) { match n as _ return Nat { zero => n, succ(p) => p, }; }"
    );
}

#[test]
#[ignore = "LATER: E3a"]
fn the_branches_of_the_term_are_in_declaration_order() {
    // The source writes `succ` first; the core term has `zero` first, because
    // that is the order the type declares them in (lang.md 2.4).
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   match n { succ(p) => p, zero => n, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (* n: Nat) { match n as _ return Nat { zero => n, succ(p) => p, }; }"
    );
}

#[test]
#[ignore = "LATER: E3a"]
fn a_catch_all_by_name_takes_the_constructors_that_are_left() {
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   match n { zero => n, rest => rest, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // The catch-all names the scrutinee, so its body reads it through a
    // transparent binding and computes nothing a second time.
    assert_eq!(
        out.body("f"),
        "function (* n: Nat) { match n as _ return Nat { zero => n, _ => { rest: Nat = n; rest; }, }; }"
    );
}

#[test]
#[ignore = "LATER: E3a"]
fn a_catch_all_by_underscore_binds_nothing() {
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   match n { succ(p) => p, _ => n, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(
        out.body("f"),
        "function (* n: Nat) { match n as _ return Nat { succ(p) => p, _ => n, }; }"
    );
}

#[test]
#[ignore = "LATER: E3a"]
fn a_catch_all_alone_covers_every_constructor() {
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   match n { rest => rest, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match n as _ return Nat { _ =>"), "{body}");
}

#[test]
#[ignore = "LATER: E3a"]
fn a_scrutinee_that_is_a_call_is_bound_by_a_binding_first() {
    // The `Match` of the core is always on a path (lang.md 2.6).
    let out = main(
        "pub f = function (* a: Nat, * b: Nat) -> Nat {\n\
         \x20   match add(a, b) { zero => a, succ(p) => p, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("_: Nat = add(a, b);"), "{body}");
    assert!(body.contains("match _ as _'1 return Nat {"), "{body}");
}

// ---- what the branches have to be -------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_second_branch_for_one_constructor_is_unreachable() {
    let source = "pub f = function (* n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       zero => n,\n\
                  \x20       succ(p) => p,\n\
                  \x20       zero => n,\n\
                  \x20   };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.field("covered_by"), vec!["zero"]);
    assert_eq!(out.line(source), 5, "the marker is on the second branch");
    assert!(!out.only().notes.is_empty(), "it points back at the first");
}

#[test]
#[ignore = "LATER: E3a"]
fn a_branch_after_a_misspelled_constructor_is_unreachable() {
    // `zeor` is no constructor of `Nat`, so it is a variable, and a variable
    // as a whole branch is a catch-all (`lang.md` 2.6).
    let source = "pub f = function (* n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       zeor => n,\n\
                  \x20       succ(p) => p,\n\
                  \x20   };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.field("covered_by"), vec!["zeor"]);
    assert!(
        out.only().message.contains("is a variable here"),
        "{}",
        out.only().message
    );
    assert_eq!(out.line(source), 4);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_catch_all_with_nothing_left_is_unreachable() {
    let source = "pub f = function (* n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       zero => n,\n\
                  \x20       succ(p) => p,\n\
                  \x20       rest => n,\n\
                  \x20   };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.line(source), 5);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_constructor_that_fits_and_has_no_branch_is_an_error() {
    let source = "pub f = function (* n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       zero => n,\n\
                  \x20   };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["succ"]);
    assert_eq!(out.line(source), 2, "the marker is on the `match`");
}

#[test]
#[ignore = "LATER: E3a"]
fn a_pattern_with_fields_whose_name_is_no_constructor_is_unknown() {
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   match n { zero => n, soem(p) => n, };\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["soem"]);
}

#[test]
#[ignore = "LATER: E3a"]
fn too_few_fields_in_a_pattern_is_an_error() {
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   match n { zero => n, succ() => n, };\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2008"]);
    assert_eq!(out.field("parameters"), vec!["pred"]);
}

// ---- the type of the scrutinee ----------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_match_on_a_function_type_has_nothing_to_look_at() {
    let source = "pub f = function (* g: function (* x: Nat) -> Nat) -> Nat {\n\
                  \x20   match g { _ => g(1), };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("what"), vec!["a function type"]);
    assert_eq!(out.line(source), 2);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_match_on_an_axiom_type_has_nothing_to_look_at() {
    let out = run(&[(
        "main.lus",
        "pub axiom Copy: function (T: Type) -> Type;\n\
         pub f = function (* c: Copy(Nat)) -> Nat {\n\
         \x20   match c { _ => 0, };\n\
         };\n",
    )]);
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("declared"), vec!["axiom"]);
    assert_eq!(out.field("type"), vec!["Copy(Nat)"]);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_match_on_an_extern_type_has_nothing_to_look_at() {
    let out = main(
        "pub f = function (* x: u64) -> Nat {\n\
         \x20   match x { _ => 0, };\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2013"]);
    assert_eq!(out.field("declared"), vec!["extern"]);
}

// ---- indices ----------------------------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_branch_the_indices_rule_out_is_unreachable() {
    // `le_refl : Le(m, m)`, so for `Le(up(n), 0)` its index would make
    // `succ(n)` equal to `zero`, and two constructors never unify.
    let source = "pub f = function (n: Nat, * p: Le(up(n), 0)) -> Nat {\n\
                  \x20   match p {\n\
                  \x20       le_refl => n,\n\
                  \x20   };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    // The index is shown as the program wrote it, not as `up` unfolds.
    assert_eq!(out.field("indices"), vec!["up(n)", "0"]);
    assert_eq!(out.line(source), 3);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_match_on_an_impossible_proof_needs_no_branch_at_all() {
    // Neither `le_refl` nor `le_step` can fit `Le(up(n), 0)`, so the `match`
    // has no branch and control never gets past it.
    let out = main(
        "pub f = function (n: Nat, * p: Le(up(n), 0)) -> Nat {\n\
         \x20   match p { };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match p as _ return Nat { }"), "{body}");
}

#[test]
#[ignore = "LATER: E3a"]
fn a_match_on_a_type_with_no_constructors_needs_no_branch() {
    let out = main(
        "pub f = function (* e: Empty) -> Nat {\n\
         \x20   match e { };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E3a"]
fn an_index_that_is_a_stuck_call_cannot_be_decided() {
    // `sum` is recursive, so forcing it gives the `match` of its body. The
    // error shows the call as it was written.
    let source = "pub f = function (a: Nat, b: Nat, * p: Le(0, sum(a, b))) -> Nat {\n\
                  \x20   match p {\n\
                  \x20       le_refl => a,\n\
                  \x20       le_step(rest) => a,\n\
                  \x20   };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2005"]);
    assert_eq!(out.field("constructor"), vec!["le_refl"]);
    assert_eq!(out.field("equation"), vec!["`0` = `sum(a, b)`"]);
    assert_eq!(out.line(source), 2, "the marker is at the scrutinee");
}

#[test]
#[ignore = "LATER: E3a"]
fn a_vector_of_succ_needs_no_nil_branch() {
    let out = main(
        "pub f = function (T: Type, n: Nat, * v: Vec(T, up(n))) -> Nat {\n\
         \x20   match v { cons(head, tail) => n, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E3a"]
fn a_nil_branch_on_a_vector_of_succ_is_unreachable() {
    let source = "pub f = function (T: Type, n: Nat, * v: Vec(T, up(n))) -> Nat {\n\
                  \x20   match v {\n\
                  \x20       nil => n,\n\
                  \x20       cons(head, tail) => n,\n\
                  \x20   };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert_eq!(out.field("indices"), vec!["0", "up(n)"]);
    assert_eq!(out.line(source), 3);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_branch_body_uses_what_the_branch_learnt_about_an_index() {
    // Inside the `cons` branch the length `n` is `succ(len)`, so
    // `rebuild(head, tail) : Vec(T, succ(len))` fits `Vec(T, n)`.
    let out = main(
        "pub f = function (T: Type, n: Nat, * v: Vec(T, n)) -> Vec(T, n) {\n\
         \x20   match v {\n\
         \x20       nil => v,\n\
         \x20       cons(head, tail) => rebuild(head, tail),\n\
         \x20   };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E3a"]
fn a_branch_body_of_the_length_before_the_refinement_does_not_fit() {
    // The same branch with `tail : Vec(T, len)`, which is one shorter than
    // what `n` was refined to.
    let out = main(
        "pub f = function (T: Type, n: Nat, * v: Vec(T, n)) -> Vec(T, n) {\n\
         \x20   match v {\n\
         \x20       nil => v,\n\
         \x20       cons(head, tail) => tail,\n\
         \x20   };\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E3a"]
fn matching_refl_rewrites_the_goal() {
    // The body has type `Eq(Nat, a, a)`, which only fits `Eq(Nat, a, b)` once
    // the branch has taught the checker that `b` is `a`.
    let out = main(
        "pub f = function (a: Nat, b: Nat, * e: Eq(Nat, a, b)) -> Eq(Nat, a, b) {\n\
         \x20   match e { refl => same(a), };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E3a"]
fn without_the_refinement_the_same_body_does_not_fit() {
    // `same(a) : Eq(Nat, a, a)` where `Eq(Nat, a, b)` is asked for and no
    // branch taught anything.
    let out = main(
        "pub f = function (a: Nat, b: Nat) -> Eq(Nat, a, b) {\n\
         \x20   same(a);\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

// ---- the motive -------------------------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_dependent_match_takes_its_motive_from_as_return() {
    let out = main(
        "pub f = function (T: Type, n: Nat, * v: Vec(T, n)) -> Vec(T, n) {\n\
         \x20   match v as w return Vec(T, n) {\n\
         \x20       nil => v,\n\
         \x20       cons(head, tail) => rebuild(head, tail),\n\
         \x20   };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E3a"]
fn a_motive_that_does_not_give_the_expected_type_is_a_mismatch() {
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   match n as x return Empty { zero => n, succ(p) => p, };\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2001"]);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_match_with_no_type_to_go_by_takes_one_from_its_branches() {
    // The statement infers, so the motive is a fresh unknown that the first
    // branch settles.
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   m = match n { zero => n, succ(p) => p, };\n\
         \x20   m;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- implicit and nested fields ---------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn an_implicit_field_is_left_out_of_a_pattern_and_may_be_bound_by_name() {
    let out = main(
        "pub f = function (m: Nat, n: Nat, * p: Le(m, n)) -> Nat {\n\
         \x20   match p { le_refl => m, le_step(rest, k: k) => k, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("le_step(rest, k: k)"), "{body}");
}

#[test]
#[ignore = "LATER: E3a"]
fn an_implicit_field_left_out_is_still_bound() {
    let out = main(
        "pub f = function (m: Nat, n: Nat, * p: Le(m, n)) -> Nat {\n\
         \x20   match p { le_refl => m, le_step(rest) => m, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("le_step(rest, k: k)"), "{body}");
}

#[test]
#[ignore = "LATER: E3a"]
fn a_field_by_a_name_that_is_no_implicit_field_is_an_error() {
    let out = main(
        "pub f = function (m: Nat, n: Nat, * p: Le(m, n)) -> Nat {\n\
         \x20   match p { le_refl => m, le_step(rest, j: j) => m, };\n\
         };\n",
    );
    assert_eq!(out.codes(), vec!["LUS2009"]);
    assert_eq!(out.field("implicit"), vec!["k"]);
}

#[test]
#[ignore = "LATER: E3a"]
fn a_nested_pattern_is_a_match_around_the_branch_body() {
    // `Eq` has one constructor and it fits, so the nested binding is the only
    // case and needs no `else`.
    let out = main(
        "pub f = function (a: Nat, b: Nat, * o: Option(Eq(Nat, a, b))) -> Nat {\n\
         \x20   match o { none => a, some(refl) => a, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("some(_) => match _ as _'1 return Nat {"),
        "{body}"
    );
}

#[test]
#[ignore = "LATER: E3a"]
fn a_nested_pattern_that_leaves_a_case_open_names_it() {
    // A nested match is a binding with no `else`, so exactly one constructor
    // of the field's type may fit (lang.md 2.7).
    let out = main(
        "pub f = function (* o: Option(Nat)) -> Nat {\n\
         \x20   match o { none => 0, some(succ(succ(k))) => k, };\n\
         };\n",
    );
    assert_eq!(
        out.codes(),
        vec!["LUS2014"],
        "the inner `zero` has no branch"
    );
}

// ---- pattern bindings -------------------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_binding_that_is_the_only_case_takes_the_value_apart() {
    let out = main(
        "pub f = function (a: Nat, b: Nat, * e: Eq(Nat, a, b)) -> Eq(Nat, a, b) {\n\
         \x20   refl = e;\n\
         \x20   same(a);\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(
        body.contains("match e as _ return Eq(Nat, a, b) {"),
        "{body}"
    );
}

#[test]
#[ignore = "LATER: E3a"]
fn a_binding_that_is_not_the_only_case_names_the_others() {
    let source = "pub f = function (* n: Nat) -> Nat {\n\
                  \x20   succ(p) = n;\n\
                  \x20   p;\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2014"]);
    assert_eq!(out.field("constructors"), vec!["zero"]);
    assert_eq!(out.line(source), 2, "the marker is on the binding");
}

#[test]
#[ignore = "LATER: E3a"]
fn a_binding_with_an_else_covers_the_other_constructors() {
    let out = main(
        "pub f = function (* n: Nat) -> Nat {\n\
         \x20   succ(p) = n else { zero => 0 };\n\
         \x20   p;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match n as _ return Nat {"), "{body}");
    assert!(body.contains("zero => 0"), "{body}");
}

#[test]
#[ignore = "LATER: E3a"]
fn a_binding_whose_index_is_a_stuck_call_cannot_be_decided() {
    let source = "pub f = function (a: Nat, b: Nat, * e: Eq(Nat, 0, add(a, b))) -> Nat {\n\
                  \x20   refl = e;\n\
                  \x20   a;\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2005"]);
    assert_eq!(out.line(source), 2, "the marker is at the scrutinee");
}

// ---- metavariables and equations --------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_metavariable_made_outside_a_branch_is_solved_inside_it() {
    // The type of the match is an unknown made before any branch, and the
    // first branch settles it under the definitions that branch made.
    let out = main(
        "pub f = function (T: Type, n: Nat, * v: Vec(T, n)) -> Nat {\n\
         \x20   m = match v { nil => n, cons(head, tail) => n, };\n\
         \x20   m;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E3a"]
fn a_metavariable_made_inside_a_branch_is_solved_there() {
    // `rebuild` leaves two implicit arguments, both made inside the branch
    // and both a function of its fields.
    let out = main(
        "pub f = function (T: Type, n: Nat, * v: Vec(T, n)) -> Vec(T, n) {\n\
         \x20   match v { nil => v, cons(head, tail) => rebuild(head, tail), };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

#[test]
#[ignore = "LATER: E3a"]
fn an_equation_postponed_inside_a_branch_is_solved_after_it() {
    // `add(?l, ?r) = add(a, b)` is a call that does not reduce on either
    // side, so it waits; the pinned step of `lang.md` 2.3 settles it at the
    // end of the definition, long after the branch was left.
    let out = main(
        "pub f = function (a: Nat, b: Nat, * n: Nat, * e: Eq(Nat, add(a, b), add(a, b)))\n\
         \x20       -> Nat {\n\
         \x20   match n { zero => a, succ(p) => told(e), };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- tuples and a type written in the source --------------------------------

/// A `match` on a tuple follows the tuple pattern rules (`lang.md` 2.6 and
/// 2.13).
#[test]
#[ignore = "LATER: E3a"]
fn a_match_on_a_tuple_binds_every_field() {
    let out = main(
        "pub f = function (* p: tuple (* a: Nat, * b: Nat)) -> Nat {\n\
         \x20   match p { (a, b) => a, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("(a, b) =>"), "{body}");
}

/// The same through a binding, which is what `(world, heap) = open(world);`
/// is (`lang.md` 2.7).
#[test]
#[ignore = "LATER: E3a"]
fn a_tuple_binding_takes_every_field() {
    let out = main(
        "pub f = function (* p: tuple (* a: Nat, * b: Nat)) -> Nat {\n\
         \x20   (a, b) = p;\n\
         \x20   a;\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

/// A `type` written in the source: the same `match` with nothing put behind
/// an `axiom`.
#[test]
#[ignore = "LATER: E3a"]
fn a_match_on_a_type_written_in_the_source() {
    let out = main(
        "pub Bit = type Bit { off; on; };\n\
         pub g = function (* b: Bit) -> Nat {\n\
         \x20   match b { off => 0, on => 1, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
}

// ---- nested patterns beside one another -------------------------------------
//
// Each nested match stands inside the one before it, so a field's variable has
// a different index in each. These evaluate the term and do not only read it.

/// Two one-constructor types, so that every nested pattern is the only case.
const NESTED: &str = "\
pub Two = type Two { two(* x: Nat, * y: Nat); };
pub Four = type Four { four(* l: Two, * r: Two); };
pub Six = type Six { six(* l: Two, * m: Two, * r: Two); };
pub Deep = type Deep { deep(* l: Four, * r: Two); };
";

#[test]
#[ignore = "LATER: E3a"]
fn two_nested_fields_in_one_pattern_read_their_own_variables() {
    let out = evaluating(
        &format!(
            "{NESTED}\
             pub g = function (* a: Nat, * b: Nat, * c: Nat, * d: Nat) -> Nat {{\n\
             \x20   f: Four = four(two(a, b), two(c, d));\n\
             \x20   match f {{ four(two(q, r), two(s, t)) => s, }};\n\
             }};\n"
        ),
        "g",
        &[1, 2, 3, 4],
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    // `s` is the third number. Reading the second nested match at the depth
    // the first one left gave `r`, or a term that could not be evaluated.
    assert_eq!(out.value, Some("3".to_string()));
}

#[test]
#[ignore = "LATER: E3a"]
fn each_of_three_nested_fields_reads_its_own_variable() {
    for (want, body) in [("1", "q"), ("3", "s"), ("6", "w")] {
        let out = evaluating(
            &format!(
                "{NESTED}\
                 pub g = function (* a: Nat, * b: Nat, * c: Nat,\n\
                 \x20                 * d: Nat, * e: Nat, * f: Nat) -> Nat {{\n\
                 \x20   x: Six = six(two(a, b), two(c, d), two(e, f));\n\
                 \x20   match x {{ six(two(q, r), two(s, t), two(v, w)) => {body}, }};\n\
                 }};\n"
            ),
            "g",
            &[1, 2, 3, 4, 5, 6],
        );
        assert_eq!(out.codes(), Vec::<String>::new(), "for {body}");
        assert_eq!(out.value, Some(want.to_string()), "for {body}");
    }
}

#[test]
#[ignore = "LATER: E3a"]
fn a_nested_pattern_inside_a_nested_pattern_beside_another_one() {
    let out = evaluating(
        &format!(
            "{NESTED}\
             pub g = function (* a: Nat, * b: Nat, * c: Nat,\n\
             \x20                 * d: Nat, * e: Nat, * f: Nat) -> Nat {{\n\
             \x20   x: Deep = deep(four(two(a, b), two(c, d)), two(e, f));\n\
             \x20   match x {{ deep(four(two(q, r), two(s, t)), two(v, w)) => w, }};\n\
             }};\n"
        ),
        "g",
        &[1, 2, 3, 4, 5, 6],
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.value, Some("6".to_string()));
}

#[test]
#[ignore = "LATER: E3a"]
fn two_nested_tuple_fields_in_one_pattern_read_their_own_variables() {
    // The same shape with tuples, which bind every field in one branch.
    let out = evaluating(
        "pub g = function (* a: Nat, * b: Nat, * c: Nat, * d: Nat) -> Nat {\n\
         \x20   p: tuple (* l: tuple (* x: Nat, * y: Nat), * r: tuple (* x: Nat, * y: Nat))\n\
         \x20       = ((a, b), (c, d));\n\
         \x20   match p { ((q, r), (s, t)) => s, };\n\
         };\n",
        "g",
        &[1, 2, 3, 4],
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    assert_eq!(out.value, Some("3".to_string()));
}

// ---- what LUS2003 says ------------------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_second_branch_for_a_real_constructor_is_no_variable() {
    // The first branch is `zero`, a constructor of `Nat`, so the message says
    // that it already covers this one and not that it is a variable.
    let source = "pub f = function (* n: Nat) -> Nat {\n\
                  \x20   match n {\n\
                  \x20       zero => n,\n\
                  \x20       succ(p) => p,\n\
                  \x20       zero => n,\n\
                  \x20   };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert!(
        !out.only().message.contains("is a variable here"),
        "{}",
        out.only().message
    );
    assert!(
        out.only().message.contains("`zero` already covers it"),
        "{}",
        out.only().message
    );
}

#[test]
#[ignore = "LATER: E3a"]
fn a_catch_all_where_nothing_fits_blames_no_branch() {
    // No constructor of `Le(up(n), 0)` fits, so the catch-all can never be
    // taken and there is no earlier branch to point at.
    let source = "pub f = function (n: Nat, * p: Le(up(n), 0)) -> Nat {\n\
                  \x20   match p { rest => n, };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2003"]);
    assert!(
        out.only()
            .message
            .contains("no constructor of this type fits"),
        "{}",
        out.only().message
    );
    assert!(out.only().notes.is_empty(), "it points at nothing else");
    assert_eq!(out.line(source), 2);
}

// ---- a scrutinee that is a top-level name -----------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn a_global_scrutinee_is_a_path_and_gets_no_binding() {
    let out = main(
        "pub three: Nat = 3;\n\
         pub f = function () -> Nat {\n\
         \x20   match three { zero => 0, succ(p) => p, };\n\
         };\n",
    );
    assert_eq!(out.codes(), Vec::<String>::new());
    let body = out.body("f");
    assert!(body.contains("match three as _ return Nat {"), "{body}");
    assert!(!body.contains("_: Nat = three;"), "{body}");
}

// ---- an unknown among the indices -------------------------------------------

#[test]
#[ignore = "LATER: E3a"]
fn an_index_the_checker_has_not_worked_out_is_cannot_infer() {
    // The length of the vector is a hole, so index unification meets an
    // unknown. What cannot be decided is the unknown, not the constructor
    // (lang.md 2.6).
    let source = "pub f = function (T: Type, * v: Vec(T, _)) -> Nat {\n\
                  \x20   match v { nil => 0, cons(head, tail) => 1, };\n\
                  };\n";
    let out = main(source);
    assert_eq!(out.codes(), vec!["LUS2002"]);
    assert!(
        out.only()
            .message
            .contains("cannot tell which constructors fit"),
        "{}",
        out.only().message
    );
    assert_eq!(out.field("waiting").len(), 1);
    assert_eq!(out.line(source), 2, "the marker is at the scrutinee");
}

// ---- the failing files ------------------------------------------------------

/// Every file of `compiler/tests/elab/fail/` whose marker carries a code of
/// this module, run against the prelude of this file.
///
/// They are written against `std/prelude.lus`, which the test helper
/// wires up; each of these uses only names this fixture also has, so the code
/// and the line can be checked now.
const FAILING: &[&str] = &[
    "a_binding_that_is_not_the_only_case",
    "a_binding_whose_index_is_a_stuck_call",
    "a_branch_after_a_misspelled_constructor",
    "a_branch_that_indices_rule_out",
    "a_catch_all_with_nothing_left",
    "a_constructor_with_no_branch",
    "a_match_on_a_function",
    "a_match_on_an_axiom_type",
    "a_match_on_an_extern_type",
    "a_second_branch_for_one_constructor",
    "an_index_that_is_a_stuck_call",
];

#[test]
#[ignore = "LATER: E3a"]
fn the_failing_files_of_this_module_say_what_their_markers_do() {
    for name in FAILING {
        let path = lus_testkit::repo_root()
            .join("compiler/tests/elab/fail")
            .join(name)
            .join("main.lus");
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
        let out = main(&source);
        let mut found: Vec<(u32, String)> = out
            .diagnostics
            .iter()
            .map(|diag| (line_of(&source, diag.loc.span.start), diag.code.to_string()))
            .collect();
        found.sort();
        assert_eq!(found, lus_testkit::expectations(&source), "in {name}");
    }
}

/// The 1-based line a byte offset falls on.
fn line_of(source: &str, offset: u32) -> u32 {
    let offset = (offset as usize).min(source.len());
    let before = source.get(..offset).unwrap_or("");
    u32::try_from(before.lines().count().max(1)).unwrap_or(1)
}

// ---- the grammar of `lang.md` 2.6 -------------------------------------------
//
// These tests write their types as the source does, in the prelude below, and
// read the codes and the dump of `main.lus`.

/// A prelude in the grammar of `lang.md` 2.4: `Nat`, `Le` and `Is` are of
/// class `0`, `Option` and `Pair` hold runtime values.
const TYPES: &str = "\
pub Nat = type { pub Zero, pub Succ(pred: Self) };
pub Le = type (m: Nat, n: Nat) {
    pub LeRefl: Self(m, m),
    pub LeStep(k: Nat, rest: Self(m, k)): Self(m, .Succ(k)),
};
pub Is = type (n: Nat) { pub IsZero: Self(.Zero), pub IsSucc(k: Nat): Self(.Succ(k)) };
pub Option = type (T: Type) { pub None, pub Some(value: T) };
pub Color = * type { pub Red, pub Green, pub Blue };
pub Fruit = * type { pub Red, pub Pear };
pub extern Heap: 1 Type;
pub Pair = type { pub Pair(h: Heap, n: Nat, g: 0 Heap) };
pub add = function (a: Nat, b: Nat) -> Nat {
    match a {
        .Zero { b }
        .Succ(a1) { .Succ(self(a1, b)) }
    }
};
";

/// What one run of `main.lus` over [`TYPES`] left: the code and message of
/// each error of the elaborator, and the dump.
struct Typed {
    errors: Vec<(String, String)>,
    dump: String,
}

impl Typed {
    fn codes(&self) -> Vec<String> {
        self.errors.iter().map(|(code, _)| code.clone()).collect()
    }

    fn message(&self) -> String {
        self.errors
            .first()
            .map(|(_, message)| message.clone())
            .unwrap_or_default()
    }
}

/// Elaborates `main.lus` over [`TYPES`].
fn typed(text: &str) -> Typed {
    let session = elab_lib::session(&[("lib/prelude.lus", TYPES), ("main.lus", text)]);
    assert!(session.diagnostics().is_empty(), "phase 1 failed");
    let mut run = top::elaborate(&session);
    let errors = run
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.to_string(), diag.message.clone()))
        .collect();
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    Typed { errors, dump }
}

/// A function of one `Nat` whose body is a `match` on it with these
/// branches.
fn on_nat(branches: &str) -> Typed {
    typed(&format!(
        "f = function (n: Nat) -> Nat {{\n    match n {{\n{branches}\n    }}\n}};\n"
    ))
}

/// The same on an `Option(Nat)`.
fn on_option(branches: &str) -> Typed {
    typed(&format!(
        "f = function (o: Option(Nat)) -> Nat {{\n    match o {{\n{branches}\n    }}\n}};\n"
    ))
}

/// The same on a proof of `Le(m, n)`, in an erased function.
fn on_le(branches: &str) -> Typed {
    typed(&format!(
        "f = 0 function (m: Nat, n: Nat, le: Le(m, n)) -> Nat {{\n    match le {{\n{branches}\n    }}\n}};\n"
    ))
}

#[test]
fn the_types_of_this_section_elaborate() {
    let out = typed("x: Nat = .Zero;\n");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_constructor_in_a_pattern_is_looked_up_in_the_matched_type() {
    let out = on_nat(".Zero { .Zero }\n.Succ(p) { p }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_misspelled_constructor_lists_the_constructors_of_the_type() {
    let out = on_nat(".Zeor { .Zero }\n.Succ(p) { p }");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.message().contains("`.Zero`, `.Succ`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_bare_name_is_a_variable_and_never_a_constructor() {
    // `Zero` is a catch-all of both constructors, so the branch after it can
    // never be taken.
    let out = on_nat("Zero { .Zero }\n.Succ(p) { p }");
    assert_eq!(out.codes(), vec!["LUS2003"]);
    // In an expression a bare name is a local or a definition.
    let out = typed("x: Nat = Zero;\n");
    assert_eq!(out.codes(), vec!["LUS1004"]);
}

#[test]
fn a_constructor_where_another_type_is_expected_is_unknown_there() {
    let out = typed("x: Nat = .Red;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(
        out.message().contains("`.Zero`, `.Succ`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_constructor_with_nothing_to_give_its_type_names_the_full_names() {
    let out = typed("x = .Red;\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
    assert!(out.message().contains("`Color.Red`"), "{}", out.message());
    assert!(out.message().contains("`Fruit.Red`"), "{}", out.message());
    let out = typed("x = .Some(value = .Zero);\n");
    assert_eq!(out.codes(), vec!["LUS2025"]);
}

#[test]
fn a_constructor_where_a_tuple_type_is_expected_is_unknown() {
    let out = typed("x: (a: Nat, b: Nat) = .None;\n");
    assert_eq!(out.codes(), vec!["LUS2024"]);
    assert!(out.message().contains("tuple type"), "{}", out.message());
}

#[test]
fn a_catch_all_of_one_constructor_says_which_to_write() {
    let out = on_nat(".Zero { .Zero }\n_ { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2026"]);
    assert!(
        out.message()
            .contains("`_` covers only `.Succ`; write `.Succ(_)`"),
        "{}",
        out.message()
    );
    let out = on_option(".None { .Zero }\nother { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2026"]);
    assert!(
        out.message().contains("write `.Some as other`"),
        "{}",
        out.message()
    );
}

#[test]
fn a_catch_all_of_two_constructors_is_allowed() {
    let out = typed(
        "f = function (c: Color) -> Nat {\n    match c {\n        .Red { .Zero }\n        _ { .Zero }\n    }\n};\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_wildcard_on_a_field_is_never_a_catch_all_of_one_constructor() {
    let out = on_nat(".Zero { .Zero }\n.Succ(_) { .Zero }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn as_names_the_whole_value_the_pattern_takes_apart() {
    let out = on_nat(".Zero { .Zero }\n.Succ(p) as whole { whole }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    assert!(out.dump.contains("whole"), "{}", out.dump);
    let out = typed(
        "f = function (c: Color) -> Color {\n    match c {\n        .Red { .Red }\n        _ as other { other }\n    }\n};\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn a_runtime_value_takes_its_fields_by_name() {
    let out = on_option(".None { .Zero }\n.Some(value) { value }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_option(".None { .Zero }\n.Some(value = v) { v }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    // A field may be left out: it stays in the value.
    let out = on_option(".None { .Zero }\n.Some { .Zero }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn an_entry_of_a_runtime_value_not_written_as_asked_is_an_error() {
    for (entry, code, rule) in [
        ("value = _", "LUS2020", "leave it out"),
        ("value = value", "LUS2020", "write `value`"),
        ("_", "LUS2020", "name = pattern"),
        ("v", "LUS2009", "`v` is not a field"),
    ] {
        let out = on_option(&format!(".None {{ .Zero }}\n.Some({entry}) {{ .Zero }}"));
        assert_eq!(out.codes(), vec![code], "{entry}");
        assert!(out.message().contains(rule), "{entry}: {}", out.message());
    }
}

#[test]
fn the_implicit_fields_of_a_runtime_value_come_after_the_named_ones() {
    let out = typed("f = function (p: Pair) -> Heap {\n    .Pair(h, n = m) = p;\n    h\n};\n");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed("f = function (p: Pair) -> Heap {\n    .Pair(h, n) = p;\n    h\n};\n");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(out.message().contains("write `n = n`"), "{}", out.message());
    let out = typed("f = function (p: Pair) -> Heap {\n    .Pair(n = m, h) = p;\n    h\n};\n");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(
        out.message().contains("write it after `h`"),
        "{}",
        out.message()
    );
}

#[test]
fn an_erased_value_takes_its_fields_by_position() {
    let out = on_le(".LeRefl { .Zero }\n.LeStep(rest) { .Zero }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(".LeRefl { .Zero }\n.LeStep(rest, k = j) { j }");
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = on_le(".LeRefl { .Zero }\n.LeStep(k = j, rest) { j }");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    let out = on_le(".LeRefl { .Zero }\n.LeStep(rest = r) { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    let out = on_le(".LeRefl { .Zero }\n.LeStep { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2008"]);
}

#[test]
fn a_pattern_with_no_entry_is_written_bare() {
    let out = on_option(".None() { .Zero }\n.Some { .Zero }");
    assert_eq!(out.codes(), vec!["LUS2020"]);
    assert!(out.message().contains("write `.None`"), "{}", out.message());
}

#[test]
fn a_lent_scrutinee_is_not_checked_yet() {
    let out = typed(
        "f = function (o: Option(Nat)) -> Nat {\n    match ref o {\n        .None { .Zero }\n        .Some { .Zero }\n    }\n};\n",
    );
    assert_eq!(out.codes(), vec!["LUS9001"]);
}

#[test]
fn a_scrutinee_that_is_not_a_path_is_abstracted_in_the_expected_type() {
    // Each branch is checked against `Is` of its constructor, which only the
    // abstraction of `add(a, b)` gives.
    let out = typed(
        "f = 0 function (a: Nat, b: Nat) -> Is(add(a, b)) {\n    match add(a, b) {\n        .Zero { .IsZero }\n        .Succ(k) { .IsSucc(k = k) }\n    }\n};\n",
    );
    assert!(out.codes().is_empty(), "{:?}", out.errors);
}

#[test]
fn an_index_no_rule_settles_leaves_the_branch_required() {
    // `add(a, b)` against `.Zero` and `.Succ(k)` is open: both branches are
    // needed.
    let text = "f = 0 function (a: Nat, b: Nat, i: Is(add(a, b))) -> Nat {\n    match i {\n";
    let out = typed(&format!(
        "{text}        .IsZero {{ .Zero }}\n        .IsSucc(k = j) {{ j }}\n    }}\n}};\n"
    ));
    assert!(out.codes().is_empty(), "{:?}", out.errors);
    let out = typed(&format!("{text}        .IsZero {{ .Zero }}\n    }}\n}};\n"));
    assert_eq!(out.codes(), vec!["LUS2014"]);
}
