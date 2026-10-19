//! Holes over parts (`lang.md` 3.1): `PartLe`, `PartLt` and an `Eq` between
//! two parts are goal forms, a hypothesis of one of them in scope is read,
//! and a hole that fails shows a part for each atom, as `m/n`.
//!
//! The library of a test is small and written here. `memory` declares `Part`,
//! its functions and its orders under the path the checker knows them by,
//! `std.memory`. The source has no words for a literal of `Part` yet, so
//! `memory` declares two names, `whole` and `a_half`, and the run puts the
//! literals `1` and `1/2` behind them before it starts: each is then a
//! definition whose body is the literal, which is what the arithmetic reads.

mod elab_lib;

use lus_core::ids::Origin;
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{Form, SortClass, Term, Unfold};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_elab::ctx::Ctx;
use lus_elab::items::ItemRef;
use lus_elab::{ReportedHole, holes, top};

/// The prelude of these tests: the two types every test library has, and
/// `Eq`, `Empty` and `Not` as the library writes them.
const PRELUDE: &str = "\
pub extern Nat: 0 Type;
pub extern Unit: * Type;
pub Empty = type { };
pub Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
pub Eq = type (T: Type, left: T, right: T) {
    pub Refl: Self(left, left),
};
";

/// `memory` as far as a goal over parts needs it.
const MEMORY: &str = "\
pub extern Part: 0 Type;
pub extern whole: Part;
pub extern a_half: Part;
pub extern part_sum: function (p: Part, q: Part) -> Part;
pub extern part_half: function (p: Part) -> Part;
pub extern part_of: function (outer: Part, inner: Part) -> Part;
pub extern PartLe: function (p: Part, q: Part) -> 0 Type;
pub extern PartLt: function (p: Part, q: Part) -> 0 Type;
";

/// What `main.lus` takes from `memory`.
const NAMES: &str =
    "(Part, whole, a_half, part_sum, part_half, part_of, PartLe, PartLt) = std.memory;\n";

/// The item of that name in the `memory` of a test.
fn item_named(ctx: &Ctx, text: &str) -> Option<ItemRef> {
    let session = ctx.session();
    let module = session.module_by_name("std.memory")?;
    let index = session
        .items(module)
        .iter()
        .position(|item| session.interner.get(item.name.sym) == text)?;
    Some(ItemRef {
        module,
        index: u32::try_from(index).ok()?,
    })
}

/// Puts `Part` behind its name, known to the checker, and the literals `1`
/// and `1/2` behind `whole` and `a_half`.
fn with_literals(ctx: &mut Ctx) {
    let Some(item) = item_named(ctx, "Part") else {
        return;
    };
    let name = ctx.made_name("Part");
    let level = ctx.fresh_level();
    let sort = ctx.add(Term::Sort(level, SortClass::Zero), Origin::CHECKER);
    let part = ctx.declare_global(
        Some(item),
        GlobalDecl {
            name,
            ty: sort,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Extern,
        },
    );
    ctx.cx_mut().signature_mut().builtins_mut().part = Some(part);
    for (text, numerator, denominator) in [("whole", 1u32, 1u32), ("a_half", 1, 2)] {
        let Some(item) = item_named(ctx, text) else {
            continue;
        };
        let name = ctx.made_name(text);
        let ty = ctx.add(Term::Global(part), Origin::CHECKER);
        let store = ctx.cx_mut().store_mut();
        let (numerator, denominator) = (
            store.add_nat(numerator.into()),
            store.add_nat(denominator.into()),
        );
        let form = store.add_form(Form::Part(numerator, denominator));
        let body = ctx.add(Term::Form(form), Origin::CHECKER);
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
}

/// What one run left: the errors, and every hole the checker looked at.
struct Out {
    diagnostics: Vec<Diagnostic>,
    holes: Vec<ReportedHole>,
}

impl Out {
    /// The errors as `code message`, which is what a failing test shows.
    fn shown(&self) -> Vec<String> {
        self.diagnostics
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect()
    }

    /// The goal of each hole, in the order they were found.
    fn goals(&self) -> Vec<String> {
        self.holes.iter().map(|hole| hole.goal.clone()).collect()
    }

    /// True when every hole the run met was decided.
    fn all_decided(&self) -> bool {
        !self.holes.is_empty() && self.holes.iter().all(ReportedHole::is_decided)
    }

    /// The only error of the run.
    fn only(&self) -> &Diagnostic {
        assert_eq!(self.diagnostics.len(), 1, "{:?}", self.shown());
        &self.diagnostics[0]
    }

    /// One data field of the only error, as text.
    fn field(&self, key: &str) -> String {
        let Some((_, value)) = self.only().data.iter().find(|(name, _)| *name == key) else {
            return String::new();
        };
        shown(value)
    }
}

/// One data value as a test reads it.
fn shown(value: &Data) -> String {
    match value {
        Data::Str(text) => text.clone(),
        Data::List(items) => items.iter().map(shown).collect::<Vec<String>>().join(", "),
        Data::Map(entries) => entries
            .iter()
            .map(|(name, value)| format!("{name} = {}", shown(value)))
            .collect::<Vec<String>>()
            .join(", "),
    }
}

/// `main.lus` over that `memory`, with the literals behind their names.
fn run(text: &str) -> Out {
    let main = format!("{NAMES}\n{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/memory.lus", MEMORY),
        ("main.lus", &main),
    ]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| format!("{} {}", diag.code, diag.message))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate_with(&session, with_literals);
    let diagnostics = run.diagnostics().to_vec();
    let holes = holes::reported(run.ctx_mut());
    Out { diagnostics, holes }
}

/// A lemma that takes a proof of `goal` about a part `p`, and a definition
/// that calls it with `PartLe(p, a_half)` in scope and the proof left out,
/// which asks the checker for it (`lang.md` 2.3).
fn with_goal(goal: &str) -> Out {
    run(&format!(
        "\
pub extern lemma: function (p: Part, proof: {goal}) -> u64;
pub use_it = function (p: Part, small: PartLe(p, a_half)) -> u64 {{
    lemma(p = p)
}};
"
    ))
}

#[test]
fn a_hole_of_an_order_of_parts_is_filled_from_a_hypothesis_in_scope() {
    // `PartLe(p, 1/2)` gives `PartLe(p, 1)`.
    let out = with_goal("PartLe(p, whole)");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    assert_eq!(out.goals(), vec!["PartLe(p, whole)"]);
}

#[test]
fn a_hole_of_a_strict_order_and_of_a_difference_of_parts_is_filled() {
    let out = with_goal("PartLt(part_half(p), whole)");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let out = with_goal("Not(Eq(p, whole))");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    let out = with_goal("Eq(part_sum(part_half(p), part_of(a_half, p)), p)");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
}

#[test]
fn a_hole_over_parts_that_fails_shows_the_part_that_breaks_it() {
    // `PartLe(p, 1/2)` does not give `PartLt(p, 1/2)`: `p` is a half.
    let out = with_goal("PartLt(p, a_half)");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    assert_eq!(out.field("goal"), "PartLt(p, a_half)");
    assert_eq!(out.field("counterexample"), "p = 1/2");
    assert_eq!(out.field("hypotheses"), "small");
}

#[test]
fn a_product_of_two_parts_is_one_unknown_in_either_order() {
    // `part_of(p, q)` and `part_of(q, p)` are one unknown (`lang.md` 3.1).
    let out = run("\
pub extern lemma: function (p: Part, q: Part, proof: PartLe(part_of(p, q), part_of(q, p))) -> u64;
pub use_it = function (p: Part, q: Part) -> u64 {
    lemma(p = p, q = q)
};
");
    assert!(out.diagnostics.is_empty(), "{:#?}", out.shown());
    assert!(out.all_decided(), "{:?}", out.goals());
    // Two products of different parts are still two.
    let out = run("\
pub extern lemma: function (p: Part, q: Part, proof: PartLe(part_of(p, q), part_of(p, p))) -> u64;
pub use_it = function (p: Part, q: Part) -> u64 {
    lemma(p = p, q = q)
};
");
    assert_eq!(out.only().code.to_string(), "LUS3001");
}

#[test]
fn a_product_of_two_parts_is_shown_with_the_part_it_is_given() {
    // Nothing ties the product to `p`, so it is above `p` in the
    // counterexample, and it is listed as it is written.
    let out = with_goal("PartLe(part_of(p, p), p)");
    assert_eq!(out.only().code.to_string(), "LUS3001");
    let text = out.field("counterexample");
    assert!(text.contains("part_of(p, p) = "), "{text}");
    assert!(text.contains("p = "), "{text}");
}
