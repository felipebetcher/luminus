//! Two `decided` terms with the same goal are the same term (`lang.md`
//! 3.1): conversion compares the goals of the two, and nothing else of
//! them. The goal of a `decided` term is its type at what it is applied to,
//! so the names each hole was decided under do not count, nor what each
//! used.
//!
//! Every term here stands under two variables of type `Natural`, `x` and then
//! `y`.

use crate::fixture;
use fixture::{Fx, unread};
use lus_core::arith::certificate::{Certificate, EndAt, FactRef};
use lus_core::ids::{GlobalId, Lvl, TermId};
use lus_core::store::Evidence;
use lus_kernel::conv::conv;
use lus_kernel::eval::eval;
use lus_kernel::value::{Env, Value};
use lus_kernel::{Kernel, Refusal};

/// The fixture with `natural_sum`, declared with no body.
struct Holes {
    fx: Fx,
    add: GlobalId,
}

fn holes() -> Holes {
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let a = fx.many("a", nat);
    let b = fx.many("b", nat);
    let two = fx.b.pi(&[a, b], nat);
    let add = fx.b.declare("natural_sum", two);
    Holes { fx, add }
}

/// The index of `x` and of `y` under the two variables.
const X: u32 = 1;
const Y: u32 = 0;

impl Holes {
    /// A hole decided under `locals` names of type `Natural`, whose goal is
    /// `function (locals) -> NaturalLessOrEqual(a, natural_sum(a, more))` with `a` the first of
    /// them.
    fn hole(&mut self, locals: u32, more: u64, evidence: Option<Evidence>) -> TermId {
        let nat = self.fx.nat_ty();
        let binders: Vec<_> = (0..locals).map(|_| self.fx.erased("local", nat)).collect();
        let (a, again) = (self.fx.var(locals - 1), self.fx.var(locals - 1));
        let more = self.fx.lit(more);
        let sum = self.fx.call(self.add, &[again, more]);
        let conclusion = self.fx.le_of(a, sum);
        let goal = self.fx.b.pi(&binders, conclusion);
        let evidence = evidence.map(|evidence| self.fx.read(goal, &[], evidence));
        self.fx.decided(goal, &[], evidence)
    }

    /// `hole` applied to the variables of those indices.
    fn at(&mut self, hole: TermId, names: &[u32]) -> TermId {
        let args: Vec<TermId> = names.iter().map(|&ix| self.fx.var(ix)).collect();
        self.fx.b.app(hole, &args)
    }

    /// Whether the two terms convert under `x` and `y`.
    fn same(&self, left: TermId, right: TermId) -> Result<bool, Refusal> {
        let info = self.fx.info();
        let mut kernel = Kernel::new(&self.fx.b.store, &self.fx.b.signature, &info);
        let env = (0..2).fold(Env::new(), |env, level| env.push(Value::var(Lvl(level))));
        let left = eval(&mut kernel, &env, left)?;
        let right = eval(&mut kernel, &env, right)?;
        conv(&mut kernel, Lvl(2), &left, &right)
    }
}

/// Evidence of some kind: the certificate that ends at the first fact.
fn some_evidence() -> Option<Evidence> {
    let certificate = Certificate::End(EndAt::Negative(FactRef::Problem(0)));
    Some(unread(certificate))
}

#[test]
fn two_holes_of_one_goal_under_two_scopes_are_one_term() {
    // One is decided under `x` alone and the other under `x` and `y`: both
    // prove `NaturalLessOrEqual(x, natural_sum(x, 1))`.
    let mut holes = holes();
    let narrow = holes.hole(1, 1, None);
    let wide = holes.hole(2, 1, None);
    let left = holes.at(narrow, &[X]);
    let right = holes.at(wide, &[X, Y]);
    assert_eq!(holes.same(left, right), Ok(true));
    assert_eq!(holes.same(right, left), Ok(true));
}

#[test]
fn what_a_hole_used_does_not_count() {
    let mut holes = holes();
    let bare = holes.hole(1, 1, None);
    let proved = holes.hole(1, 1, some_evidence());
    let left = holes.at(bare, &[X]);
    let right = holes.at(proved, &[X]);
    assert_eq!(holes.same(left, right), Ok(true));
}

#[test]
fn two_holes_whose_goals_differ_are_two_terms() {
    // `NaturalLessOrEqual(x, natural_sum(x, 1))` against `NaturalLessOrEqual(x, natural_sum(x, 2))`, under one scope.
    let mut holes = holes();
    let one = holes.hole(1, 1, None);
    let two = holes.hole(1, 2, None);
    let left = holes.at(one, &[X]);
    let right = holes.at(two, &[X]);
    assert_eq!(holes.same(left, right), Ok(false));
    // Under two scopes they are no more one term.
    let wide = holes.hole(2, 2, None);
    let right = holes.at(wide, &[X, Y]);
    assert_eq!(holes.same(left, right), Ok(false));
}

#[test]
fn one_hole_at_two_values_is_two_terms() {
    // The goal is the type at what the hole is applied to: at `x` it is
    // `NaturalLessOrEqual(x, natural_sum(x, 1))` and at `y` it is `NaturalLessOrEqual(y, natural_sum(y, 1))`.
    let mut holes = holes();
    let hole = holes.hole(1, 1, None);
    let left = holes.at(hole, &[X]);
    let right = holes.at(hole, &[Y]);
    assert_eq!(holes.same(left, right), Ok(false));
    let again = holes.at(hole, &[X]);
    assert_eq!(holes.same(left, again), Ok(true));
    // Two holes of two scopes, one at `x` and one at `y`, differ the same.
    let wide = holes.hole(2, 1, None);
    let right = holes.at(wide, &[Y, X]);
    assert_eq!(holes.same(left, right), Ok(false));
}

#[test]
fn a_hole_whose_arguments_do_not_fit_its_goal_is_one_term_only_with_itself() {
    // The goal of the first takes one name and it is given two.
    let mut holes = holes();
    let narrow = holes.hole(1, 1, None);
    let wide = holes.hole(2, 1, None);
    let left = holes.at(narrow, &[X, Y]);
    let right = holes.at(wide, &[X, Y]);
    assert_eq!(holes.same(left, right), Ok(false));
    let again = holes.at(narrow, &[X, Y]);
    assert_eq!(holes.same(left, again), Ok(true));
}
