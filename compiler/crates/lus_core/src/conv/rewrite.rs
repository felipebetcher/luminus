//! Rules of computation in conversion (`lang.md` 1.5): a value that matches
//! the left side of a rule is read as its right side, where the comparison
//! as the two stand found them different. A rule is a lemma proved as any
//! lemma is, so each step is a true equation.

use super::{At, Conversion};
use crate::eval::{Unfolding, eval_at, force_at_with};
use crate::value::{Env, Value};
use lus_term::error::CoreError;
use lus_term::ids::Ix;
use lus_term::library::Known;
use lus_term::rewrite::Rule;
use lus_term::term::Term;

/// `value` read once by a rule of computation whose left side it matches,
/// or `None` where it matches none (`lang.md` 1.5): for a reader that meets
/// a call where it is stuck, as the arithmetic of 3.1 meets an atom. A
/// parameter met twice in a left side matches where its two values convert,
/// in a comparison that solves nothing.
///
/// # Cost
///
/// One force of the value, and for each rule at its head one walk of the
/// pattern against it; one evaluation of the right side that matched.
///
/// # Mirrors
///
/// `lus_kernel::rewrite::read_by_rule` reads the same, from `lang.md` 1.5.
pub fn read_by_rule<'r>(
    cx: &mut crate::eval::Cx<'r>,
    levels: &mut crate::level::LevelGraph,
    depth: lus_term::ids::Lvl,
    value: &Value<'r>,
) -> Result<Option<Value<'r>>, CoreError> {
    let mut none = super::NoSolving;
    let mut run = Conversion {
        cx,
        levels,
        flex: &mut none,
        path: Vec::new(),
        under: Vec::new(),
        top: depth,
        opened: Vec::new(),
        pending: Vec::new(),
        cumulative: false,
        reading_bound: false,
        same: lus_term::ids::IdMap::default(),
        found: Vec::new(),
        asked: 0,
        apart: lus_term::ids::IdMap::default(),
        quiet: true,
        quiet_apart: lus_term::ids::IdMap::default(),
    };
    let at = super::ConvAt {
        depth,
        mode: super::ConvMode::Full,
        origin: lus_term::ids::Origin::CHECKER,
    };
    let found = run.rewritten(At::of(at, 0), value)?;
    if found.is_some() {
        run.flush()?;
    }
    Ok(found)
}

impl<'r> Conversion<'_, 'r> {
    /// `value` read once by a rule whose left side it matches, or `None`
    /// where it is no call of a head that has rules, or matches none.
    ///
    /// # Cost
    ///
    /// One force of the value, and for each rule at its head one walk of
    /// the pattern against it, each repeated parameter compared in full;
    /// one evaluation of the right side that matched.
    pub(super) fn rewritten(
        &mut self,
        at: At,
        value: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let written = force_at_with(self.cx, *value, at.rec, Unfolding::No)?;
        let Some((head, _)) = written.call() else {
            return Ok(None);
        };
        for rule in self.cx.rules_at(head) {
            let mut bound: Vec<Option<Value<'r>>> = vec![None; rule.binders as usize];
            if !self.matches(at, &rule, rule.lhs, &written, &mut bound)? {
                continue;
            }
            let Some(values) = bound.into_iter().collect::<Option<Vec<_>>>() else {
                continue;
            };
            let env = Env::empty().extend(self.cx.region(), values);
            return eval_at(self.cx, &env, rule.rhs, at.rec).map(Some);
        }
        Ok(None)
    }

    /// Whether `value` matches `pattern`, a term of the left side of `rule`,
    /// binding the variables it meets in `bound`. A variable met again is
    /// matched where its two values convert.
    fn matches(
        &mut self,
        at: At,
        rule: &Rule,
        pattern: lus_term::ids::TermId,
        value: &Value<'r>,
        bound: &mut Vec<Option<Value<'r>>>,
    ) -> Result<bool, CoreError> {
        let at = at.deeper()?;
        let node = self.cx.store().term(pattern).ok_or(CoreError::BadId)?;
        if let Term::Var(Ix(ix)) = node {
            let place = rule.binders.saturating_sub(1).saturating_sub(ix) as usize;
            let Some(slot) = bound.get(place).copied() else {
                return Ok(false);
            };
            return match slot {
                None => {
                    bound[place] = Some(*value);
                    Ok(true)
                }
                Some(earlier) => self.converts(at, &earlier, value),
            };
        }
        let value = written(
            self.cx,
            force_at_with(self.cx, *value, at.rec, Unfolding::No)?,
        );
        match node {
            Term::Nat(_) => {
                let literal = eval_at(self.cx, &Env::empty(), pattern, at.rec)?;
                self.converts(at, &literal, &value)
            }
            Term::Ctor(ctor, ..) => Ok(matches!(value, Value::Ctor(found, ..) if found == ctor)),
            Term::App(callee, args) => {
                let callee = self.cx.store().term(callee).ok_or(CoreError::BadId)?;
                let found: Vec<Value<'r>> = match (callee, &value) {
                    (Term::Ctor(ctor, ..), Value::Ctor(found, held, ..)) if *found == ctor => {
                        held.to_vec()
                    }
                    (Term::Global(id, ..), _) => match value.call() {
                        Some((found, held)) if found == id => held.to_vec(),
                        _ => return Ok(false),
                    },
                    _ => return Ok(false),
                };
                let args = self.cx.store().terms(args).to_vec();
                if args.len() != found.len() {
                    return Ok(false);
                }
                for (arg, held) in args.iter().zip(&found) {
                    if !self.matches(at, rule, *arg, held, bound)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }
}

/// A value as a pattern reads it: a closed `Natural` is `.Zero`, or
/// `.Successor` of the number before it (`lang.md` 2.11), so a pattern of
/// either matches a literal. Any other value is as it stands.
///
/// # Cost
///
/// For a number, one subtraction and one value made.
fn written<'r>(cx: &crate::eval::Cx<'r>, value: Value<'r>) -> Value<'r> {
    let Value::Nat(number) = value else {
        return value;
    };
    let builtins = cx.signature().builtins();
    let found = match crate::nat::pred(number.get()) {
        None => builtins
            .ctor(Known::PreludeNaturalZero)
            .map(|zero| crate::make::ctor_value(cx, zero, cx.region().run(Vec::new()))),
        Some(before) => builtins.ctor(Known::PreludeNaturalSuccessor).map(|succ| {
            let before = Value::Nat(cx.region().nat(before));
            crate::make::ctor_value(cx, succ, cx.region().run(vec![before]))
        }),
    };
    found.unwrap_or(value)
}
