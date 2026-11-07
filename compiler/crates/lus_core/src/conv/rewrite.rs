//! Rules of computation in conversion (`lang.md` 1.5): a value that matches
//! the left side of a rule is read as its right side, where the comparison
//! as the two stand found them different. A rule is a lemma proved as any
//! lemma is, so each step is a true equation.

use super::{At, Conversion};
use crate::error::CoreError;
use crate::eval::{Unfolding, eval_at, force_at_with};
use crate::ids::Ix;
use crate::rewrite::{Rule, has_rules, rules_for};
use crate::term::Term;
use crate::value::{Env, Value};

impl<'r> Conversion<'_, 'r> {
    /// `value` read once by a rule whose left side it matches, or `None`
    /// where it is no call of a head that has rules, or matches none.
    pub(super) fn rewritten(
        &mut self,
        at: At,
        value: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let written = force_at_with(self.cx, *value, at.rec, Unfolding::No)?;
        let Some((head, _)) = written.call() else {
            return Ok(None);
        };
        let (signature, store) = (self.cx.signature(), self.cx.store());
        if !has_rules(signature, store, head) {
            return Ok(None);
        }
        let rules = rules_for(signature, store, head, None);
        for rule in rules {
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
        pattern: crate::ids::TermId,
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
        let value = force_at_with(self.cx, *value, at.rec, Unfolding::No)?;
        match node {
            Term::Nat(_) => {
                let literal = eval_at(self.cx, &Env::empty(), pattern, at.rec)?;
                self.converts(at, &literal, &value)
            }
            Term::Ctor(ctor) => Ok(matches!(value, Value::Ctor(found, _) if found == ctor)),
            Term::App(callee, args) => {
                let callee = self.cx.store().term(callee).ok_or(CoreError::BadId)?;
                let found: Vec<Value<'r>> = match (callee, &value) {
                    (Term::Ctor(ctor), Value::Ctor(found, held)) if *found == ctor => held.to_vec(),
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
