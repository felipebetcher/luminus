//! The check of a rule of computation (`lang.md` 1.5): a lemma whose result
//! is `Computes(lhs, rhs)` is a rule where its left side is a pattern, its
//! right side is below it in the order of the rules, it overlaps no other
//! rule, and each pair it makes with the definitions converts. The pairs
//! are the instances of the left side that also compute by the definitions:
//! where the left side computes to a `match` stuck on a parameter, that
//! parameter is split into the constructors of its type, and at each the
//! left side, computed, converts with the right side, the rules read.

use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::eval::{Unfolding, eval_at, force_at_with};
use lus_core::level::LevelGraph;
use lus_core::rewrite::{Refused, reached_after, refused};
use lus_core::value::{Elim, Env, Head, Spine, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_term::error::CoreError;
use lus_term::ids::{GlobalId, Lvl, Origin, TermId};
use lus_term::rewrite::{Rule, stated};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// Checks the rule `global` states, where it states one, `body` its proof.
///
/// # Cost
///
/// Nothing where the global states no rule. Otherwise the walk of
/// `lus_core::rewrite::reached_after`, the checks of
/// `lus_core::rewrite::refused`, one computation of the left side, and for
/// each constructor of the parameter it waits on, two evaluations and one
/// conversion.
///
/// # Called by
///
/// `crate::top::define`.
pub(crate) fn check<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: GlobalId,
    body: TermId,
    at: Origin,
) -> Elab<'r, ()> {
    let rule = {
        let cx = ctx.cx();
        match stated(cx.signature(), cx.store(), global) {
            Some(rule) => rule,
            None => return Ok(()),
        }
    };
    let (reached, why) = {
        let cx = ctx.cx();
        (
            reached_after(cx.signature(), cx.store(), global, body)?,
            refused(cx.signature(), cx.store(), &rule),
        )
    };
    let text = match (reached, why) {
        // A proof never rests on the rule it proves (`lang.md` 1.5).
        (Some(other), _) => {
            let name = global_name(ctx, other);
            Some(format!(
                "its proof reaches `{name}`, which is declared after it or has no body yet, \
                 so it could rest on the rule it proves"
            ))
        }
        (None, why) => match why {
            Some(Refused::NoPattern) => Some(
                "its left side is no call of a definition whose arguments are patterns over \
             every parameter of the lemma"
                    .to_string(),
            ),
            Some(Refused::MayNotEnd) => Some(
                "its right side is not below its left side in the order of the rules, so \
             reading it might not end"
                    .to_string(),
            ),
            Some(Refused::Overlaps(other)) => {
                let name = global_name(ctx, other);
                Some(format!("its left side overlaps that of the rule `{name}`"))
            }
            None => {
                let before = ctx.cx_mut().check_rule(Some(rule));
                let found = pairs(ctx, &rule);
                ctx.cx_mut().check_rule(before);
                found?
            }
        },
    };
    match text {
        None => Ok(()),
        Some(text) => Err(ElabError::of(
            Diagnostic::new(
                codes::NO_RULE_OF_COMPUTATION,
                ctx.loc(at),
                format!("this lemma states `Computes` and is no rule: {text}"),
            )
            .with_data("rule", Data::str("lang.md 1.5".to_string())),
        )),
    }
}

/// The name of a global, as an error writes it.
fn global_name(ctx: &mut Ctx<'_, '_>, global: GlobalId) -> String {
    let names = ctx.names();
    ctx.show(
        &Value::Rigid(
            Head::Global(global, lus_core::region::Thin::empty()),
            Spine::new(),
        ),
        &names,
    )
}

/// The first pair of the rule with the definitions whose two sides do not
/// convert, written out, or `None` where every one does.
fn pairs<'r>(ctx: &mut Ctx<'_, 'r>, rule: &Rule) -> Elab<'r, Option<String>> {
    let binders = rule.binders;
    let telescope = {
        let cx = ctx.cx();
        let decl = cx.signature().global(rule.lemma).ok_or(CoreError::BadId)?;
        match cx.store().term(decl.ty) {
            Some(lus_term::term::Term::Pi(telescope, _, _)) => {
                cx.store().telescope(telescope).unwrap_or_default().to_vec()
            }
            _ => Vec::new(),
        }
    };
    let (cx, levels) = ctx.core_mut();
    let region = cx.region();
    let vars: Vec<Value<'r>> = (0..binders).map(|level| Value::var(Lvl(level))).collect();
    let env = Env::empty().extend(region, vars.iter().copied());
    let lhs = eval_at(cx, &env, rule.lhs, 0)?;
    let computed = force_at_with(cx, lhs, 0, Unfolding::Yes)?;
    let waits_on = match computed {
        Value::Rigid(Head::Var(level), spine)
            if spine.iter().any(|elim| matches!(elim, Elim::Match(..))) =>
        {
            Some(level)
        }
        _ => None,
    };
    let Some(level) = waits_on else {
        // The left side computes with no parameter split, or not at all.
        if computed.call().is_some_and(|(head, _)| head == rule.head) {
            return Ok(None);
        }
        let rhs = eval_at(cx, &env, rule.rhs, 0)?;
        return Ok(match same(cx, levels, Lvl(binders), &computed, &rhs)? {
            true => None,
            false => Some(
                "its left side computes to a value that does not convert with its right side"
                    .to_string(),
            ),
        });
    };
    // The parameter the left side waits on, split into its constructors.
    let place = level.0 as usize;
    let Some(binder) = telescope.get(place) else {
        return Ok(None);
    };
    let before = Env::empty().extend(region, vars.iter().take(place).copied());
    let ty = eval_at(cx, &before, binder.ty, 0)?;
    let Value::TypeCon(type_con, args, ..) = force_at_with(cx, ty, 0, Unfolding::Yes)? else {
        return Ok(None);
    };
    let Some(owner) = cx.signature().type_con(type_con).cloned() else {
        return Ok(None);
    };
    let params = cx.store().telescope_len(owner.own_params) as usize;
    for ctor in owner.ctors.iter().copied() {
        let Some(decl) = cx.signature().ctor(ctor).copied() else {
            continue;
        };
        if !decl.own_result_indices.is_empty() {
            return Ok(Some(
                "a parameter it waits on is of a type with indices".to_string(),
            ));
        }
        let fields = cx.store().telescope_len(decl.own_fields);
        let made: Vec<Value<'r>> = args
            .iter()
            .take(params)
            .copied()
            .chain((0..fields).map(|field| Value::var(Lvl(binders + field))))
            .collect();
        let split = lus_core::make::ctor_value(cx, ctor, region.run(made));
        let values: Vec<Value<'r>> = vars
            .iter()
            .enumerate()
            .map(|(at, var)| if at == place { split } else { *var })
            .collect();
        let env = Env::empty().extend(region, values);
        let lhs = eval_at(cx, &env, rule.lhs, 0)?;
        let rhs = eval_at(cx, &env, rule.rhs, 0)?;
        let computed = force_at_with(cx, lhs, 0, Unfolding::Yes)?;
        if computed.call().is_some_and(|(head, _)| head == rule.head) {
            continue;
        }
        if !same(cx, levels, Lvl(binders + fields), &computed, &rhs)? {
            return Ok(Some(
                "at a constructor of a parameter it waits on, its left side computes to a value \
                 that does not convert with its right side"
                    .to_string(),
            ));
        }
    }
    Ok(None)
}

fn same<'r>(
    cx: &mut lus_core::eval::Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    one: &Value<'r>,
    other: &Value<'r>,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    // Only asked: what the comparison records of levels is taken back.
    let mark = levels.mark();
    let equal = convert(cx, levels, at, one, other, &mut NoSolving).map(|answer| answer.is_equal());
    levels.rewind(mark);
    equal
}
