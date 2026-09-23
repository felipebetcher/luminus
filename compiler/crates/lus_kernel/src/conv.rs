//! Conversion: whether two values are equal by the rules of the core. It
//! compares weak head normal forms, with eta for functions and tuples, and
//! unfolds when the heads differ. It keeps no cache.
//!
//! Two calls of one transparent global or one `Fix` are first compared by
//! their arguments, and unfolded only when that fails. It is an order of work
//! and not a rule: the answer is the same either way. The equalities of
//! levels found on the way reach the level graph only when the whole
//! comparison says yes, so a first try that failed leaves nothing behind.

use lus_core::ids::{Lvl, MatchId, Origin};
use lus_core::signature::GlobalKind;
use lus_core::term::Unfold;

use crate::eval::{self, binder_type, binders, enter, fresh, leave, open, whnf};
use crate::value::{Closure, Elim, Env, Joined, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// True when `left` and `right`, under `depth` variables, are convertible.
/// It refuses only when a limit is reached (`Why::Limit`) or evaluation
/// meets a term that cannot be (`Why::Malformed`, `Why::NoBranch`).
pub fn conv(kernel: &mut Kernel, depth: Lvl, left: &Value, right: &Value) -> Result<bool, Refusal> {
    let outermost = kernel.cache.conv_nesting == 0;
    let mark = kernel.cache.levels.len();
    kernel.cache.conv_nesting += 1;
    let answer = same(kernel, depth, left, right);
    kernel.cache.conv_nesting = kernel.cache.conv_nesting.saturating_sub(1);
    let keep = matches!(answer, Ok(true));
    if !keep {
        kernel.cache.levels.truncate(mark);
    } else if outermost {
        let found: Vec<_> = kernel.cache.levels.drain(mark..).collect();
        let (global, place) = (kernel.global, kernel.cache.place);
        // Conversion is equality, so a `Sort` against a `Sort` inside two
        // types makes their levels equal: each at most the other.
        for (one, other) in found {
            kernel.levels.at_most(one, other, global, place);
            kernel.levels.at_most(other, one, global, place);
        }
    }
    answer
}

/// The comparison itself, inside one `conv`.
fn same(kernel: &mut Kernel, depth: Lvl, left: &Value, right: &Value) -> Result<bool, Refusal> {
    enter(kernel, Origin::CHECKER)?;
    let answer = compare(kernel, depth, left, right);
    leave(kernel);
    answer
}

fn compare(kernel: &mut Kernel, depth: Lvl, left: &Value, right: &Value) -> Result<bool, Refusal> {
    if left.same(right) {
        return Ok(true);
    }
    if let Some(answer) = same_call(kernel, depth, left, right)? {
        return Ok(answer);
    }
    let left = whnf(kernel, left)?;
    let right = whnf(kernel, right)?;
    if left.same(&right) {
        return Ok(true);
    }
    structural(kernel, depth, &left, &right)
}

/// Two calls of one transparent global or of one transparent `Fix`, compared
/// by their arguments before either is unfolded. `Some(true)` when that
/// settles it; `None` when the heads differ or the arguments do not match,
/// and then the caller unfolds both.
fn same_call(
    kernel: &mut Kernel,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<Option<bool>, Refusal> {
    let mark = kernel.cache.levels.len();
    let answer = match (left.kind(), right.kind()) {
        (ValueKind::Global(one, s), ValueKind::Global(other, t))
            if one == other && unfolds(kernel, *one) =>
        {
            spines(kernel, depth, s, t)?
        }
        (ValueKind::Fix(one, e, s), ValueKind::Fix(other, f, t))
            if fix_unfolds(kernel, *one) && fix_unfolds(kernel, *other) =>
        {
            fixes(kernel, depth, (*one, e), (*other, f))? && spines(kernel, depth, s, t)?
        }
        _ => return Ok(None),
    };
    if answer {
        return Ok(Some(true));
    }
    kernel.cache.levels.truncate(mark);
    Ok(None)
}

/// True when `whnf` would unfold a call of this global.
fn unfolds(kernel: &Kernel, id: lus_core::ids::GlobalId) -> bool {
    kernel.signature.global(id).is_some_and(|decl| {
        decl.kind == GlobalKind::Def && decl.unfold == Unfold::Transparent && decl.body.is_some()
    })
}

/// True when `whnf` would unfold a call of this `Fix`.
fn fix_unfolds(kernel: &Kernel, id: lus_core::ids::FixId) -> bool {
    kernel
        .store
        .fix_data(id)
        .is_some_and(|data| data.unfold == Unfold::Transparent)
}

/// Two values in weak head normal form.
fn structural(
    kernel: &mut Kernel,
    depth: Lvl,
    left: &Value,
    right: &Value,
) -> Result<bool, Refusal> {
    use ValueKind as V;
    match (left.kind(), right.kind()) {
        (V::Lam(one, c), V::Lam(other, d)) => {
            let Some(vars) = telescopes(kernel, depth, one, other)? else {
                return Ok(false);
            };
            let inner = deeper(depth, vars.len());
            let body = open(kernel, c, &vars, Origin::CHECKER)?;
            let other_body = open(kernel, d, &vars, Origin::CHECKER)?;
            same(kernel, inner, &body, &other_body)
        }
        (V::Lam(telescope, closure), _) => eta(kernel, depth, telescope, closure, right),
        (_, V::Lam(telescope, closure)) => eta(kernel, depth, telescope, closure, left),
        (V::Tuple(one), V::Tuple(other)) => values(kernel, depth, one, other),
        (V::Tuple(fields), _) => tuple_eta(kernel, depth, fields, right),
        (_, V::Tuple(fields)) => tuple_eta(kernel, depth, fields, left),
        (V::Pi(one, c), V::Pi(other, d)) => {
            let Some(vars) = telescopes(kernel, depth, one, other)? else {
                return Ok(false);
            };
            let inner = deeper(depth, vars.len());
            let result = open(kernel, c, &vars, Origin::CHECKER)?;
            let other_result = open(kernel, d, &vars, Origin::CHECKER)?;
            same(kernel, inner, &result, &other_result)
        }
        (V::TupleTy(one, _), V::TupleTy(other, _)) => {
            Ok(telescopes(kernel, depth, one, other)?.is_some())
        }
        (V::Sort(one), V::Sort(other)) => {
            if one != other {
                kernel.cache.levels.push((*one, *other));
            }
            Ok(true)
        }
        (V::TypeCon(one, a), V::TypeCon(other, b)) => {
            Ok(one == other && values(kernel, depth, a, b)?)
        }
        (V::Ctor(one, a), V::Ctor(other, b)) => Ok(one == other && values(kernel, depth, a, b)?),
        (V::Nat(one), V::Nat(other)) => Ok(one == other),
        (V::Nat(number), V::Ctor(id, args)) | (V::Ctor(id, args), V::Nat(number)) => {
            peel(kernel, depth, number, *id, args)
        }
        (V::U64(one), V::U64(other)) => Ok(one == other),
        (V::Str(one), V::Str(other)) => Ok(one == other),
        (V::Var(one, s), V::Var(other, t)) => Ok(one == other && spines(kernel, depth, s, t)?),
        (V::Global(one, s), V::Global(other, t)) => {
            Ok(one == other && spines(kernel, depth, s, t)?)
        }
        (V::Fix(one, e, s), V::Fix(other, f, t)) => {
            Ok(fixes(kernel, depth, (*one, e), (*other, f))? && spines(kernel, depth, s, t)?)
        }
        (V::Decided(one, s), V::Decided(other, t)) => {
            Ok(decided_goals(kernel, depth, *one, *other)? && spines(kernel, depth, s, t)?)
        }
        (V::Join(one), V::Join(other)) => joins(kernel, depth, one, other),
        _ => Ok(false),
    }
}

/// The level `count` binders below `depth`.
fn deeper(depth: Lvl, count: usize) -> Lvl {
    Lvl(depth
        .0
        .saturating_add(u32::try_from(count).unwrap_or(u32::MAX)))
}

/// Two telescopes, binder by binder: the same number of binders, the same
/// mark and the same `implicit` on each, and convertible types, each under
/// fresh variables for the binders before it. The names do not count. The
/// fresh variables are returned, for what stands under the binders.
fn telescopes(
    kernel: &mut Kernel,
    depth: Lvl,
    one: &Telescope,
    other: &Telescope,
) -> Result<Option<Vec<Value>>, Refusal> {
    let left = binders(kernel, one, Origin::CHECKER)?;
    let right = binders(kernel, other, Origin::CHECKER)?;
    if left.len() != right.len() {
        return Ok(None);
    }
    let vars = fresh(depth, left.len());
    for (at, (a, b)) in left.iter().zip(&right).enumerate() {
        if a.mark != b.mark || a.implicit != b.implicit {
            return Ok(None);
        }
        let earlier = vars.get(..at).unwrap_or(&[]);
        let a_ty = binder_type(kernel, one, a, earlier)?;
        let b_ty = binder_type(kernel, other, b, earlier)?;
        if !same(kernel, deeper(depth, at), &a_ty, &b_ty)? {
            return Ok(None);
        }
    }
    Ok(Some(vars))
}

/// Eta for functions: a function against a value that is not one compares
/// the body with the value called on fresh variables.
fn eta(
    kernel: &mut Kernel,
    depth: Lvl,
    telescope: &Telescope,
    closure: &Closure,
    other: &Value,
) -> Result<bool, Refusal> {
    if !callable(kernel, other) {
        return Ok(false);
    }
    let count = binders(kernel, telescope, Origin::CHECKER)?.len();
    let vars = fresh(depth, count);
    let body = open(kernel, closure, &vars, Origin::CHECKER)?;
    let called = eval::apply(kernel, other, vars, Origin::CHECKER)?;
    same(kernel, deeper(depth, count), &body, &called)
}

/// True when a value in weak head normal form can be called: a stuck head,
/// or a constructor or a type former that waits for arguments.
fn callable(kernel: &Kernel, value: &Value) -> bool {
    match value.kind() {
        ValueKind::Var(..) | ValueKind::Global(..) | ValueKind::Fix(..) => true,
        ValueKind::Decided(..) => true,
        ValueKind::Ctor(id, args) => {
            eval::ctor_shape(kernel, *id).is_some_and(|(p, f)| args.len() < p + f)
        }
        ValueKind::TypeCon(id, args) => kernel.signature.type_con(*id).is_some_and(|decl| {
            let arity = kernel.store.telescope_len(decl.params) as usize
                + kernel.store.telescope_len(decl.indices) as usize;
            args.len() < arity
        }),
        _ => false,
    }
}

/// Eta for tuples: a tuple against a stuck value compares each field with
/// the projection of the value.
fn tuple_eta(
    kernel: &mut Kernel,
    depth: Lvl,
    fields: &[Value],
    other: &Value,
) -> Result<bool, Refusal> {
    let stuck = matches!(
        other.kind(),
        ValueKind::Var(..) | ValueKind::Global(..) | ValueKind::Fix(..) | ValueKind::Decided(..)
    );
    if !stuck {
        return Ok(false);
    }
    for (at, field) in fields.iter().enumerate() {
        let number = u32::try_from(at).unwrap_or(u32::MAX);
        let projected = eval::project(kernel, other, number, Origin::CHECKER)?;
        if !same(kernel, depth, field, &projected)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// A literal against a constructor of `Nat`: `zero` is `0`, and `succ(x)` is
/// `n` when `x` is `n - 1` (`lang.md` 2.11). The literal is peeled, never the
/// other side counted.
fn peel(
    kernel: &mut Kernel,
    depth: Lvl,
    number: &num_bigint::BigUint,
    id: lus_core::ids::CtorId,
    args: &[Value],
) -> Result<bool, Refusal> {
    let builtins = kernel.signature.builtins();
    if builtins.zero == Some(id) {
        return Ok(args.is_empty() && *number == num_bigint::BigUint::ZERO);
    }
    if builtins.succ != Some(id) || *number == num_bigint::BigUint::ZERO {
        return Ok(false);
    }
    let [pred] = args else {
        return Ok(false);
    };
    let less = Value::new(ValueKind::Nat(number - 1u32));
    same(kernel, depth, &less, pred)
}

/// Two lists of values, pairwise.
fn values(
    kernel: &mut Kernel,
    depth: Lvl,
    one: &[Value],
    other: &[Value],
) -> Result<bool, Refusal> {
    if one.len() != other.len() {
        return Ok(false);
    }
    for (a, b) in one.iter().zip(other) {
        if !same(kernel, depth, a, b)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Two environments, variable by variable.
fn envs(kernel: &mut Kernel, depth: Lvl, one: &Env, other: &Env) -> Result<bool, Refusal> {
    if one.same(other) {
        return Ok(true);
    }
    if one.len() != other.len() {
        return Ok(false);
    }
    values(kernel, depth, &one.values(), &other.values())
}

/// Two spines, elimination by elimination.
fn spines(kernel: &mut Kernel, depth: Lvl, one: &[Elim], other: &[Elim]) -> Result<bool, Refusal> {
    if one.len() != other.len() {
        return Ok(false);
    }
    for (a, b) in one.iter().zip(other) {
        let equal = match (a, b) {
            (Elim::App(x), Elim::App(y)) => values(kernel, depth, x, y)?,
            (Elim::Proj(x), Elim::Proj(y)) => x == y,
            (Elim::Match(x, e), Elim::Match(y, f)) if x == y => envs(kernel, depth, e, f)?,
            (Elim::Match(x, e), Elim::Match(y, f)) => matches(kernel, depth, (*x, e), (*y, f))?,
            _ => false,
        };
        if !equal {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Two local functions: the same `Fix` in convertible environments, or two
/// `Fix`es of different ids (one term written twice, or a copy of it) that
/// hold the same thing. Those are compared as functions: the same kind and
/// `unfold`, the same binders, and the same result and body under fresh
/// variables for the binders and one fresh variable for the function itself
/// on both sides, so a call of itself inside is compared by its arguments
/// and never unfolded here.
fn fixes(
    kernel: &mut Kernel,
    depth: Lvl,
    (one, e): (lus_core::ids::FixId, &Env),
    (other, f): (lus_core::ids::FixId, &Env),
) -> Result<bool, Refusal> {
    if one == other {
        return envs(kernel, depth, e, f);
    }
    let store = kernel.store;
    let (Some(a), Some(b)) = (store.fix_data(one), store.fix_data(other)) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if a.kind != b.kind || a.unfold != b.unfold {
        return Ok(false);
    }
    let left = Telescope::of_term(e.clone(), a.telescope);
    let right = Telescope::of_term(f.clone(), b.telescope);
    let Some(vars) = telescopes(kernel, depth, &left, &right)? else {
        return Ok(false);
    };
    let inner = deeper(depth, vars.len());
    let result = eval::eval(kernel, &e.extend(&vars), a.result)?;
    let other_result = eval::eval(kernel, &f.extend(&vars), b.result)?;
    if !same(kernel, inner, &result, &other_result)? {
        return Ok(false);
    }
    let itself = Value::var(inner);
    let body = eval::eval(kernel, &e.extend(&vars).push(itself.clone()), a.body)?;
    let other_body = eval::eval(kernel, &f.extend(&vars).push(itself), b.body)?;
    same(kernel, deeper(inner, 1), &body, &other_body)
}

/// Two stuck `match`es of different ids on the same scrutinee: one term
/// written twice, or a copy of it. They are equal when their motives and
/// their branches are, each under fresh variables for what it binds.
fn matches(
    kernel: &mut Kernel,
    depth: Lvl,
    (one, e): (MatchId, &Env),
    (other, f): (MatchId, &Env),
) -> Result<bool, Refusal> {
    let store = kernel.store;
    let (Some(a), Some(b)) = (store.match_data(one), store.match_data(other)) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    if a.type_con != b.type_con {
        return Ok(false);
    }
    let var = fresh(depth, 1);
    let motive = eval::eval(kernel, &e.extend(&var), a.motive)?;
    let other_motive = eval::eval(kernel, &f.extend(&var), b.motive)?;
    if !same(kernel, deeper(depth, 1), &motive, &other_motive)? {
        return Ok(false);
    }
    let (left, right) = (store.branches(a.branches), store.branches(b.branches));
    if left.len() != right.len() {
        return Ok(false);
    }
    for (x, y) in left.iter().zip(right) {
        if x.ctor != y.ctor {
            return Ok(false);
        }
        // A constructor's branch binds its fields; the branch of a tuple
        // binds one variable for each name it gives.
        let count = match x.ctor {
            Some(ctor) => match eval::ctor_shape(kernel, ctor) {
                Some((_, fields)) => fields,
                None => return Err(kernel.refuse(Origin::CHECKER, Why::Malformed)),
            },
            None => {
                if x.names.len() != y.names.len() {
                    return Ok(false);
                }
                x.names.len() as usize
            }
        };
        let vars = fresh(depth, count);
        let body = eval::eval(kernel, &e.extend(&vars), x.body)?;
        let other_body = eval::eval(kernel, &f.extend(&vars), y.body)?;
        if !same(kernel, deeper(depth, count), &body, &other_body)? {
            return Ok(false);
        }
    }
    match (a.default, b.default) {
        (None, None) => Ok(true),
        (Some(x), Some(y)) => {
            let body = eval::eval(kernel, e, x)?;
            let other_body = eval::eval(kernel, f, y)?;
            same(kernel, depth, &body, &other_body)
        }
        _ => Ok(false),
    }
}

/// Two decided holes are one proof when their goals are convertible, whatever
/// evidence each carries (`lang.md` 3.1).
fn decided_goals(
    kernel: &mut Kernel,
    depth: Lvl,
    one: lus_core::ids::DecidedId,
    other: lus_core::ids::DecidedId,
) -> Result<bool, Refusal> {
    if one == other {
        return Ok(true);
    }
    let store = kernel.store;
    let (Some(a), Some(b)) = (store.decided(one), store.decided(other)) else {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    };
    let goal = eval::eval(kernel, &Env::new(), a.goal)?;
    let other_goal = eval::eval(kernel, &Env::new(), b.goal)?;
    same(kernel, depth, &goal, &other_goal)
}

/// Two `Join`s are equal when their record, address, state and permissions
/// are, over the same cells.
fn joins(kernel: &mut Kernel, depth: Lvl, one: &Joined, other: &Joined) -> Result<bool, Refusal> {
    Ok(one.cells == other.cells
        && same(kernel, depth, &one.record, &other.record)?
        && same(kernel, depth, &one.ptr, &other.ptr)?
        && same(kernel, depth, &one.state, &other.state)?
        && values(kernel, depth, &one.perms, &other.perms)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::testing::Program;

    #[test]
    fn literals_convert_by_value() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let one = Value::new(ValueKind::U64(1));
        let also = Value::new(ValueKind::U64(1));
        let two = Value::new(ValueKind::U64(2));
        assert_eq!(conv(&mut kernel, Lvl(0), &one, &also), Ok(true));
        assert_eq!(conv(&mut kernel, Lvl(0), &one, &two), Ok(false));
    }

    #[test]
    fn two_sorts_are_equal_and_make_their_levels_equal() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let (a, b) = (kernel.levels.fresh(), kernel.levels.fresh());
        let left = Value::new(ValueKind::Sort(a));
        let right = Value::new(ValueKind::Sort(b));
        assert_eq!(conv(&mut kernel, Lvl(0), &left, &right), Ok(true));
        let found = kernel.levels.constraints();
        assert_eq!(found.len(), 2);
        assert!(found.iter().all(|constraint| !constraint.strict));
    }

    #[test]
    fn a_comparison_that_fails_leaves_no_level_behind() {
        let program = Program::new();
        let mut kernel = program.kernel();
        let (a, b) = (kernel.levels.fresh(), kernel.levels.fresh());
        let left = Value::new(ValueKind::Tuple(vec![
            Value::new(ValueKind::Sort(a)),
            Value::new(ValueKind::U64(1)),
        ]));
        let right = Value::new(ValueKind::Tuple(vec![
            Value::new(ValueKind::Sort(b)),
            Value::new(ValueKind::U64(2)),
        ]));
        assert_eq!(conv(&mut kernel, Lvl(0), &left, &right), Ok(false));
        assert!(kernel.levels.constraints().is_empty());
    }
}
