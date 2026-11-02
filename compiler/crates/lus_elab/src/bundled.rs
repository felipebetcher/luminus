//! The casts and the congs the checker writes where it stands, with their
//! families closed over what they would capture (`lang.md` 2.5 and 3.4).
//! The closing itself is `lus_decide::closed`, which reads a scope by
//! levels: this closes the arguments over the locals in scope, gives it that
//! scope, and opens what it writes over the locals again.

use lus_core::ids::{GlobalId, LocalId, Lvl, Origin, TermId};
use lus_core::value::{Env, Value};
use lus_decide::closed::{self, Scope};

use crate::ctx::{Ctx, LocalKind, TypingScope};
use crate::error::Elab;

/// The scope of the locals where the checker stands, by levels: the local at
/// each level, and what a branch defined and what a name stands for at
/// each level, which are put in force by level while the closing runs, as
/// they are in force by local here.
struct AtLevels<'r> {
    scope: Scope<'r>,
    ids: Vec<LocalId>,
    defs: Vec<(Lvl, Value<'r>)>,
    names: Vec<(Lvl, Value<'r>)>,
}

/// The scope of the locals where the checker stands, read by levels.
fn scope_here<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, AtLevels<'r>> {
    let TypingScope { locals, ids } = ctx.typing_scope()?;
    let bound: Vec<(Value<'r>, Option<Value<'r>>)> = ctx
        .locals()
        .iter()
        .filter(|local| local.kind.binds())
        .map(|local| {
            let value = match &local.kind {
                LocalKind::Defined(value) => Some(*value),
                _ => None,
            };
            (local.ty, value)
        })
        .collect();
    let mut types = Vec::with_capacity(bound.len());
    let mut values = Env::empty();
    let mut defs = Vec::new();
    let mut names = Vec::new();
    for (at, (ty, value)) in bound.iter().enumerate() {
        let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
        let before = ids.get(..at).unwrap_or_default();
        types.push(ctx.in_levels(ty, before)?);
        let value = match value {
            Some(value) => ctx.in_levels(value, before)?,
            None => Value::var(level),
        };
        values = values.push(ctx.cx().region(), value);
        let Some(&id) = ids.get(at) else {
            continue;
        };
        if let Some(defined) = ctx.cx().def(id).copied() {
            defs.push((level, ctx.in_levels(&defined, before)?));
        }
        if ctx.cx().is_name(id) {
            names.push((level, value));
        }
    }
    let scope = Scope {
        depth: Lvl(u32::try_from(ids.len()).unwrap_or(u32::MAX)),
        types: std::rc::Rc::from(types),
        values,
        names: ctx.names(),
        locals,
        held: ctx.made_name("held"),
        blank: ctx.no_name(),
        rule: closed::KeptRule::default(),
    };
    Ok(AtLevels {
        scope,
        ids,
        defs,
        names,
    })
}

/// One closing of `lus_decide::closed` asked where the checker stands.
fn closed_here<'r>(
    ctx: &mut Ctx<'_, 'r>,
    args: [TermId; 6],
    run: impl FnOnce(
        &mut lus_core::eval::Cx<'r>,
        &mut lus_core::level::LevelGraph,
        &Scope<'r>,
        [TermId; 6],
    ) -> Result<TermId, lus_core::error::CoreError>,
) -> Elab<'r, TermId> {
    let AtLevels {
        scope,
        ids,
        defs,
        names,
    } = scope_here(ctx)?;
    let mut closed_args = args;
    for arg in &mut closed_args {
        *arg = ctx.close_over(*arg, &ids)?;
    }
    let saved = ctx.cx().save_defs();
    for (level, value) in defs {
        ctx.cx_mut().push_def(level, value);
    }
    for (level, value) in names {
        ctx.cx_mut().set_name(level, value);
    }
    let made = {
        let (cx, levels) = ctx.core_mut();
        run(cx, levels, &scope, closed_args)
    };
    ctx.cx_mut().swap_defs(saved);
    let made = made?;
    match ids.is_empty() {
        true => Ok(made),
        false => Ok(lus_core::abstraction::instantiate_locals(
            ctx.cx_mut(),
            made,
            &ids,
        )?),
    }
}

/// `cast(T, from, to, family, value, eq)` of the prelude, as `cast_with`
/// over the family closed where it names a value the rule keeps out.
///
/// # Cost
///
/// One [`Ctx::typing_scope`] and a reading of the type of each local in
/// scope at its level, and of each definition and name in force on one, one
/// abstraction of each argument over the scope, the closing, and one
/// instantiation of what it writes.
pub fn cast_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cast: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> Elab<'r, TermId> {
    closed_here(ctx, args, |cx, levels, scope, args| {
        closed::cast(cx, levels, scope, cast, args, origin)
    })
}

/// `cong(A, B, f, a, b, eq)` of the prelude, as `cong_with` over the
/// function closed where it names a value the rule keeps out.
///
/// # Cost
///
/// As [`cast_call`].
pub fn cong_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cong: GlobalId,
    args: [TermId; 6],
    origin: Origin,
) -> Elab<'r, TermId> {
    closed_here(ctx, args, |cx, levels, scope, args| {
        closed::cong(cx, levels, scope, cong, args, origin)
    })
}
