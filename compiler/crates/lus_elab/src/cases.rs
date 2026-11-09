//! An address that is a `match` (`lang.md` 4.6): a request whose address is
//! stuck on a scrutinee, or that an equation in scope ties to an address
//! stuck on one, is answered under each constructor of the scrutinee.
//!
//! Under each case the scrutinee is that constructor of fresh fields, as in
//! a branch the program writes, and the search runs there: the token whose
//! address is the one asked, by conversion or by 3.2 and 3.1. A case whose
//! answer is still stuck is split again, up to eight scrutinees in all
//! (LUS9006 past them). The tokens found make one set, and the checker
//! binds them in front of the statement:
//!
//! ```text
//! (found, rest) = match s { .Yes { (right, left) } .No { (left, right) } };
//! ```
//!
//! Each branch gives every token of the set once, the one found first, so
//! the branches leave the same tokens (section 2.6). The type of each field
//! is the type every case gives it: one type where they agree, and where
//! they differ the head they share with a `match` on the scrutinee at each
//! argument that differs, as the branches of a `match` the program writes
//! leave a token. So the address, the content and the part of a token that
//! differ by case are such a `match`, which 3.1 reads as an atom. The token
//! found is at the `match` of the addresses each case found, and the request
//! asked again under the binding finds it there, by conversion or by 3.2.
//!
//! The search under the cases runs where the request is asked, and the move
//! names what it found by paths and levels: the statement is undone before
//! the binding is written, and what it made is gone. A scrutinee that is no
//! local is the one value the move keeps. It is made again from its quoted
//! term, with every unknown solved, and its terms stay past the undo.
//! Written in front of the statement, it reads a local in scope whose value
//! it is, by its name; else it is written from its value, and a `match` in
//! the body of a function it holds is put on a binding of its scrutinee
//! again, with its type, as the program writes one (`lang.md` 2.6).
//!
//! A scrutinee that is a local nothing defined is split on as it is: a
//! branch defines it as its constructor, so what is written over it reduces
//! there, in the core as here (section 2.6). Any other scrutinee, a call or
//! a path, is first a binding with no name, as the scrutinee of a `match`
//! the program writes is, and the split is on that binding:
//!
//! ```text
//! (found, rest) = { s' = lt(n, m); match s' { .Yes { .. } .No { .. } } };
//! ```
//!
//! What the split reads, the address asked and the types of the tokens, is
//! read with the scrutinee as the binding, so it reduces under each case. A
//! token whose type names the scrutinee is cast there along the hypothesis
//! of the branch, `Equal(s, .C(fields))`, to its type read so. No branch
//! defines such a scrutinee, so an equation that ties an address to a
//! `match` on it does not reduce under the cases: where it ties the address
//! asked, the cases answer the address it is tied to, and the request asked
//! again finds the token by 3.2 along that equation; where it ties the
//! address of a token in scope, the token is read at the address it is tied
//! to, and cast there by 3.2 where the binding takes it.

use std::collections::BTreeMap;

use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::value::{Elim, Env, Head, Spine, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Lvl, MatchId, Name, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::{Binder, BranchData, LetData, MatchData, Term, Written};

use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::matching::{CheckerBranch, checker_branch_of};
use crate::memory::{Rest, Same, same_address, with_tuple};
use crate::moves::{Kind, Move, Token};

/// What a message calls the binding that takes the tokens apart by case.
pub const CASE: &str = "the split by case";

/// How deep the reading of a value looks for a scrutinee, and how deep two
/// values are joined argument by argument.
const MAX_READ: u32 = 16;

/// What the search under the cases found: where it split, and the token of
/// each case. It names locals by level and tokens by path.
pub struct Plan<'r> {
    node: Node<'r>,
    /// The tokens of the set, in the order the cases first find them.
    pub tokens: Vec<Token>,
    /// For each token of the set, whether the cases read it at the address
    /// an equation ties its own to.
    tied: Vec<bool>,
    /// The address asked, where it names nothing the statement made: a
    /// token that a case found at it by a proof is cast to it.
    at: Option<Value<'r>>,
    /// Where the address stands among the arguments of the token.
    place: usize,
    /// The type of the address, as a token in scope has it.
    ty: Value<'r>,
}

/// How far the cases go: the token a case found, by its place in the set,
/// or a split on a scrutinee.
enum Node<'r> {
    Leaf(Leaf),
    Split(Split<'r>),
}

/// The token a case found.
#[derive(Clone, Copy)]
struct Leaf {
    /// Its place among the tokens in scope, then in the set.
    found: usize,
    /// Whether it is at the address asked by a proof, and not as it is.
    cast: bool,
}

/// A split on one scrutinee.
struct Split<'r> {
    /// What is split on.
    on: On<'r>,
    /// Each constructor that index unification lets through, and what is
    /// found under it.
    cases: Vec<(CtorId, Node<'r>)>,
}

/// What a split takes apart.
#[derive(Clone)]
enum On<'r> {
    /// A local that nothing defined, which each branch defines.
    Local(Lvl),
    /// Any other value of a `type`, with its type: the checker binds it
    /// with no name, and the split is on that binding.
    Bound(Value<'r>, Value<'r>),
}

/// A scrutinee the checker bound with no name, where a case of the split
/// on it stands: what the case reads names the binding where it names the
/// scrutinee.
#[derive(Clone)]
struct Bound<'r> {
    /// The scrutinee, in the scope of the split.
    value: Value<'r>,
    /// Its type.
    ty: Value<'r>,
    /// The binding.
    level: Lvl,
    /// The hypothesis of the case, `Equal(value, .C(fields))`, where index
    /// unification held and the binding is that constructor.
    hypothesis: Option<Lvl>,
}

/// A token in scope that may answer.
#[derive(Clone)]
struct Held<'r> {
    root: Lvl,
    steps: Vec<(u32, Name)>,
    /// Its type as the cases read it: at the address it is tied to, where
    /// it is.
    ty: Value<'r>,
    /// Whether it is read at the address an equation ties its own to.
    tied: bool,
}

/// What a request asks, as the search under the cases reads it.
#[derive(Clone)]
struct Asked<'r> {
    /// The former of the token asked.
    former: GlobalId,
    /// Where its address stands among its arguments.
    place: usize,
    /// The address asked.
    at: Value<'r>,
    /// Its type, a `Pointer`.
    ty: Value<'r>,
    /// Where the request stands.
    origin: Origin,
}

/// Why the search under the cases stopped.
enum Stop {
    /// A case found no token at the address, or several.
    Nothing,
    /// More than eight scrutinees.
    TooMany,
}

/// What the search splits on where a stuck `match` waits on `scrutinee`: a
/// local that nothing defined, or any other value of a `type` with no
/// unknown left to solve, which is bound with no name first.
fn split_on<'r>(ctx: &mut Ctx<'_, 'r>, scrutinee: &Value<'r>) -> Elab<'r, Option<On<'r>>> {
    let scrutinee = ctx.force(scrutinee)?;
    if let Value::Rigid(Head::Var(level), spine) = &scrutinee
        && spine.is_empty()
        && ctx.cx().def(*level).is_none()
    {
        return Ok(Some(On::Local(*level)));
    }
    // The scrutinee as it stands where the checker does: each unknown
    // solved, and none left to solve. It is made again from its quoted
    // term, which holds the solutions, so that nothing in it reads an
    // unknown the undo takes back, and the terms it stands on are kept past
    // the undo of the statement, where the binding is written.
    let written = ctx.quote(&scrutinee)?;
    if lus_core::zonk::has_unsolved_meta(ctx.cx(), written).is_some() {
        return Ok(None);
    }
    let scrutinee = ctx.eval(written)?;
    let Some(ty) = crate::memory::type_of_value(ctx, &scrutinee) else {
        return Ok(None);
    };
    if !matches!(ctx.force(&ty)?, Value::TypeCon(..)) {
        return Ok(None);
    }
    if scrutinee_term(ctx, &scrutinee, Origin::CHECKER)?.is_none() {
        return Ok(None);
    }
    ctx.note_kept_terms();
    Ok(Some(On::Bound(scrutinee, ty)))
}

/// The value of the binding with no name of a scrutinee that is no local,
/// where the checker stands: a local in scope whose value it is, read by
/// its name as the program reads it, or else the scrutinee written again
/// from its value. A function the scrutinee holds is written again from
/// its value too, and a body that binds a value comes out with a `match`
/// on the value it bound, which no binding stands for: such a scrutinee
/// has no binding (`lang.md` 2.6 and 4.6).
fn scrutinee_term<'r>(
    ctx: &mut Ctx<'_, 'r>,
    scrutinee: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let defined: Vec<(Lvl, Value)> = ctx
        .locals()
        .iter()
        .rev()
        .filter_map(|local| match &local.kind {
            crate::ctx::LocalKind::Defined(value) => Some((local.level, *value)),
            _ => None,
        })
        .collect();
    for (level, value) in defined {
        // A hole of the program in the value is decided here, as where the
        // request asked it (`lang.md` 3.1, "When"): the undo of the
        // statement took that answer back.
        let mut same = crate::call::converts_as_is(ctx, &value, scrutinee)?;
        if !same && ctx.decide_holes_in(&value)? {
            same = crate::call::converts_as_is(ctx, &value, scrutinee)?;
        }
        if same {
            let Some(ix) = level.to_index(ctx.depth()) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            return Ok(Some(ctx.add(Term::Var(ix), origin)));
        }
    }
    let depth = ctx.depth();
    let Ok(written) = quote(ctx.cx_mut(), depth, scrutinee, QuoteMode::Folded) else {
        return Ok(None);
    };
    Ok(Some(rebound(ctx, written)?))
}

/// A scrutinee written again from its value, with each `match` in the body
/// of a function it holds on a binding of its scrutinee, as the program
/// writes one (`lang.md` 2.6). Computing the body inlined the binding the
/// program had, and a `match` that runs is on a path.
fn rebound<'r>(ctx: &mut Ctx<'_, 'r>, written: TermId) -> Elab<'r, TermId> {
    let mut types = BTreeMap::new();
    let scope = Inside {
        env: *ctx.env(),
        depth: ctx.depth(),
        types: Vec::new(),
    };
    scrutinee_types(ctx, written, &scope, false, &mut types, 0)?;
    if types.is_empty() {
        return Ok(written);
    }
    let name = ctx.no_name();
    let depth = ctx.depth();
    Ok(rebind(ctx.cx_mut(), written, (&types, name), depth, 0)?)
}

/// Where a walk of a written term stands: the values of the binders in
/// scope, a variable for each one the term itself binds, and the type of
/// each of those where it is known.
#[derive(Clone)]
struct Inside<'r> {
    env: Env<'r>,
    depth: Lvl,
    types: Vec<Option<Value<'r>>>,
}

impl<'r> Inside<'r> {
    /// The same under one more binder of the term, of that type.
    fn under(&self, region: &'r Region, ty: Option<Value<'r>>) -> Inside<'r> {
        let mut types = self.types.clone();
        types.push(ty);
        Inside {
            env: self.env.push(region, Value::var(self.depth)),
            depth: Lvl(self.depth.0.saturating_add(1)),
            types,
        }
    }
}

/// The type of the scrutinee of each `match` in the body of a function that
/// is no path, by the `match`, as a term where the `match` stands. A type
/// never runs, so a `match` in one is left as it is.
fn scrutinee_types<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    inside: &Inside<'r>,
    in_body: bool,
    types: &mut BTreeMap<MatchId, TermId>,
    rec: u32,
) -> Elab<'r, ()> {
    if rec >= MAX_READ * MAX_READ {
        return Err(ElabError::Core(CoreError::TooDeep));
    }
    let Some(node) = ctx.cx().store().term(term) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let next = rec.saturating_add(1);
    if let Term::Match(id) = node
        && let Some(data) = ctx.cx().store().match_data(id)
    {
        // A type is read only in code that runs: a `match` there may need a
        // binding, and a branch there types its fields by it.
        let ty = match in_body {
            true => scrutinee_type(ctx, inside, &data)?,
            false => None,
        };
        if in_body && !is_path(ctx, data.scrutinee) {
            // Every binder on the way to code that runs has its type, so
            // the core reads the type of any scrutinee there.
            let Some(ty) = ty else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            types.insert(id, ty);
        }
        let ty = match ty {
            Some(ty) => Some(ctx.eval_in(&inside.env, ty)?),
            None => None,
        };
        return match_types(ctx, (&data, ty), inside, in_body, types, next);
    }
    // The binders of a function and of a binding have their types, which a
    // call through one of them needs.
    if let Term::Lam(telescope, body) | Term::Pi(telescope, body, _) = node {
        let binders = ctx
            .cx()
            .store()
            .telescope(telescope)
            .unwrap_or_default()
            .to_vec();
        let mut here = inside.clone();
        for binder in binders {
            scrutinee_types(ctx, binder.ty, &here, false, types, next)?;
            let ty = ctx.eval_in(&here.env, binder.ty)?;
            here = here.under(ctx.cx().region(), Some(ty));
        }
        // The result of a function type is a type, which never runs.
        let in_body = matches!(node, Term::Lam(..));
        return scrutinee_types(ctx, body, &here, in_body, types, next);
    }
    // A local recursive function stands under its binders, and its body
    // under the function too, of the type its binders and result make.
    if let Term::Fix(id) = node
        && let Some(data) = ctx.cx().store().fix_data(id)
    {
        let binders = ctx
            .cx()
            .store()
            .telescope(data.telescope)
            .unwrap_or_default()
            .to_vec();
        let mut here = inside.clone();
        for binder in binders {
            scrutinee_types(ctx, binder.ty, &here, false, types, next)?;
            let ty = ctx.eval_in(&here.env, binder.ty)?;
            here = here.under(ctx.cx().region(), Some(ty));
        }
        scrutinee_types(ctx, data.result, &here, false, types, next)?;
        let itself = Value::Pi(
            lus_core::value::Closure {
                env: inside.env,
                telescope: data.telescope,
                body: data.result,
            },
            lus_term::term::PiClass::Computed,
        );
        return scrutinee_types(
            ctx,
            data.body,
            &here.under(ctx.cx().region(), Some(itself)),
            true,
            types,
            next,
        );
    }
    if let Term::Let(id) = node
        && let Some(data) = ctx.cx().store().let_data(id)
    {
        scrutinee_types(ctx, data.ty, inside, false, types, next)?;
        scrutinee_types(ctx, data.value, inside, in_body, types, next)?;
        let ty = ctx.eval_in(&inside.env, data.ty)?;
        return scrutinee_types(
            ctx,
            data.body,
            &inside.under(ctx.cx().region(), Some(ty)),
            in_body,
            types,
            next,
        );
    }
    let held = lus_term::children::children(ctx.cx().store(), ctx.cx().signature(), node)?;
    for child in held {
        let mut here = inside.clone();
        for _ in 0..child.binders {
            here = here.under(ctx.cx().region(), None);
        }
        scrutinee_types(ctx, child.term, &here, in_body, types, next)?;
    }
    Ok(())
}

/// [`scrutinee_types`] inside a `match` whose scrutinee is of type `ty`,
/// where it is known: the motive stands under the scrutinee, and a branch
/// under its fields, of the types its constructor gives them there, then
/// under its hypotheses.
fn match_types<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (data, ty): (&MatchData, Option<Value<'r>>),
    inside: &Inside<'r>,
    in_body: bool,
    types: &mut BTreeMap<MatchId, TermId>,
    rec: u32,
) -> Elab<'r, ()> {
    scrutinee_types(ctx, data.scrutinee, inside, in_body, types, rec)?;
    scrutinee_types(
        ctx,
        data.motive,
        &inside.under(ctx.cx().region(), ty),
        false,
        types,
        rec,
    )?;
    if let Some(default) = data.default {
        scrutinee_types(ctx, default, inside, in_body, types, rec)?;
    }
    let branches = ctx.cx().store().branches(data.branches).to_vec();
    for branch in branches {
        let mut here = inside.clone();
        for field in field_types(ctx, ty.as_ref(), &branch, inside)? {
            here = here.under(ctx.cx().region(), field);
        }
        let hypotheses = ctx
            .cx()
            .store()
            .telescope(branch.hypotheses)
            .unwrap_or_default()
            .to_vec();
        for hypothesis in hypotheses {
            scrutinee_types(ctx, hypothesis.ty, &here, false, types, rec)?;
            let stated = ctx.eval_in(&here.env, hypothesis.ty)?;
            here = here.under(ctx.cx().region(), Some(stated));
        }
        scrutinee_types(ctx, branch.body, &here, in_body, types, rec)?;
    }
    Ok(())
}

/// The type of each field a branch binds, where the type of the scrutinee
/// is known: the fields of its constructor at the parameters of the type,
/// or the fields of a tuple type.
fn field_types<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: Option<&Value<'r>>,
    branch: &BranchData,
    inside: &Inside<'r>,
) -> Elab<'r, Vec<Option<Value<'r>>>> {
    let count = lus_term::children::branch_fields(ctx.cx().store(), ctx.cx().signature(), branch)?;
    let unknown = vec![None; count as usize];
    let Some(ty) = ty else {
        return Ok(unknown);
    };
    let (mut env, telescope) = match (ctx.force(ty)?, branch.ctor) {
        (Value::TypeCon(type_con, args, at), Some(ctor)) => {
            let signature = ctx.cx().signature();
            let (Some(decl), Some(made)) = (signature.type_con(type_con), signature.ctor(ctor))
            else {
                return Ok(unknown);
            };
            let params = ctx.cx().store().telescope_len(decl.own_params) as usize;
            let mut env = lus_core::eval::former_env(ctx.cx(), type_con, at);
            for arg in args.iter().take(params) {
                env = env.push(ctx.cx().region(), *arg);
            }
            (env, made.own_fields)
        }
        (Value::TupleTy(closure, _), None) => (closure.env, closure.telescope),
        _ => return Ok(unknown),
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(telescope)
        .unwrap_or_default()
        .to_vec();
    if binders.len() != count as usize {
        return Ok(unknown);
    }
    let mut out = Vec::with_capacity(binders.len());
    for (step, binder) in binders.iter().enumerate() {
        out.push(Some(ctx.eval_in(&env, binder.ty)?));
        let step = u32::try_from(step).unwrap_or(u32::MAX);
        env = env.push(
            ctx.cx().region(),
            Value::var(Lvl(inside.depth.0.saturating_add(step))),
        );
    }
    Ok(out)
}

/// The type of the scrutinee of a `match`, as a term where it stands: the
/// core reads it as it reads any term's, where every binder of the term on
/// the way has its type, and otherwise the hypothesis of a branch states
/// it, `Equal(T, scrutinee, .C(fields))`.
fn scrutinee_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    inside: &Inside<'r>,
    data: &MatchData,
) -> Elab<'r, Option<TermId>> {
    if inside.types.iter().all(Option::is_some) {
        let mut locals = ctx.scope_locals();
        for ty in inside.types.iter().flatten() {
            locals.push_bound(*ty);
        }
        let (cx, levels) = ctx.core_mut();
        if let Ok(ty) = lus_core::check::typing::type_of(cx, levels, &mut locals, data.scrutinee)
            && let Ok(term) = quote(ctx.cx_mut(), inside.depth, &ty, QuoteMode::Folded)
        {
            return Ok(Some(term));
        }
    }
    let Some(eq) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
    else {
        return Ok(None);
    };
    let branches = ctx.cx().store().branches(data.branches).to_vec();
    for branch in branches {
        let fields =
            lus_term::children::branch_fields(ctx.cx().store(), ctx.cx().signature(), &branch)?;
        let Some(first) = ctx
            .cx()
            .store()
            .telescope(branch.hypotheses)
            .and_then(|binders| binders.first().copied())
        else {
            continue;
        };
        let mut here = inside.clone();
        for _ in 0..fields {
            here = here.under(ctx.cx().region(), None);
        }
        let stated = ctx.eval_in(&here.env, first.ty)?;
        let Value::TypeCon(id, sides, ..) = ctx.force(&stated)? else {
            continue;
        };
        let Some(ty) = sides.first().filter(|_| id == eq) else {
            continue;
        };
        if let Ok(term) = quote(ctx.cx_mut(), inside.depth, ty, QuoteMode::Folded) {
            return Ok(Some(term));
        }
    }
    Ok(None)
}

/// `term`, which stands under `depth` binders, with each `match` of `types`
/// on a binding of its scrutinee, `let s: T = e; match s`: the `match` moves
/// under the binding, and its scrutinee is the binding. Inner ones first, so
/// an outer binding moves them with the rest.
fn rebind<'r>(
    cx: &mut lus_core::eval::Cx<'r>,
    term: TermId,
    (types, name): (&BTreeMap<MatchId, TermId>, Name),
    depth: Lvl,
    rec: u32,
) -> Result<TermId, CoreError> {
    if rec >= MAX_READ * MAX_READ {
        return Err(CoreError::TooDeep);
    }
    let node = cx.store().term(term).ok_or(CoreError::BadId)?;
    let origin = cx.store().origin(term).ok_or(CoreError::BadId)?;
    let mapped = lus_core::rebuild::map_children(cx, node, &mut |cx, child| {
        let under = Lvl(depth.0.saturating_add(child.binders));
        rebind(cx, child.term, (types, name), under, rec.saturating_add(1))
    })?;
    let made = match mapped {
        Some(node) => cx.store_mut().add(node, origin),
        None => term,
    };
    let Term::Match(id) = node else {
        return Ok(made);
    };
    let Some(ty) = types.get(&id).copied() else {
        return Ok(made);
    };
    let Some(Term::Match(now)) = cx.store().term(made) else {
        return Err(CoreError::Malformed);
    };
    let scrutinee = cx
        .store()
        .match_data(now)
        .ok_or(CoreError::BadId)?
        .scrutinee;
    let moved = lus_core::weaken::weaken(cx, made, depth, 1)?;
    let Some(Term::Match(moved)) = cx.store().term(moved) else {
        return Err(CoreError::Malformed);
    };
    let data = cx.store().match_data(moved).ok_or(CoreError::BadId)?;
    let binding = cx.store_mut().add(Term::Var(lus_term::ids::Ix(0)), origin);
    // The binding is the checker's, of a scrutinee that is no name.
    let on_binding = cx.store_mut().add_match(MatchData {
        scrutinee: binding,
        ..data
    });
    let body = cx.store_mut().add(Term::Match(on_binding), origin);
    let id = cx.store_mut().add_let(LetData {
        name,
        ty,
        written: Written::None,
        value: scrutinee,
        body,
    });
    Ok(cx.store_mut().add(Term::Let(id), origin))
}

/// Whether a term is a path: a local or a global, and fields of it.
fn is_path<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> bool {
    match ctx.cx().store().term(term) {
        Some(Term::Var(_) | Term::Global(..)) => true,
        Some(Term::Proj(base, ..)) => is_path(ctx, base),
        _ => false,
    }
}

/// The move that answers a request of type `asked` whose address
/// `question` could not decide, where the search under the cases does
/// (`lang.md` 4.6). `question` is `Equal(ty, held, at)`, of the address of a
/// candidate and the address asked. More than eight scrutinees is LUS9006.
pub fn by_case<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    question: &Value<'r>,
    made: (Origin, &str),
) -> Elab<'r, Option<Kind<'r>>> {
    let Value::TypeCon(_, sides, ..) = ctx.force(question)? else {
        return Ok(None);
    };
    let [ty, _, at] = sides.as_ref() else {
        return Ok(None);
    };
    let Some((former, args)) = former_of(ctx, asked)? else {
        return Ok(None);
    };
    let mut place = None;
    for (number, arg) in args.iter().enumerate() {
        if crate::call::converts_as_is(ctx, arg, at)? {
            place = Some(number);
            break;
        }
    }
    let Some(place) = place else {
        return Ok(None);
    };
    // The cases answer the address asked, or the address an equation
    // ties it to, which reduces under them.
    let at = tied_to_bound(ctx, ty, at)?.unwrap_or(*at);
    let wanted = Asked {
        former,
        place,
        at,
        ty: *ty,
        origin: made.0,
    };
    let held = held(ctx, &wanted)?;
    if held.is_empty() || scrutinee(ctx, &wanted, &held)?.is_none() {
        return Ok(None);
    }
    // The search asks goals and makes terms that nothing keeps but the
    // scrutinees it binds.
    let mut count = 0;
    let planned = ctx.probe(|ctx| plan(ctx, &wanted, &held, &mut count, true));
    let node = match planned? {
        Ok(node) => node,
        Err(Stop::TooMany) => return Err(too_many(ctx, made)),
        Err(Stop::Nothing) => return Ok(None),
    };
    // The set, and each leaf by its place in it.
    let mut order = Vec::new();
    let node = renumber(node, &mut order);
    // One token that every case finds as it is would come back as it was.
    if order.len() < 2 && !casts(&node) {
        return Ok(None);
    }
    // A token found by a proof is cast to the address asked, which the
    // binding names: it has to stand where the binding does.
    let at = stable(&wanted.at, 0).then_some(wanted.at);
    if at.is_none() && casts(&node) {
        return Ok(None);
    }
    let Some(first) = held.first() else {
        return Ok(None);
    };
    let Some(ty) = crate::equal_types::argument_type(ctx, &first.ty, place)? else {
        return Ok(None);
    };
    let mut tokens = Vec::with_capacity(order.len());
    let mut tied = Vec::with_capacity(order.len());
    for at in order {
        let Some(one) = held.get(at) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        tokens.push(Token {
            root: one.root,
            steps: one.steps.clone(),
        });
        tied.push(one.tied);
    }
    Ok(Some(Kind::Case {
        plan: std::rc::Rc::new(Plan {
            node,
            tokens,
            tied,
            at,
            place,
            ty,
        }),
    }))
}

impl<'r> Plan<'r> {
    /// Whether the plan binds a scrutinee that is no local: its value
    /// stands on terms made where the request was asked, which the undo of
    /// the statement keeps.
    pub fn stands_on_terms(&self) -> bool {
        let mut on = Vec::new();
        scrutinees(&self.node, &mut on);
        on.iter().any(|one| matches!(one, On::Bound(..)))
    }
}

/// Whether a case found its token by a proof.
fn casts<'r>(node: &Node<'r>) -> bool {
    match node {
        Node::Leaf(leaf) => leaf.cast,
        Node::Split(split) => split.cases.iter().any(|(_, under)| casts(under)),
    }
}

/// Whether a value names nothing but locals, globals, constructors,
/// literals and forms over them: nothing the store holds for the statement
/// that made it, which is undone before the binding is written.
fn stable<'r>(value: &Value<'r>, rec: u32) -> bool {
    if rec >= MAX_READ {
        return false;
    }
    let next = rec.saturating_add(1);
    let all = |values: &[Value<'r>]| values.iter().all(|value| stable(value, next));
    let spine_stable = |spine: &[Elim<'r>]| {
        spine.iter().all(|elim| match elim {
            Elim::App(args) | Elim::Scope(args) => all(args),
            Elim::Proj(..) => true,
            Elim::Match(..) => false,
        })
    };
    match value {
        Value::Rigid(Head::Var(_) | Head::Global(..), spine) => spine_stable(spine),
        Value::Rigid(Head::Form(form), spine) => all(&form.values()) && spine_stable(spine),
        Value::Unfold(lus_core::value::UnfoldHead::Global(..), spine, _) => spine_stable(spine),
        Value::Ctor(_, args, ..) | Value::TypeCon(_, args, ..) => all(args),
        Value::Nat(_) | Value::Integer(..) | Value::Str(_) | Value::Sort(..) => true,
        _ => false,
    }
}

/// The same node with each leaf numbered by its place in the set, which
/// `order` collects in the order the cases first find each token.
fn renumber<'r>(node: Node<'r>, order: &mut Vec<usize>) -> Node<'r> {
    match node {
        Node::Leaf(leaf) => {
            let place = match order.iter().position(|one| *one == leaf.found) {
                Some(place) => place,
                None => {
                    order.push(leaf.found);
                    order.len().saturating_sub(1)
                }
            };
            Node::Leaf(Leaf {
                found: place,
                cast: leaf.cast,
            })
        }
        Node::Split(split) => Node::Split(Split {
            on: split.on,
            cases: split
                .cases
                .into_iter()
                .map(|(ctor, under)| (ctor, renumber(under, order)))
                .collect(),
        }),
    }
}

/// The former of a token type and its arguments.
fn former_of<'r>(
    ctx: &Ctx<'_, 'r>,
    ty: &Value<'r>,
) -> Elab<'r, Option<(GlobalId, Vec<Value<'r>>)>> {
    Ok(match ctx.force(ty)? {
        Value::Rigid(Head::Global(id, ..), spine) => match spine.as_slice() {
            [Elim::App(args)] => Some((id, args.to_vec())),
            _ => None,
        },
        _ => None,
    })
}

/// The tokens in scope of the former asked, whose address is of the type
/// asked.
fn held<'r>(ctx: &mut Ctx<'_, 'r>, asked: &Asked<'r>) -> Elab<'r, Vec<Held<'r>>> {
    let mut out = Vec::new();
    for one in crate::tokens::unspent(ctx)? {
        let Some((former, _)) = former_of(ctx, &one.ty)? else {
            continue;
        };
        if former != asked.former {
            continue;
        }
        let Some(ty) = crate::equal_types::argument_type(ctx, &one.ty, asked.place)? else {
            continue;
        };
        if !crate::call::converts_as_is(ctx, &ty, &asked.ty)? {
            continue;
        }
        let (ty, tied) = match read_tied(ctx, (&one.ty, asked.place), &asked.ty)? {
            Some((read, _)) => (read, true),
            None => (one.ty, false),
        };
        out.push(Held {
            root: one.root,
            steps: one.steps,
            ty,
            tied,
        });
    }
    Ok(out)
}

/// The type of a token whose address stands at `place` among its arguments
/// and is of type `ty`, read at the address an equation ties its own to,
/// and that address: `None` where [`tied_to_bound`] gives none.
fn read_tied<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (token, place): (&Value<'r>, usize),
    ty: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    let Some((former, mut args)) = former_of(ctx, token)? else {
        return Ok(None);
    };
    let Some(slot) = args.get_mut(place) else {
        return Ok(None);
    };
    let Some(tied) = tied_to_bound(ctx, ty, slot)? else {
        return Ok(None);
    };
    *slot = tied;
    Ok(Some((crate::memory::applied(ctx, former, args)?, tied)))
}

/// The address an equation in scope ties `at`, of type `ty`, to, where
/// `at` is stuck on nothing the search splits on and that address is stuck
/// on a scrutinee that is no local. No branch defines such a scrutinee, so
/// the equation would not reduce under the cases: they read `at` as that
/// address, which does (`lang.md` 4.6).
fn tied_to_bound<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    if stuck_on(ctx, at, 0)?.is_some() {
        return Ok(None);
    }
    for other in tied_to(ctx, ty, at)? {
        if let Some(On::Bound(..)) = stuck_on(ctx, &other, 0)? {
            return Ok(Some(other));
        }
    }
    Ok(None)
}

/// The address of a token of the former asked.
fn address<'r>(
    ctx: &Ctx<'_, 'r>,
    asked: &Asked<'r>,
    ty: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    Ok(former_of(ctx, ty)?.and_then(|(_, args)| args.get(asked.place).cloned()))
}

/// What to split on where the search stands: what the address asked is
/// stuck on, then what an address an equation ties it to is stuck on, then
/// the same for the address of each token in scope.
fn scrutinee<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Asked<'r>,
    held: &[Held<'r>],
) -> Elab<'r, Option<On<'r>>> {
    let mut addresses = vec![asked.at];
    for one in held {
        if let Some(at) = address(ctx, asked, &one.ty)? {
            addresses.push(at);
        }
    }
    for at in &addresses {
        if let Some(on) = stuck_on(ctx, at, 0)? {
            return Ok(Some(on));
        }
        for other in tied_to(ctx, &asked.ty, at)? {
            if let Some(on) = stuck_on(ctx, &other, 0)? {
                return Ok(Some(on));
            }
        }
    }
    Ok(None)
}

/// The first scrutinee of a `match` inside a value that the search splits
/// on, the innermost first.
fn stuck_on<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>, rec: u32) -> Elab<'r, Option<On<'r>>> {
    if rec >= MAX_READ {
        return Ok(None);
    }
    let next = rec.saturating_add(1);
    let args: Vec<Value> = match ctx.force(value)? {
        Value::Rigid(head, spine) => {
            for (number, elim) in spine.iter().enumerate() {
                if let Elim::Match(..) = elim {
                    let before = spine.get(..number).unwrap_or_default().to_vec();
                    let scrutinee = Value::Rigid(head, Spine::of(ctx.cx().region(), &before));
                    if let Some(on) = stuck_on(ctx, &scrutinee, next)? {
                        return Ok(Some(on));
                    }
                    if let Some(on) = split_on(ctx, &scrutinee)? {
                        return Ok(Some(on));
                    }
                }
            }
            spine
                .iter()
                .flat_map(|elim| match elim {
                    Elim::App(args) => args.to_vec(),
                    _ => Vec::new(),
                })
                .collect()
        }
        Value::TypeCon(_, args, ..) | Value::Ctor(_, args, ..) => args.to_vec(),
        _ => Vec::new(),
    };
    for arg in &args {
        if let Some(on) = stuck_on(ctx, arg, next)? {
            return Ok(Some(on));
        }
    }
    Ok(None)
}

/// The other side of each equation in scope, at `ty`, the type of the
/// address, whose one side is `at`.
fn tied_to<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>, at: &Value<'r>) -> Elab<'r, Vec<Value<'r>>> {
    let Some(eq) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
    else {
        return Ok(Vec::new());
    };
    let types: Vec<Value> = ctx.locals().iter().map(|local| local.ty).collect();
    let mut out = Vec::new();
    for local in types {
        let Value::TypeCon(id, args, ..) = ctx.force(&local)? else {
            continue;
        };
        let [of, left, right] = args.as_ref() else {
            continue;
        };
        if id != eq || !crate::call::converts_as_is(ctx, of, ty)? {
            continue;
        }
        if crate::call::converts_as_is(ctx, left, at)? {
            out.push(*right);
        } else if crate::call::converts_as_is(ctx, right, at)? {
            out.push(*left);
        }
    }
    Ok(out)
}

/// Finds under each case the token at the address asked, by its place in
/// `held`. `top` is the scope of the request, where no token is proved
/// there.
fn plan<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Asked<'r>,
    held: &[Held<'r>],
    count: &mut usize,
    top: bool,
) -> Elab<'r, Result<Node<'r>, Stop>> {
    if !top {
        let mut same = Vec::new();
        for (number, one) in held.iter().enumerate() {
            if let Some(at) = address(ctx, asked, &one.ty)?
                && crate::call::converts_as_is(ctx, &at, &asked.at)?
            {
                same.push(number);
            }
        }
        let mut cast = false;
        if same.is_empty() {
            cast = true;
            for (number, one) in held.iter().enumerate() {
                let Some(at) = address(ctx, asked, &one.ty)? else {
                    continue;
                };
                if let Same::Proved(_) = same_address(ctx, &asked.at, &at, &asked.ty, asked.origin)?
                {
                    same.push(number);
                }
            }
        }
        match same.as_slice() {
            [found] => {
                return Ok(Ok(Node::Leaf(Leaf {
                    found: *found,
                    cast,
                })));
            }
            [] => {}
            _ => return Ok(Err(Stop::Nothing)),
        }
    }
    let Some(on) = scrutinee(ctx, asked, held)? else {
        return Ok(Err(Stop::Nothing));
    };
    // Each scrutinee is charged to the work of the definition (`lang.md`
    // 4.6); the depth guards the stack of the checker.
    *count = count.saturating_add(1);
    if *count > lus_term::error::MAX_DEPTH as usize
        || ctx.cx().charge(lus_core::eval::SEARCH_STEP).is_err()
    {
        return Ok(Err(Stop::TooMany));
    }
    let split = Split {
        on,
        cases: Vec::new(),
    };
    with_split_local(ctx, &split, &mut |ctx, level| {
        // What the cases read names the binding of a scrutinee that is no
        // local, so that it reduces under each.
        let (asked, held) = match &split.on {
            On::Local(_) => (asked.clone(), held.to_vec()),
            On::Bound(value, _) => {
                let mut read = asked.clone();
                read.at = read_as_binding(ctx, &asked.at, value, level)?.0;
                let mut tokens = Vec::with_capacity(held.len());
                for one in held {
                    let ty = read_as_binding(ctx, &one.ty, value, level)?.0;
                    tokens.push(Held { ty, ..one.clone() });
                }
                (read, tokens)
            }
        };
        let mut cases = Vec::new();
        for ctor in constructors_of(ctx, level)?.1 {
            let under = case_of(
                ctx,
                &split,
                level,
                (ctor, asked.origin),
                &[],
                &mut |ctx, _| plan(ctx, &asked, &held, count, false),
            )?;
            match under {
                None => {}
                Some(CheckerBranch { made: Ok(node), .. }) => cases.push((ctor, node)),
                Some(CheckerBranch {
                    made: Err(stop), ..
                }) => return Ok(Err(stop)),
            }
        }
        Ok(Ok(Node::Split(Split {
            on: split.on.clone(),
            cases,
        })))
    })
}

/// The type the local at `level` is of, and its constructors.
fn constructors_of<'r>(ctx: &mut Ctx<'_, 'r>, level: Lvl) -> Elab<'r, (TypeConId, Vec<CtorId>)> {
    let Some(ty) = ctx.local_at(level).map(|local| local.ty) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Value::TypeCon(type_con, ..) = ctx.force(&ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    match ctx.cx().signature().type_con(type_con) {
        Some(decl) => Ok((type_con, decl.ctors.to_vec())),
        None => Err(ElabError::Core(CoreError::BadId)),
    }
}

/// Runs `body` with the local the split takes apart in scope: the local
/// itself, or the binding with no name of a scrutinee that is no local,
/// which this pushes and drops.
fn with_split_local<'r, T>(
    ctx: &mut Ctx<'_, 'r>,
    split: &Split<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>, Lvl) -> Elab<'r, T>,
) -> Elab<'r, T> {
    match &split.on {
        On::Local(level) => body(ctx, *level),
        On::Bound(_, ty) => {
            let here = ctx.locals_len();
            let name = ctx.no_name();
            let level = ctx.push_bound(None, name, *ty, None);
            let made = body(ctx, level);
            ctx.truncate_locals(here);
            made
        }
    }
}

/// Runs `inside` in the case `ctor` of the split, whose local stands at
/// `level`, with the scrutinees bound with no name around it: `bound`, and
/// the one of this split where it is no local.
fn case_of<'r, T>(
    ctx: &mut Ctx<'_, 'r>,
    split: &Split<'r>,
    level: Lvl,
    (ctor, origin): (CtorId, Origin),
    bound: &[Bound<'r>],
    inside: &mut dyn FnMut(&mut Ctx<'_, 'r>, &[Bound<'r>]) -> Elab<'r, T>,
) -> Elab<'r, Option<CheckerBranch<T>>> {
    let said = match &split.on {
        On::Local(_) => Value::var(level),
        On::Bound(value, _) => *value,
    };
    checker_branch_of(ctx, (level, &said), ctor, origin, &mut |ctx| {
        let mut around = bound.to_vec();
        if let On::Bound(value, ty) = &split.on {
            // Where index unification held, the binding is the constructor
            // and the hypothesis of the branch is the last local.
            let hypothesis = ctx
                .cx()
                .def(level)
                .is_some()
                .then(|| Lvl(ctx.depth().0.saturating_sub(1)));
            around.push(Bound {
                value: *value,
                ty: *ty,
                level,
                hypothesis,
            });
        }
        inside(ctx, &around)
    })
}

/// `value` with the scrutinee `target` read as the local at `to`, which the
/// checker bound it to, and whether it mentions it (`lang.md` 2.6).
fn read_as_binding<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: &Value<'r>,
    target: &Value<'r>,
    to: Lvl,
) -> Elab<'r, (Value<'r>, bool)> {
    Ok(
        match crate::matching::read_as_local(ctx, value, target, to)? {
            Some(read) => (read, true),
            None => (*value, false),
        },
    )
}

/// A type as a case reads it: each scrutinee bound around the case read as
/// its binding, which the case defines.
fn read_in_case<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    bound: &[Bound<'r>],
) -> Elab<'r, Value<'r>> {
    let mut ty = *ty;
    for one in bound {
        ty = read_as_binding(ctx, &ty, &one.value, one.level)?.0;
    }
    Ok(ty)
}

/// A token of type `ty` as a case gives it: cast to its type read with
/// each scrutinee bound around the case as its binding, along the
/// hypothesis of the case, `Equal(s, .C(fields))`. Where index unification
/// stopped, the binding is not defined and stands for the scrutinee, so
/// the type read so is the same and nothing is cast (`lang.md` 2.6).
fn token_in_case<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (mut term, mut ty): (TermId, Value<'r>),
    bound: &[Bound<'r>],
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    for one in bound {
        let (read, changed) = read_as_binding(ctx, &ty, &one.value, one.level)?;
        if !changed {
            continue;
        }
        if let Some(hypothesis) = one.hypothesis {
            let Some(ctor) = ctx.cx().def(one.level).cloned() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let Some(ix) = hypothesis.to_index(ctx.depth()) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let proof = ctx.add(Term::Var(ix), origin);
            let before = ty;
            let family = |ctx: &mut Ctx<'_, 'r>, at: &Value<'r>| -> Elab<'r, Value<'r>> {
                let Value::Rigid(Head::Var(level), _) = at else {
                    return Err(ElabError::Core(CoreError::Malformed));
                };
                Ok(read_as_binding(ctx, &before, &one.value, *level)?.0)
            };
            let (from, to) = (&one.value, &ctor);
            term = crate::equal_types::cast_over(
                ctx,
                origin,
                term,
                &one.ty,
                (from, to),
                &family,
                proof,
            )?
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        }
        ty = read;
    }
    Ok((term, ty))
}

/// Every scrutinee the plan splits on.
fn scrutinees<'r>(node: &Node<'r>, out: &mut Vec<On<'r>>) {
    if let Node::Split(split) = node {
        out.push(split.on.clone());
        for (_, under) in &split.cases {
            scrutinees(under, out);
        }
    }
}

/// The binding in front of the statement that takes the tokens of the
/// plan apart by case, around what `body` makes (`lang.md` 4.6).
pub fn split_by_case<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    plan: &Plan<'r>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    // A scrutinee that came into scope inside what was undone is gone: the
    // binding stands further in.
    let depth = ctx.depth();
    let mut split_on = Vec::new();
    scrutinees(&plan.node, &mut split_on);
    for on in &split_on {
        let gone = match on {
            On::Local(level) => *level >= depth,
            On::Bound(value, _) => scrutinee_term(ctx, value, made.at)?.is_none(),
        };
        if gone {
            return Err(ElabError::Move(Box::new(made.clone())));
        }
    }
    let origin = made.at;
    // Each token as the cases read it, and the address it is read at where
    // an equation ties its own to it. The equation stands where the binding
    // does, or the binding stands further in.
    let mut held = Vec::with_capacity(plan.tokens.len());
    let mut ties = Vec::with_capacity(plan.tokens.len());
    for (token, tied) in plan.tokens.iter().zip(&plan.tied) {
        let (_, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        if !*tied {
            held.push(ty);
            ties.push(None);
            continue;
        }
        let Some((read, at)) = read_tied(ctx, (&ty, plan.place), &plan.ty)? else {
            return Err(ElabError::Move(Box::new(made.clone())));
        };
        held.push(read);
        ties.push(Some(at));
    }
    let outer = *ctx.env();
    let mut types = Vec::with_capacity(held.len());
    for field in 0..held.len() {
        let mut each = |ctx: &mut Ctx<'_, 'r>, leaf: Leaf, bound: &[Bound<'r>]| {
            field_type(ctx, plan, &held, (leaf, field), bound)
        };
        let joined = join(ctx, &plan.node, origin, (&outer, depth), &[], &mut each, 0)?;
        types.push(joined);
    }
    let tuple_ty = tuple_type(ctx, &types, origin)?;
    let tuple_ty = ctx.eval(tuple_ty)?;
    let set = Set {
        tuple: &tuple_ty,
        types: &types,
        ties: &ties,
    };
    let value = binding_term(ctx, &plan.node, origin, (plan, &set), &[])?;
    let loc = ctx.loc(origin);
    for token in &plan.tokens {
        let (path, _, _) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        crate::tokens::used_by_kept(ctx, path, loc, CASE);
    }
    let name = ctx.made_name("case");
    with_tuple(
        ctx,
        (value, tuple_ty),
        name,
        origin,
        expected,
        None,
        &mut |ctx, _| body(ctx),
    )
}

/// The tokens of the set in the order a case gives them: the one it found,
/// then the others in the order of the set.
fn arrangement(found: usize, count: usize) -> Vec<usize> {
    let mut out = vec![found];
    out.extend((0..count).filter(|one| *one != found));
    out
}

/// The type of field `field` of the tuple in the case of `leaf`, with the
/// scrutinees `bound` around it: the token found is at the address asked
/// where a proof put it there.
fn field_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    plan: &Plan<'r>,
    held: &[Value<'r>],
    (leaf, field): (Leaf, usize),
    bound: &[Bound<'r>],
) -> Elab<'r, Value<'r>> {
    let Some(ty) = arrangement(leaf.found, held.len())
        .get(field)
        .and_then(|at| held.get(*at))
        .cloned()
    else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let ty = read_in_case(ctx, &ty, bound)?;
    if field != 0 || !leaf.cast {
        return Ok(ty);
    }
    let (Some(at), Some((former, mut args))) = (&plan.at, former_of(ctx, &ty)?) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let at = read_in_case(ctx, at, bound)?;
    let Some(slot) = args.get_mut(plan.place) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    *slot = at;
    crate::memory::applied(ctx, former, args)
}

/// What a leaf reads: the leaf and the scrutinees bound around it.
type Each<'a, 'r, T> = &'a mut dyn FnMut(&mut Ctx<'_, 'r>, Leaf, &[Bound<'r>]) -> Elab<'r, T>;

/// Runs `each` in the scope of every leaf under `node`, in order, and says
/// whether it held at all of them.
fn every_leaf<'r>(
    ctx: &mut Ctx<'_, 'r>,
    node: &Node<'r>,
    origin: Origin,
    bound: &[Bound<'r>],
    each: Each<'_, 'r, bool>,
) -> Elab<'r, bool> {
    match node {
        Node::Leaf(leaf) => each(ctx, *leaf, bound),
        Node::Split(split) => with_split_local(ctx, split, &mut |ctx, level| {
            for (ctor, under) in &split.cases {
                let held = case_of(
                    ctx,
                    split,
                    level,
                    (*ctor, origin),
                    bound,
                    &mut |ctx, bound| every_leaf(ctx, under, origin, bound, each),
                )?;
                match held {
                    Some(CheckerBranch { made: true, .. }) => {}
                    Some(_) => return Ok(false),
                    None => return Err(ElabError::Core(CoreError::Malformed)),
                }
            }
            Ok(true)
        }),
    }
}

/// What `read` gives in the scope of the first leaf under `node`.
fn first_leaf<'r, T>(
    ctx: &mut Ctx<'_, 'r>,
    node: &Node<'r>,
    origin: Origin,
    bound: &[Bound<'r>],
    read: Each<'_, 'r, T>,
) -> Elab<'r, T> {
    match node {
        Node::Leaf(leaf) => read(ctx, *leaf, bound),
        Node::Split(split) => {
            let Some((ctor, under)) = split.cases.first() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            with_split_local(ctx, split, &mut |ctx, level| match case_of(
                ctx,
                split,
                level,
                (*ctor, origin),
                bound,
                &mut |ctx, bound| first_leaf(ctx, under, origin, bound, read),
            )? {
                Some(branch) => Ok(branch.made),
                None => Err(ElabError::Core(CoreError::Malformed)),
            })
        }
    }
}

/// One value for each leaf under `node`, which `each` gives in the scope of
/// the leaf, joined into one value of the scope `(env, depth)` where `node`
/// stands, with the scrutinees `bound` around it: the value every case
/// gives, the head the cases share with each argument joined, and otherwise
/// a `match` on the scrutinee of `node` over what each case gives.
fn join<'r>(
    ctx: &mut Ctx<'_, 'r>,
    node: &Node<'r>,
    origin: Origin,
    (env, depth): (&Env<'r>, Lvl),
    bound: &[Bound<'r>],
    each: Each<'_, 'r, Value<'r>>,
    rec: u32,
) -> Elab<'r, Value<'r>> {
    // The value as the first case gives it, as it is and then computed,
    // where it stands in the scope of `node`.
    for computed in [true, false] {
        let term = first_leaf(ctx, node, origin, bound, &mut |ctx, found, bound| {
            let mut value = each(ctx, found, bound)?;
            if computed {
                value = ctx.force(&value)?;
            }
            Ok(quote(ctx.cx_mut(), depth, &value, QuoteMode::Folded).ok())
        })?;
        let Some(term) = term else {
            continue;
        };
        let value = ctx.eval_in(env, term)?;
        let every = every_leaf(ctx, node, origin, bound, &mut |ctx, found, bound| {
            let own = each(ctx, found, bound)?;
            crate::call::converts_as_is(ctx, &value, &own)
        })?;
        if every {
            return Ok(value);
        }
    }
    let Node::Split(split) = node else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    // The head every case shares, with its arguments joined.
    if rec < MAX_READ {
        let first = first_leaf(ctx, node, origin, bound, &mut |ctx, found, bound| {
            let value = each(ctx, found, bound)?;
            Ok(shape_of(&ctx.force(&value)?))
        })?;
        if let Some(shape) = first {
            let every = every_leaf(ctx, node, origin, bound, &mut |ctx, found, bound| {
                let value = each(ctx, found, bound)?;
                Ok(shape_of(&ctx.force(&value)?).as_ref() == Some(&shape))
            })?;
            if every {
                let mut args = Vec::with_capacity(shape.arity);
                for number in 0..shape.arity {
                    let mut arg = |ctx: &mut Ctx<'_, 'r>, found: Leaf, bound: &[Bound<'r>]| {
                        let value = each(ctx, found, bound)?;
                        arguments(&ctx.force(&value)?)
                            .and_then(|args| args.get(number).cloned())
                            .ok_or(ElabError::Core(CoreError::Malformed))
                    };
                    let next = rec.saturating_add(1);
                    args.push(join(
                        ctx,
                        node,
                        origin,
                        (env, depth),
                        bound,
                        &mut arg,
                        next,
                    )?);
                }
                return Ok(shape.with(ctx.cx(), args));
            }
        }
    }
    let term = case_match(ctx, split, origin, bound, None, &mut |ctx, under, bound| {
        let env = *ctx.env();
        let depth = ctx.depth();
        let value = join(ctx, under, origin, (&env, depth), bound, each, rec)?;
        let ty = crate::memory::type_of_value(ctx, &value)
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        Ok((ctx.quote(&value)?, ty))
    })?;
    ctx.eval_in(env, term)
}

/// The head of a value a join goes inside.
#[derive(Clone, PartialEq, Eq)]
struct Shape {
    head: ShapeHead,
    arity: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ShapeHead {
    TypeCon(TypeConId),
    Ctor(CtorId),
    Global(GlobalId),
}

impl Shape {
    /// The value of a new mention of this head over `arguments` (`lang.md`
    /// 1.4).
    fn with<'r>(&self, cx: &lus_core::eval::Cx<'r>, args: Vec<Value<'r>>) -> Value<'r> {
        let region = cx.region();
        match self.head {
            ShapeHead::TypeCon(id) => lus_core::make::type_con_value(cx, id, region.run(args)),
            ShapeHead::Ctor(id) => lus_core::make::ctor_value(cx, id, region.run(args)),
            ShapeHead::Global(id) => Value::Rigid(
                Head::Global(
                    id,
                    lus_core::make::levels(cx, lus_core::make::Owner::Global(id)),
                ),
                Spine::one(Elim::App(region.run(args))),
            ),
        }
    }
}

/// The head of a value a join goes inside: a type former, a constructor, or
/// a declared global applied once, which nothing unfolds.
fn shape_of<'r>(value: &Value<'r>) -> Option<Shape> {
    let (head, arity) = match value {
        Value::TypeCon(id, args, ..) => (ShapeHead::TypeCon(*id), args.len()),
        Value::Ctor(id, args, ..) => (ShapeHead::Ctor(*id), args.len()),
        Value::Rigid(Head::Global(id, ..), spine) => match spine.as_slice() {
            [Elim::App(args)] => (ShapeHead::Global(*id), args.len()),
            _ => return None,
        },
        _ => return None,
    };
    Some(Shape { head, arity })
}

/// The arguments under the head of a value.
fn arguments<'r>(value: &Value<'r>) -> Option<Vec<Value<'r>>> {
    match value {
        Value::TypeCon(_, args, ..) | Value::Ctor(_, args, ..) => Some(args.to_vec()),
        Value::Rigid(Head::Global(..), spine) => match spine.as_slice() {
            [Elim::App(args)] => Some(args.to_vec()),
            _ => None,
        },
        _ => None,
    }
}

/// What makes the body of each branch of a `match` the checker writes, with
/// its type, under the scrutinees bound around the branch.
type Branch<'a, 'r> =
    &'a mut dyn FnMut(&mut Ctx<'_, 'r>, &Node<'r>, &[Bound<'r>]) -> Elab<'r, (TermId, Value<'r>)>;

/// What gives the motive of a `match` the checker writes, where the
/// `match` stands, under the scrutinees bound around it.
type Motive<'a, 'r> = &'a mut dyn FnMut(&mut Ctx<'_, 'r>, &[Bound<'r>]) -> Elab<'r, Value<'r>>;

/// The `match` on the scrutinee of `split`, in the scope where it stands
/// with the scrutinees `bound` around it, with what `branch` makes in each
/// case and its type. The motive is what `motive` gives where it is given,
/// and otherwise the type the first case gives, which mentions nothing of
/// the case. A scrutinee that is no local is bound with no name around
/// the `match`, which is on that binding (`lang.md` 2.6).
fn case_match<'r>(
    ctx: &mut Ctx<'_, 'r>,
    split: &Split<'r>,
    origin: Origin,
    bound: &[Bound<'r>],
    mut motive: Option<Motive<'_, 'r>>,
    branch: Branch<'_, 'r>,
) -> Elab<'r, TermId> {
    let made = with_split_local(ctx, split, &mut |ctx, level| {
        let depth = ctx.depth();
        let Some(ix) = level.to_index(depth) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let scrutinee = ctx.add(Term::Var(ix), origin);
        let (type_con, _) = constructors_of(ctx, level)?;
        // The motive reads the binding of a scrutinee that is no local,
        // which each branch defines as its constructor.
        let mut at_match = bound.to_vec();
        if let On::Bound(value, ty) = &split.on {
            at_match.push(Bound {
                value: *value,
                ty: *ty,
                level,
                hypothesis: None,
            });
        }
        let mut motive = match motive.as_mut() {
            Some(motive) => Some(motive(ctx, &at_match)?),
            None => None,
        };
        let mut branches = Vec::with_capacity(split.cases.len());
        for (ctor, under) in &split.cases {
            let Some(made) = case_of(
                ctx,
                split,
                level,
                (*ctor, origin),
                bound,
                &mut |ctx, bound| branch(ctx, under, bound),
            )?
            else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let CheckerBranch {
                names,
                hypotheses,
                trace,
                made: (body, ty),
            } = made;
            if motive.is_none() {
                motive = Some(ty);
            }
            let names = ctx.cx_mut().store_mut().add_names(&names);
            let hypotheses: Vec<Binder> = hypotheses;
            let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
            let trace = ctx.cx_mut().store_mut().add_steps(&trace);
            branches.push(BranchData {
                trace,
                ctor: Some(*ctor),
                names,
                hypotheses,
                body,
            });
        }
        let Some(motive) = motive else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        // The motive stands under one binder, the scrutinee, and says nothing
        // of it: the branch defines the local the `match` is on.
        let under = Lvl(depth.0.saturating_add(1));
        let motive = quote(ctx.cx_mut(), under, &motive, QuoteMode::Folded)
            .map_err(|_| ElabError::Core(CoreError::Malformed))?;
        let branches = ctx.cx_mut().store_mut().add_branches(&branches);
        let motive_name = ctx.no_name();
        // A proof is taken apart by the type it is of (`lang.md` 1.5).
        let of = match ctx.local_at(level).map(|local| local.ty) {
            Some(ty) if ctx.is_claim(&ty) => Some(ctx.quote(&ty)?),
            _ => None,
        };
        let scrutinee_ty = ctx
            .local_at(level)
            .map(|local| local.ty)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let taken: Vec<CtorId> = split.cases.iter().map(|(ctor, _)| *ctor).collect();
        let omitted = crate::matching::omitted_beside(ctx, &scrutinee_ty, &taken, origin)?;
        let id = ctx.cx_mut().store_mut().add_match(MatchData {
            omitted,
            scrutinee,
            type_con: Some(type_con),
            motive_name,
            motive,
            branches,
            default: None,
            place: None,
            of,
            respects: None,
        });
        Ok(ctx.add(Term::Match(id), origin))
    })?;
    let On::Bound(value, ty) = &split.on else {
        return Ok(made);
    };
    let ty = ctx.quote(ty)?;
    let Some(value) = scrutinee_term(ctx, value, origin)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let name = ctx.no_name();
    let id = ctx.cx_mut().store_mut().add_let(LetData {
        name,
        ty,
        written: Written::None,
        value,
        body: made,
    });
    Ok(ctx.add(Term::Let(id), origin))
}

/// `(found: T0, rest: T1, ...)`, the tuple type of the binding, from the
/// type of each field, which mentions no field before it.
fn tuple_type<'r>(ctx: &mut Ctx<'_, 'r>, types: &[Value<'r>], origin: Origin) -> Elab<'r, TermId> {
    let depth = ctx.depth();
    let mut binders = Vec::with_capacity(types.len());
    for (number, ty) in types.iter().enumerate() {
        let under = Lvl(depth
            .0
            .saturating_add(u32::try_from(number).unwrap_or(u32::MAX)));
        let term = quote(ctx.cx_mut(), under, ty, QuoteMode::Folded)?;
        let name = ctx.made_name(match number {
            0 => "found",
            _ => "rest",
        });
        binders.push(Binder::new(name, term, Written::Tracked, false));
    }
    let telescope = ctx.cx_mut().store_mut().add_telescope(&binders);
    Ok(ctx.add(Term::TupleTy(telescope, None), origin))
}

/// The tokens of the set as the binding gives them, where it stands.
struct Set<'a, 'r> {
    /// The tuple type of the binding.
    tuple: &'a Value<'r>,
    /// The type of each field of the tuple.
    types: &'a [Value<'r>],
    /// For each token of the set, the address an equation ties its own to,
    /// where the cases read it there.
    ties: &'a [Option<Value<'r>>],
}

/// The tuple type of the binding as a case reads it, with the scrutinees
/// `bound` around it read as their bindings.
fn tuple_in_case<'r>(
    ctx: &mut Ctx<'_, 'r>,
    set: &Set<'_, 'r>,
    bound: &[Bound<'r>],
    origin: Origin,
) -> Elab<'r, Value<'r>> {
    if bound.is_empty() {
        return Ok(*set.tuple);
    }
    let mut read = Vec::with_capacity(set.types.len());
    for ty in set.types {
        read.push(read_in_case(ctx, ty, bound)?);
    }
    let term = tuple_type(ctx, &read, origin)?;
    ctx.eval(term)
}

/// The value of the binding: a `match` on each scrutinee, with the tuple of
/// the set in the order each case gives it, the token found first. A token
/// is cast to the address its own is tied to where the cases read it there,
/// and the token found to the address asked where a proof put it there.
fn binding_term<'r>(
    ctx: &mut Ctx<'_, 'r>,
    node: &Node<'r>,
    origin: Origin,
    (plan, set): (&Plan<'r>, &Set<'_, 'r>),
    bound: &[Bound<'r>],
) -> Elab<'r, TermId> {
    let leaf = match node {
        Node::Leaf(leaf) => *leaf,
        Node::Split(split) => {
            let mut motive =
                |ctx: &mut Ctx<'_, 'r>, bound: &[Bound<'r>]| tuple_in_case(ctx, set, bound, origin);
            return case_match(
                ctx,
                split,
                origin,
                bound,
                Some(&mut motive),
                &mut |ctx, under, bound| {
                    let term = binding_term(ctx, under, origin, (plan, set), bound)?;
                    Ok((term, tuple_in_case(ctx, set, bound, origin)?))
                },
            );
        }
    };
    let mut fields = Vec::with_capacity(plan.tokens.len());
    for (field, at) in arrangement(leaf.found, plan.tokens.len())
        .into_iter()
        .enumerate()
    {
        let Some(token) = plan.tokens.get(at) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let (term, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        let (term, ty) = match set.ties.get(at).cloned().flatten() {
            Some(tied) => cast_to(ctx, plan, (term, &ty), &tied, origin)?,
            None => (term, ty),
        };
        let (mut term, ty) = token_in_case(ctx, (term, ty), bound, origin)?;
        if field == 0 && leaf.cast {
            let Some(at) = &plan.at else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let at = read_in_case(ctx, at, bound)?;
            term = cast_to(ctx, plan, (term, &ty), &at, origin)?.0;
        }
        fields.push(term);
    }
    let ty = tuple_in_case(ctx, set, bound, origin)?;
    let ty = ctx.quote(&ty)?;
    let range = ctx.cx_mut().store_mut().add_terms(&fields);
    Ok(ctx.add(Term::Tuple(ty, range), origin))
}

/// A token of type `ty` cast to the address `to` along the proof that 3.2
/// gives where the checker stands, with its type there.
fn cast_to<'r>(
    ctx: &mut Ctx<'_, 'r>,
    plan: &Plan<'r>,
    (term, ty): (TermId, &Value<'r>),
    to: &Value<'r>,
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Some(address) = former_of(ctx, ty)?.and_then(|(_, args)| args.get(plan.place).cloned())
    else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Same::Proved(proof) = same_address(ctx, to, &address, &plan.ty, origin)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    crate::equal_types::cast_along(ctx, origin, term, ty, (plan.place, to), proof)?
        .ok_or(ElabError::Core(CoreError::Malformed))
}

/// LUS9006: a request whose address is stuck on more scrutinees than the
/// checker splits on (`lang.md` 4.6).
fn too_many<'r>(ctx: &mut Ctx<'_, 'r>, (at, binder): (Origin, &str)) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::TERM_TOO_DEEP,
            ctx.loc(at),
            format!(
                "`{binder}` is at an address stuck on so many scrutinees that splitting on them \
                 spent the work the checker gives a definition: write a `match` on one of them \
                 around the statement"
            ),
        )
        .with_data("binder", Data::str(binder)),
    )
}
