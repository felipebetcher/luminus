//! What the checker knows of the tokens it holds (`lang.md` 4.6).
//!
//! Each fact is the result of a `tracked function` that `memory.lus`
//! declares. The checker states it by writing the call in front of a
//! statement, as it writes a move: the call takes the token and gives it
//! back with the fact, and both are in scope for what follows. So nothing is
//! assumed here that the library does not declare, the call is counted as
//! any call is, and a token that was used gives no fact.
//!
//! A fact is stated once for what it speaks of, where it is in scope: the
//! token that a write or a move gives back at the same address says nothing
//! new of where it is placed.

use lus_core::arith::translate::translate;
use lus_core::class::Class4;
use lus_core::ids::Mark;
use lus_core::ids::{GlobalId, LocalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::library::Known;
use lus_core::nat::BigUint;
use lus_core::signature::Builtins;
use lus_core::term::Term;
use lus_core::value::{Head, Value};
use lus_decide::omega::{Decision, decide};
use lus_diag::codes;
use lus_diag::diagnostic::Diagnostic;

use crate::call::{Entry, apply_named, converts_as_is};
use crate::ctx::{Ctx, LocalKind};
use crate::error::{Elab, ElabError};
use crate::holes::Asked;
use crate::hypotheses::{Anonymous, Spoken};
use crate::memory::{Rest, applied, arguments_of, with_tuple};
use crate::tokens::{at_path, path_text, settle_statement, unspent_of, used_by, used_by_kept};

/// Which declared function states a fact.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact {
    /// `placed`: where the cell of an access is.
    Placed,
    /// `bounded`: the part of an access is at most 1.
    Bounded,
    /// `below_frozen`: an access to a frozen cell is below 1 and holds what
    /// the `Frozen` says.
    BelowFrozen,
}

impl Fact {
    /// The name of the function, as a message names what took a token.
    fn name(self) -> &'static str {
        let known = match self {
            Fact::Placed => Known::MemoryPlaced,
            Fact::Bounded => Known::MemoryBounded,
            Fact::BelowFrozen => Known::MemoryBelowFrozen,
        };
        known.name()
    }

    /// What each fact of the result speaks of, after the token.
    fn spoken(self) -> &'static [Spoken] {
        match self {
            Fact::Placed => &[Spoken::Layout, Spoken::Layout, Spoken::Layout],
            Fact::Bounded => &[Spoken::Part],
            Fact::BelowFrozen => &[Spoken::Part, Spoken::Value],
        }
    }
}

/// The facts in scope. The functions of `memory.lus` that state them are
/// read from the builtins.
#[derive(Clone, Default)]
pub struct Declared<'r> {
    /// The facts stated so far. One whose local is gone is dropped where
    /// the list is read.
    stated: Vec<Stated<'r>>,
    /// The tokens a fact was not stated of, since the cell is not known to
    /// have a size there: the question is not asked of one twice.
    declined: Vec<(u64, GlobalId)>,
    /// Whether the next tuple that is taken apart states nothing: it is
    /// what a call that states a fact gives, or what `thaw` gives.
    quiet: bool,
    /// The pairs of tokens a fact was not stated of, since what it asks is
    /// not decided: the body they stand in, the function and what the fact
    /// speaks of. A statement that is elaborated again brings its tokens
    /// into scope as new locals, so a pair is known by what it speaks of.
    declined_pairs: Vec<(Option<u64>, GlobalId, Vec<Value<'r>>)>,
}

impl Declared<'_> {
    /// What was declared, over another region: a fact stated of a local is
    /// left behind with the local, and so is a pair that was declined,
    /// which is known by its values; what was declined of a token stays.
    ///
    /// # Cost
    ///
    /// Constant: each part is moved or started empty.
    ///
    /// # Called by
    ///
    /// `crate::ctx::Ctx::rebrand`.
    pub(crate) fn rebrand<'q>(self) -> Declared<'q> {
        Declared {
            stated: Vec::new(),
            declined: self.declined,
            quiet: self.quiet,
            declined_pairs: Vec::new(),
        }
    }
}

/// One fact that was stated: the token its call gave back, which is in
/// scope exactly where the fact is, and what the fact speaks of.
#[derive(Clone)]
struct Stated<'r> {
    /// The token.
    level: LocalId,
    /// Which local of the run it is.
    pushed: u64,
    /// The function that was called.
    function: GlobalId,
    /// The arguments the fact depends on.
    of: Vec<Value<'r>>,
}

impl<'r> Declared<'r> {
    /// The names that a stated fact speaks of (`lang.md` 4.6): the number of
    /// an address and the size and the alignment of a type, or a part. A
    /// goal and a scope that mention none of them share no unknown with
    /// such a fact, so it decides nothing there (`lang.md` 3.1).
    pub fn spoken_of(cx: &lus_core::eval::Cx<'r>, spoken: Spoken) -> Vec<GlobalId> {
        let builtins = cx.signature().builtins();
        let names = match spoken {
            Spoken::Layout => vec![
                builtins.global(Known::MemoryAddress),
                builtins.global(Known::MemoryAligned),
                builtins.global(Known::MemorySize),
                builtins.global(Known::MemoryAlign),
            ],
            Spoken::Part => vec![
                builtins.global(Known::MemoryPartLe),
                builtins.global(Known::MemoryPartLt),
                builtins.global(Known::MemoryPartSum),
                builtins.global(Known::MemoryPartHalf),
                builtins.global(Known::MemoryPartOf),
            ],
            Spoken::Value => Vec::new(),
        };
        names.into_iter().flatten().collect()
    }

    /// The types that a stated fact speaks of: `Part`, for a fact over parts.
    pub fn types_spoken_of(cx: &lus_core::eval::Cx<'r>, spoken: Spoken) -> Vec<TypeConId> {
        match spoken {
            Spoken::Part => cx
                .signature()
                .builtins()
                .type_con(Known::MemoryPart)
                .into_iter()
                .collect(),
            Spoken::Layout | Spoken::Value => Vec::new(),
        }
    }

    /// Whether the library declares none of the functions.
    fn none(cx: &lus_core::eval::Cx<'r>) -> bool {
        let builtins = cx.signature().builtins();
        builtins.global(Known::MemoryPlaced).is_none()
            && builtins.global(Known::MemoryBounded).is_none()
            && builtins.global(Known::MemoryBelowFrozen).is_none()
    }
}

/// An access in scope that a fact is not stated of yet.
struct Pending<'r> {
    /// The fact, and the function that states it.
    fact: Fact,
    function: GlobalId,
    /// The local its path starts at.
    root: LocalId,
    /// The fields of the path, from the local inwards.
    steps: Vec<(u32, Name)>,
    /// What the fact speaks of.
    of: Vec<Value<'r>>,
    /// The entries of the call beside the access: the proof that the cell
    /// has a size, and the `Frozen`.
    entries: Vec<(&'static str, TermId, Value<'r>)>,
}

/// What `body` makes, with every fact of the tokens in scope that is not
/// stated yet written in front of it (`lang.md` 4.6). `origin` is where the
/// calls stand and `expected` the type of what `body` makes.
pub fn stated<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    stated_but(
        ctx,
        origin,
        expected,
        &mut Vec::new(),
        &mut |ctx, _| body(ctx),
        &mut Vec::new(),
    )
}

/// The same right after a binding the checker wrote, whose fields are the
/// locals `fields`. A call that states a fact takes a token and gives it
/// back as a new local, so `body` is given the fields as they stand after
/// the calls.
pub fn stated_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    expected: &Value<'r>,
    fields: &[LocalId],
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>, &[LocalId]) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let mut fields = fields.to_vec();
    stated_but(ctx, origin, expected, &mut fields, body, &mut Vec::new())
}

/// Says that the next tuple taken apart states nothing, and
/// [`take_quiet`] reads it once.
pub fn quiet<'r>(ctx: &mut Ctx<'_, 'r>) {
    ctx.token_facts_mut().quiet = true;
}

/// Whether the tuple that is taken apart here states nothing.
pub fn take_quiet<'r>(ctx: &mut Ctx<'_, 'r>) -> bool {
    std::mem::take(&mut ctx.token_facts_mut().quiet)
}

fn stated_but<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    expected: &Value<'r>,
    follow: &mut Vec<LocalId>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>, &[LocalId]) -> Elab<'r, TermId>,
    left: &mut Vec<(LocalId, Vec<u32>)>,
) -> Elab<'r, TermId> {
    if Declared::none(ctx.cx()) {
        return body(ctx, follow);
    }
    // A request of the statement before that still waits is answered by a
    // token as it stands: nothing is taken from under it.
    if !ctx.waiting_requests().is_empty() || !crate::tokens::holds_any(ctx) {
        return body(ctx, follow);
    }
    let Some(pending) = pending(ctx, origin, left)? else {
        return body(ctx, follow);
    };
    let fields: Vec<u32> = pending.steps.iter().map(|(number, _)| *number).collect();
    let callee = pending.fact.name();
    // The call is written as a call of the source is. One that cannot be
    // written is undone, and the token keeps no fact.
    let called = ctx.attempt(|ctx| {
        let (path, _, ty) = at_path(ctx, pending.root, &pending.steps, origin)?;
        let floor = ctx.request_floor();
        let mut entries: Vec<(&str, Entry)> = pending
            .entries
            .iter()
            .map(|(name, term, ty)| (*name, Entry::Term(*term, *ty)))
            .collect();
        entries.push(("access", Entry::Term(path, ty)));
        let called = apply_named(ctx, pending.function, &entries, origin, callee)?;
        settle_statement(ctx, floor)?;
        let loc = ctx.loc(origin);
        match crate::memory::gives_back_global(ctx, pending.function) {
            true => used_by(ctx, path, loc, callee),
            false => crate::tokens::used_by_kept(ctx, path, loc, callee),
        }
        Ok::<_, ElabError>(called)
    });
    let called = match called {
        Ok(called) => called,
        Err(_) => {
            left.push((pending.root, fields));
            return stated_but(ctx, origin, expected, follow, body, left);
        }
    };
    // The token is given back under the name it had: a message writes it as
    // before, and so does the source where it names it.
    let place = path_text(ctx, pending.root, &pending.steps);
    let named = match pending.steps.is_empty() {
        true => ctx.local_of(pending.root).and_then(|local| local.sym),
        false => None,
    };
    let name = ctx.made_name(&format!("{callee}({place})"));
    let labels = vec![place];
    // The token given back is the one that was taken, so a count of it
    // that does not match stands where that one came from: the binder of a
    // parameter (`lang.md` 1.1).
    let taken_apart_at = ctx
        .local_of(pending.root)
        .and_then(|local| local.written_at)
        .unwrap_or(origin);
    quiet(ctx);
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        taken_apart_at,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let Some(token) = levels.first().copied() else {
                return body(ctx, follow);
            };
            if pending.steps.is_empty() {
                for held in follow.iter_mut().filter(|held| **held == pending.root) {
                    *held = token;
                }
            }
            let pushed = ctx.local_of(token).map(|local| local.pushed());
            if let Some(pushed) = pushed {
                ctx.token_facts_mut().stated.push(Stated {
                    level: token,
                    pushed,
                    function: pending.function,
                    of: pending.of.clone(),
                });
            }
            // A fact is listed by the call that gives it, and is read
            // where the hole speaks of what it speaks of.
            for (fact, spoken) in levels.iter().skip(1).zip(pending.fact.spoken()) {
                ctx.set_anonymous_at(*fact, Anonymous::Token(*spoken));
            }
            // The tuple stands right before its fields.
            if let Some(tuple) = local_before(ctx, token)
                && ctx.local_of(tuple).is_some_and(|local| local.name == name)
            {
                ctx.set_anonymous_at(tuple, Anonymous::Token(Spoken::Value));
            }
            if let Some(sym) = named {
                ctx.reached_by(token, sym);
            }
            stated_but(ctx, origin, expected, follow, body, left)
        },
    )
}

/// The first access in scope that a fact is not stated of: one that nothing
/// used, that the source cannot name by a path, and of which the fact is
/// not in scope.
/// Whether the token at `steps` from `root` stands inside a value held in
/// the program: the root or a field on its path, before the token, whose
/// type is a `type` of class `1` or `*`. A tuple is no such value: what a
/// call gives as a tuple is taken apart, and a token in it is in scope by
/// itself (`lang.md` 2.10, 4.6), as the access `alloca` gives is.
///
/// Cost: one [`crate::tokens::at_path`] and one class for each step.
/// Invariants: none.
/// Mirrors: none.
/// Called by: [`pending`].
fn inside_a_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    root: LocalId,
    steps: &[(u32, Name)],
    origin: Origin,
) -> Elab<'r, bool> {
    for end in 0..steps.len() {
        let Some(prefix) = steps.get(..end) else {
            break;
        };
        let (_, _, ty) = crate::tokens::at_path(ctx, root, prefix, origin)?;
        if matches!(ctx.force(&ty)?, Value::TypeCon(..))
            && matches!(
                crate::roles::class_here(ctx, &ty)?,
                Class4::One | Class4::Many
            )
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn pending<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    left: &[(LocalId, Vec<u32>)],
) -> Elab<'r, Option<Pending<'r>>> {
    let Some(access) = ctx.cx().signature().builtins().global(Known::MemoryAccess) else {
        return Ok(None);
    };
    // A branch of a `match` and the body of a loop leave the tokens around
    // them as they found them (`lang.md` 2.6 and 2.14): a fact of one is
    // stated outside.
    let own = ctx.exit_frames().last().map(|frame| frame.mark());
    // What a read through a `Frozen` gave is frozen again as it is: an
    // access of the part `thaw` gave.
    let thawed: Vec<LocalId> = crate::memory::thawed(ctx)
        .iter()
        .map(|one| one.part)
        .collect();
    // A name of an `as` is its constructor over the fields, and a use of the
    // name is a use of each (`lang.md` 2.6): the call would take a field
    // from under the name.
    let mut held = Vec::new();
    for local in ctx.locals() {
        if let (Some(_), LocalKind::Defined(value)) = (local.sym, &local.kind) {
            fields_of(value, &mut held, 0);
        }
    }
    // The `Frozen` facts in scope, read once where an access asks.
    let mut frozen: Option<Vec<FrozenFact>> = None;
    // A token of another former is no access ([`arguments_of`] reads none
    // off it).
    for token in unspent_of(ctx, access)? {
        let outside = own.is_some_and(|own| {
            ctx.local_of(token.root)
                .is_some_and(|local| own.keeps(local))
        });
        if outside || held.contains(&token.root) {
            continue;
        }
        let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
            continue;
        };
        let [cell, at, content, part] = args.as_slice() else {
            continue;
        };
        let part_forced = ctx.force(part)?;
        if let Value::Rigid(Head::Free(part), _) = &part_forced
            && thawed.contains(part)
        {
            continue;
        }
        let fields: Vec<u32> = token.steps.iter().map(|(number, _)| *number).collect();
        if left
            .iter()
            .any(|(root, steps)| *root == token.root && *steps == fields)
        {
            continue;
        }
        // A field of a value the source names is used by its path there:
        // the call would take it from under that path.
        let Some(local) = ctx.local_of(token.root) else {
            continue;
        };
        if local.sym.is_some() && !token.steps.is_empty() {
            continue;
        }
        // A token inside a value held in the program, as the value a read of
        // a cell gave, goes where that value goes: the call would take it
        // from under the value, which is then used whole (`lang.md` 2.10).
        if inside_a_value(ctx, token.root, &token.steps, origin)? {
            continue;
        }
        let Some(local) = ctx.local_of(token.root) else {
            continue;
        };
        let pushed = local.pushed();
        let builtins = ctx.cx().signature().builtins();
        let declared = (
            builtins.global(Known::MemoryPlaced),
            builtins.global(Known::MemoryBounded),
            builtins.global(Known::MemoryBelowFrozen),
        );
        for fact in [Fact::Placed, Fact::Bounded, Fact::BelowFrozen] {
            let Some(function) = (match fact {
                Fact::Placed => declared.0,
                Fact::Bounded => declared.1,
                Fact::BelowFrozen => declared.2,
            }) else {
                continue;
            };
            let (of, frozen) = match fact {
                // A fact of `placed` speaks of the size and the alignment of
                // the type: the numbers they compute to, or atoms.
                Fact::Placed => (vec![*cell, *at], None),
                Fact::Bounded => {
                    // The whole access says nothing: 1 is at most 1.
                    if is_one(ctx.cx(), &part_forced) {
                        continue;
                    }
                    (vec![*part], None)
                }
                Fact::BelowFrozen => {
                    if frozen.is_none() {
                        frozen = Some(frozen_in_scope(ctx)?);
                    }
                    let known = frozen.as_deref().unwrap_or_default();
                    let Some(frozen) = frozen_at(ctx, known, at, origin)? else {
                        continue;
                    };
                    (vec![*at, *part, *content], Some(frozen))
                }
            };
            if ctx.token_facts().declined.contains(&(pushed, function))
                || in_scope(ctx, function, &of)?
            {
                continue;
            }
            let mut entries = Vec::new();
            if fact != Fact::Placed {
                // The fact is of a cell that is not empty, and is stated
                // only where 3.1 decides that it is.
                let Some(sized) = sized(ctx, cell, origin)? else {
                    ctx.token_facts_mut().declined.push((pushed, function));
                    continue;
                };
                entries.push(("sized", sized.0, sized.1));
            }
            if let Some((term, ty)) = frozen {
                entries.push(("frozen", term, ty));
            }
            return Ok(Some(Pending {
                fact,
                function,
                root: token.root,
                steps: token.steps,
                of,
                entries,
            }));
        }
    }
    Ok(None)
}

/// The variables that a value built by a constructor or as a tuple holds as
/// its fields, at any depth. A value that is a path holds none: it is
/// another name of what it names.
fn fields_of<'r>(value: &Value<'r>, into: &mut Vec<LocalId>, rec: u32) {
    if rec >= crate::path::MAX_PATH {
        return;
    }
    let fields = match value {
        Value::Ctor(_, fields) | Value::Tuple(_, fields) => fields,
        _ => return,
    };
    for field in fields.iter() {
        match field {
            Value::Rigid(Head::Free(local), _) => into.push(*local),
            other => fields_of(other, into, rec.saturating_add(1)),
        }
    }
}

/// Whether a part is the literal `1`, `.Whole(0)`.
fn is_one<'r>(cx: &lus_core::eval::Cx<'r>, part: &Value<'r>) -> bool {
    let whole = cx.signature().builtins().ctor(Known::MemoryPartCtorWhole);
    match part {
        Value::Ctor(id, fields) if Some(*id) == whole => {
            matches!(fields.as_ref(), [Value::Nat(n)] if **n == BigUint::from(0u32))
        }
        _ => false,
    }
}

/// The proof that a cell of this type has a size, `Lt(0, size(T))`, and
/// that type, where 3.1 decides it from the scope.
fn sized<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(lt), Some(size)) = (
        builtins.global(Known::PreludeLt),
        builtins.global(Known::MemorySize),
    ) else {
        return Ok(None);
    };
    let of_cell = applied(ctx, size, vec![*cell])?;
    let goal = applied(
        ctx,
        lt,
        vec![Value::Nat(ctx.cx().region().nat(0u8.into())), of_cell],
    )?;
    Ok(match ctx.ask_quietly(&goal, origin)? {
        Asked::Proved(proof) => Some((proof, goal)),
        Asked::Refuted(_) | Asked::Waits(_) => None,
    })
}

/// A `Frozen` in scope: where it stands, its type and the address it is of.
struct FrozenFact<'r> {
    root: LocalId,
    steps: Vec<(u32, Name)>,
    ty: Value<'r>,
    at: Value<'r>,
}

/// Every `Frozen` in scope: an erased variable, or a field of a record in
/// scope at any depth, as the search reads them (`lang.md` 4.6).
fn frozen_in_scope<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Vec<FrozenFact<'r>>> {
    let Some(frozen) = ctx.cx().signature().builtins().global(Known::MemoryFrozen) else {
        return Ok(Vec::new());
    };
    let mut found = Vec::new();
    for value in crate::tokens::every_value(ctx, frozen)? {
        let Some(args) = arguments_of(ctx, &value.ty, frozen, 3)? else {
            continue;
        };
        let Some(at) = args.get(1).cloned() else {
            continue;
        };
        found.push(FrozenFact {
            root: value.root,
            steps: value.steps,
            ty: value.ty,
            at,
        });
    }
    // The innermost one first.
    found.reverse();
    Ok(found)
}

/// The `Frozen` of the cell at an address, when one is in scope: the path
/// to it as a term, and its type.
fn frozen_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    known: &[FrozenFact<'r>],
    at: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    for one in known {
        if !converts_as_is(ctx, &one.at, at)? {
            continue;
        }
        let (term, _, _) = at_path(ctx, one.root, &one.steps, origin)?;
        return Ok(Some((term, one.ty)));
    }
    Ok(None)
}

/// Whether a fact of this function is in scope for these arguments.
fn in_scope<'r>(ctx: &mut Ctx<'_, 'r>, function: GlobalId, of: &[Value<'r>]) -> Elab<'r, bool> {
    Ok(in_scope_at(ctx, function, of)?.is_some())
}

/// The token that the call of this function gave back for these arguments,
/// when its fact is in scope.
fn in_scope_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    function: GlobalId,
    of: &[Value<'r>],
) -> Elab<'r, Option<LocalId>> {
    let stated = std::mem::take(&mut ctx.token_facts_mut().stated);
    let live: Vec<Stated> = stated
        .into_iter()
        .filter(|one| {
            ctx.local_of(one.level)
                .is_some_and(|local| local.pushed() == one.pushed)
        })
        .collect();
    let mut found = None;
    for one in &live {
        if one.function != function || one.of.len() != of.len() {
            continue;
        }
        let mut same = true;
        for (known, asked) in one.of.iter().zip(of) {
            if !converts_as_is(ctx, known, asked)? {
                same = false;
                break;
            }
        }
        if same {
            found = Some(one.level);
            break;
        }
    }
    ctx.token_facts_mut().stated = live;
    Ok(found)
}

/// The `Aligned` that `placed` gave of the cell of this type at this
/// address, when the fact is in scope: the local that holds it.
pub fn aligned_in_scope<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<LocalId>> {
    let Some(placed) = ctx.cx().signature().builtins().global(Known::MemoryPlaced) else {
        return Ok(None);
    };
    let of = [*cell, *at];
    let Some(token) = in_scope_at(ctx, placed, &of)? else {
        return Ok(None);
    };
    // The facts stand right after the token their call gave back.
    let Some(place) = ctx.place_of(token) else {
        return Ok(None);
    };
    Ok(ctx.local(place.saturating_add(1)).map(|local| local.id))
}

/// The local that stands right before this one in scope.
fn local_before<'r>(ctx: &Ctx<'_, 'r>, local: LocalId) -> Option<LocalId> {
    let place = ctx.place_of(local)?.checked_sub(1)?;
    ctx.local(place).map(|before| before.id)
}

/// Says that `placed` was called outside this module, and gave back
/// `token`: the fact is in scope, and is not stated again.
pub fn placed_here<'r>(ctx: &mut Ctx<'_, 'r>, token: LocalId, cell: &Value<'r>, at: &Value<'r>) {
    let (Some(function), Some(pushed)) = (
        ctx.cx().signature().builtins().global(Known::MemoryPlaced),
        ctx.local_of(token).map(|local| local.pushed()),
    ) else {
        return;
    };
    ctx.token_facts_mut().stated.push(Stated {
        level: token,
        pushed,
        function,
        of: vec![*cell, *at],
    });
}

// ---- the facts of two tokens ------------------------------------------------

/// A fact of two tokens (`lang.md` 4.6).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PairFact {
    /// `apart`: two accesses whose parts sum above 1 are at two addresses.
    Apart,
    /// `agree`: two accesses at one address hold one content.
    Agree,
    /// `apart_ranges`: two ranges of one array whose parts sum above 1 do
    /// not meet.
    ApartRanges,
}

impl PairFact {
    /// The name of the function, as a message names what took a token.
    fn name(self) -> &'static str {
        let known = match self {
            PairFact::Apart => Known::MemoryApart,
            PairFact::Agree => Known::MemoryAgree,
            PairFact::ApartRanges => Known::MemoryApartRanges,
        };
        known.name()
    }

    fn function(self, builtins: &Builtins) -> Option<GlobalId> {
        match self {
            PairFact::Apart => builtins.global(Known::MemoryApart),
            PairFact::Agree => builtins.global(Known::MemoryAgree),
            PairFact::ApartRanges => builtins.global(Known::MemoryApartRanges),
        }
    }
}

/// An access in scope that a fact of two tokens may take.
struct Held<'r> {
    root: LocalId,
    steps: Vec<(u32, Name)>,
    cell: Value<'r>,
    at: Value<'r>,
    content: Value<'r>,
    part: Value<'r>,
}

/// The accesses in scope that nothing used and that a call may take: one
/// the source reaches only by a path through a name stays under that path,
/// and what `thaw` gave is frozen again as it is.
fn accesses<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Vec<Held<'r>>> {
    let Some(access) = ctx.cx().signature().builtins().global(Known::MemoryAccess) else {
        return Ok(Vec::new());
    };
    let thawed: Vec<LocalId> = crate::memory::thawed(ctx)
        .iter()
        .map(|one| one.part)
        .collect();
    let mut under_a_name = Vec::new();
    for local in ctx.locals() {
        if let (Some(_), LocalKind::Defined(value)) = (local.sym, &local.kind) {
            fields_of(value, &mut under_a_name, 0);
        }
    }
    let mut found = Vec::new();
    for token in unspent_of(ctx, access)? {
        if under_a_name.contains(&token.root) {
            continue;
        }
        let Some(local) = ctx.local_of(token.root) else {
            continue;
        };
        if local.sym.is_some() && !token.steps.is_empty() {
            continue;
        }
        let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
            continue;
        };
        let [cell, at, content, part] = args.as_slice() else {
            continue;
        };
        if let Value::Rigid(Head::Free(part), _) = ctx.force(part)?
            && thawed.contains(&part)
        {
            continue;
        }
        found.push(Held {
            root: token.root,
            steps: token.steps,
            cell: *cell,
            at: *at,
            content: *content,
            part: *part,
        });
    }
    Ok(found)
}

/// The type of the cells, the array, the start and the count of an address
/// written as a range, `at_offset(at, from, count)`.
fn range_of<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, Option<[Value<'r>; 4]>> {
    let Some(at_offset) = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::MemoryAtOffset)
    else {
        return Ok(None);
    };
    let Some(args) = arguments_of(ctx, at, at_offset, 5)? else {
        return Ok(None);
    };
    Ok(match args.as_slice() {
        [cell, _, array, from, count] => Some([*cell, *array, *from, *count]),
        _ => None,
    })
}

/// Which fact holds of two accesses, what it speaks of, and what a problem
/// names to read it: for each token, the values whose variables it has to
/// mention.
type Reading<'r> = (PairFact, Vec<Value<'r>>, Vec<Value<'r>>, Vec<Value<'r>>);

fn reading<'r>(
    ctx: &mut Ctx<'_, 'r>,
    left: &Held<'r>,
    right: &Held<'r>,
) -> Elab<'r, Option<Reading<'r>>> {
    if converts_as_is(ctx, &left.at, &right.at)? {
        // Two accesses at one address: the fact is of their contents, and
        // says nothing where they are one already.
        if !converts_as_is(ctx, &left.cell, &right.cell)?
            || converts_as_is(ctx, &left.content, &right.content)?
        {
            return Ok(None);
        }
        return Ok(Some((
            PairFact::Agree,
            vec![left.at, left.content, right.content],
            vec![left.content],
            vec![right.content],
        )));
    }
    if let (Some(one), Some(other)) = (range_of(ctx, &left.at)?, range_of(ctx, &right.at)?)
        && converts_as_is(ctx, &one[1], &other[1])?
    {
        // A range is named by its start and its count, and by its array
        // where both are numbers written out.
        let names = |ctx: &mut Ctx<'_, 'r>, range: &[Value<'r>; 4]| -> Elab<'r, Vec<Value<'r>>> {
            let numbers = vec![range[2], range[3]];
            Ok(match levels_of(ctx, &numbers)?.is_empty() {
                true => vec![range[1]],
                false => numbers,
            })
        };
        let (first, second) = (names(ctx, &one)?, names(ctx, &other)?);
        return Ok(Some((
            PairFact::ApartRanges,
            vec![left.at, right.at],
            first,
            second,
        )));
    }
    if !converts_as_is(ctx, &left.cell, &right.cell)? {
        return Ok(None);
    }
    // Inside two fields of one record the two are apart by their paths, as
    // the search reads them (`lang.md` 3.2): no fact is stated of them.
    if crate::memory::apart_by_fields(ctx, &left.at, &right.at)? {
        return Ok(None);
    }
    Ok(Some((
        PairFact::Apart,
        vec![left.at, right.at],
        vec![left.at],
        vec![right.at],
    )))
}

/// The values of a fact of two tokens, with the two tokens the other way
/// round.
fn turned<'r>(fact: PairFact, of: &[Value<'r>]) -> Vec<Value<'r>> {
    let mut turned = of.to_vec();
    match (fact, turned.as_mut_slice()) {
        (PairFact::Apart | PairFact::ApartRanges, [left, right]) => std::mem::swap(left, right),
        (PairFact::Agree, [_, left, right]) => std::mem::swap(left, right),
        _ => {}
    }
    turned
}

/// Whether an address is the address of a field, `p.f.ref`.
fn is_field_address<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, bool> {
    let term = ctx.quote(at)?;
    let store = ctx.cx().store();
    Ok(match store.term(term) {
        Some(lus_core::term::Term::Form(form)) => {
            matches!(store.form(form), Some(lus_core::term::Form::Field(..)))
        }
        _ => false,
    })
}

/// The locals that these values name.
pub(crate) fn levels_of<'r>(ctx: &mut Ctx<'_, 'r>, values: &[Value<'r>]) -> Elab<'r, Vec<LocalId>> {
    let mut found = Vec::new();
    for value in values {
        let term = ctx.quote(value)?;
        free_locals(ctx, term, &mut found);
    }
    found.sort();
    found.dedup();
    Ok(found)
}

/// Each local a term names by [`Term::Free`], at any depth.
///
/// # Cost
///
/// One look at each node of the term reached once, as a graph: a node
/// shared by several parents is walked once.
pub(crate) fn free_locals<'r>(ctx: &Ctx<'_, 'r>, term: TermId, into: &mut Vec<LocalId>) {
    let store = ctx.cx().store();
    let mut todo = vec![term];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(found) = store.term(at) else {
            continue;
        };
        if let Term::Free(local) = found {
            into.push(local);
            continue;
        }
        match store.flat_parts(found) {
            Some(parts) => todo.extend(parts),
            None => todo.extend(
                lus_core::children::children(store, ctx.cx().signature(), found)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|child| child.term),
            ),
        }
    }
}

/// The variables that a problem with this goal names (`lang.md` 4.6): the
/// ones of the goal, and the ones of each hypothesis in scope that the
/// checker did not state of a token.
fn named_by<'r>(ctx: &mut Ctx<'_, 'r>, goal: &Value<'r>) -> Elab<'r, Vec<LocalId>> {
    let mut found = levels_of(ctx, std::slice::from_ref(goal))?;
    let locals: Vec<Value> = ctx
        .locals()
        .iter()
        .filter(|local| local.kind.binds() && !local.tracked)
        .filter(|local| !matches!(local.anonymous, Some(Anonymous::Token(_))))
        // A binding the checker made for itself is no hypothesis: it has
        // no name and comes from nowhere a hole lists.
        .filter(|local| local.sym.is_some() || local.anonymous.is_some())
        .filter(|local| {
            local.anonymous.is_some()
                || local.mark == Some(Mark::Erased)
                || matches!(crate::roles::class_here(ctx, &local.ty), Ok(Class4::Zero))
        })
        .map(|local| local.ty)
        .collect();
    for ty in locals {
        let levels = levels_of(ctx, std::slice::from_ref(&ty))?;
        found.extend(levels.iter().copied());
    }
    found.sort();
    found.dedup();
    Ok(found)
}

/// Stops the statement where a problem with this goal reads a fact of two
/// tokens in scope that is not stated yet (`lang.md` 4.6): the problem
/// names what the fact speaks of in each token. The call is then written in
/// front of the statement, which is elaborated again under it.
///
/// `candidate` is the address of the candidate, where the problem is a
/// question of the search for a token: the pair is of the token at that
/// address and a second one. The request that asks waits, and is asked
/// again under the call.
pub fn pairs_read<'r>(
    ctx: &mut Ctx<'_, 'r>,
    goal: &Value<'r>,
    origin: Origin,
    candidate: Option<&Value<'r>>,
) -> Elab<'r, ()> {
    let of_a_request = candidate.is_some();
    // Only a problem of 3.1 or 3.2 reads a pair (`lang.md` 4.6). A judgment
    // read off a type, `Objective` or `NoMask` among them, reads no fact of
    // two tokens, whatever its goal names.
    if !of_a_request && !reads_pairs(ctx, goal) {
        return Ok(());
    }
    let builtins = ctx.cx().signature().builtins();
    if builtins.global(Known::MemoryApart).is_none()
        && builtins.global(Known::MemoryAgree).is_none()
        && builtins.global(Known::MemoryApartRanges).is_none()
    {
        return Ok(());
    }
    if crate::memory::is_moving(ctx)
        || (!of_a_request && !ctx.waiting_requests().is_empty())
        || !crate::tokens::holds_any(ctx)
    {
        return Ok(());
    }
    let held = accesses(ctx)?;
    if held.len() < 2 || (!of_a_request && holds_by_itself(ctx, goal)?) {
        return Ok(());
    }
    let mut named: Option<Vec<LocalId>> = None;
    for (number, left) in held.iter().enumerate() {
        for right in held.iter().skip(number.saturating_add(1)) {
            if let Some(candidate) = candidate
                && !converts_as_is(ctx, &left.at, candidate)?
                && !converts_as_is(ctx, &right.at, candidate)?
            {
                continue;
            }
            let Some((fact, of, first, second)) = reading(ctx, left, right)? else {
                continue;
            };
            let Some(function) = fact.function(ctx.cx().signature().builtins()) else {
                continue;
            };
            // `apart`, `apart_ranges` and `agree` say the same of their
            // two tokens in either order.
            let turned = turned(fact, &of);
            if declined(ctx, function, &of)?
                || in_scope(ctx, function, &of)?
                || declined(ctx, function, &turned)?
                || in_scope(ctx, function, &turned)?
            {
                continue;
            }
            let mut asked = levels_of(ctx, &first)?;
            asked.extend(levels_of(ctx, &second)?);
            if named.is_none() {
                named = Some(named_by(ctx, goal)?);
            }
            let known = named.as_deref().unwrap_or_default();
            if !asked.iter().all(|level| known.contains(level)) {
                continue;
            }
            // A fact that is not stated where it is written is declined
            // here, and the statement is not undone and elaborated again
            // to learn it.
            if refuted_here(ctx, fact, (left, right), origin)? {
                decline(ctx, fact, &of);
                continue;
            }
            let loc = ctx.loc(origin);
            return Err(ElabError::Move(Box::new(crate::moves::Move {
                kind: crate::moves::Kind::Pair {
                    fact,
                    of: of.clone(),
                    left: crate::moves::Token {
                        root: left.root,
                        steps: left.steps.clone(),
                    },
                    right: crate::moves::Token {
                        root: right.root,
                        steps: right.steps.clone(),
                    },
                },
                at: origin,
                binder: fact.name().to_string(),
                otherwise: Diagnostic::new(
                    codes::CONTENT_SPLIT_TOO_OFTEN,
                    loc,
                    "the facts of the tokens in scope are more than the checker states in front of one statement",
                ),
            })));
        }
    }
    Ok(())
}

/// Whether a hole of this goal is a problem of 3.1 or 3.2 (`lang.md` 4.6):
/// arithmetic, with `Full` and the bounds of a depth, or an equality. The
/// judgments read off a type, of 3.3, 3.5, 3.7, 3.8 and 4.8, read none.
///
/// # Cost
///
/// One [`crate::holes::decides_a_hole`]: two forces of the head of the goal.
///
/// # Called by
///
/// [`pairs_read`].
fn reads_pairs<'r>(ctx: &Ctx<'_, 'r>, goal: &Value<'r>) -> bool {
    use crate::holes::GoalKind;
    matches!(
        crate::holes::decides_a_hole(ctx.cx(), goal, 0),
        Some(GoalKind::Arithmetic | GoalKind::Equality | GoalKind::Cells | GoalKind::Depth)
    )
}

/// Whether a goal that mentions no variable holds by its own terms: 3.1
/// decides it with no hypothesis (`lang.md` 3.1). No fact of two tokens
/// changes what such a goal is, so it reads none (`lang.md` 4.6).
fn holds_by_itself<'r>(ctx: &mut Ctx<'_, 'r>, goal: &Value<'r>) -> Elab<'r, bool> {
    if !levels_of(ctx, std::slice::from_ref(goal))?.is_empty() {
        return Ok(false);
    }
    let (cx, levels) = ctx.core_mut();
    let Ok(translated) = translate(cx, levels, Lvl(0), goal, &[])? else {
        return Ok(false);
    };
    Ok(matches!(
        decide(&translated.problem, &translated.goal),
        Decision::Proved(_)
    ))
}

/// Which function body the checker stands in, by its first local.
fn body_here<'r>(ctx: &Ctx<'_, 'r>) -> Option<u64> {
    ctx.locals()
        .get(ctx.body_first())
        .map(|local| local.pushed())
}

/// Says that a fact of two tokens is not stated of these values in the
/// body the checker stands in.
pub fn decline<'r>(ctx: &mut Ctx<'_, 'r>, fact: PairFact, of: &[Value<'r>]) {
    let Some(function) = fact.function(ctx.cx().signature().builtins()) else {
        return;
    };
    let body_of = body_here(ctx);
    ctx.token_facts_mut()
        .declined_pairs
        .push((body_of, function, of.to_vec()));
}

/// Whether a fact of this function was not stated of these values in the
/// body the checker stands in.
fn declined<'r>(ctx: &mut Ctx<'_, 'r>, function: GlobalId, of: &[Value<'r>]) -> Elab<'r, bool> {
    let here = body_here(ctx);
    let known: Vec<Vec<Value>> = ctx
        .token_facts()
        .declined_pairs
        .iter()
        .filter(|(body, global, values)| {
            *body == here && *global == function && values.len() == of.len()
        })
        .map(|(_, _, values)| values.clone())
        .collect();
    for values in known {
        let mut same = true;
        for (one, other) in values.iter().zip(of) {
            // A value of a statement that was undone may name a local that
            // is gone: it is not the one asked.
            if !converts_as_is(ctx, one, other).unwrap_or(false) {
                same = false;
                break;
            }
        }
        if same {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The proof of a goal that the scope decides, as an entry of a call.
fn decided<'r>(
    ctx: &mut Ctx<'_, 'r>,
    goal: Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    Ok(match ctx.ask_quietly(&goal, origin)? {
        Asked::Proved(proof) => Some((proof, goal)),
        Asked::Refuted(_) | Asked::Waits(_) => None,
    })
}

/// The goals of 3.1 the call of a fact of two accesses asks, by the names
/// of its entries, in the order it asks them (`lang.md` 4.6): for
/// `apart_ranges`, that each range has a cell; for `apart` and
/// `apart_ranges`, that the two parts sum above 1; and that the cell has a
/// size. Each access is given by its cell, its address and its part; the
/// second by its address and its part. `None` where the library lacks a
/// name the goals are written with, or where an address of
/// `apart_ranges` is no range.
fn asked_of_pair<'r>(
    ctx: &mut Ctx<'_, 'r>,
    fact: PairFact,
    (cell, at, p): (&Value<'r>, &Value<'r>, &Value<'r>),
    (to, q): (&Value<'r>, &Value<'r>),
) -> Elab<'r, Option<Vec<(&'static str, Value<'r>)>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(lt), Some(size)) = (
        builtins.global(Known::PreludeLt),
        builtins.global(Known::MemorySize),
    ) else {
        return Ok(None);
    };
    let mut goals = Vec::new();
    let mut sized_cell = *cell;
    if fact == PairFact::ApartRanges {
        let (Some(first), Some(second)) = (range_of(ctx, at)?, range_of(ctx, to)?) else {
            return Ok(None);
        };
        sized_cell = first[0];
        for (name, range) in [("first", &first), ("second", &second)] {
            let goal = applied(
                ctx,
                lt,
                vec![Value::Nat(ctx.cx().region().nat(0u8.into())), range[3]],
            )?;
            goals.push((name, goal));
        }
    }
    if fact != PairFact::Agree {
        let (Some(part_lt), Some(part_sum)) = (
            builtins.global(Known::MemoryPartLt),
            builtins.global(Known::MemoryPartSum),
        ) else {
            return Ok(None);
        };
        let sum = applied(ctx, part_sum, vec![*p, *q])?;
        let one = lus_core::check::tokens::whole(ctx.cx())?;
        goals.push(("above", applied(ctx, part_lt, vec![one, sum])?));
    }
    let of_cell = applied(ctx, size, vec![sized_cell])?;
    goals.push((
        "sized",
        applied(
            ctx,
            lt,
            vec![Value::Nat(ctx.cx().region().nat(0u8.into())), of_cell],
        )?,
    ));
    Ok(Some(goals))
}

/// Whether 3.1 refutes, where the checker stands, a goal the call of the
/// fact of two accesses asks. The call is written in front of the
/// statement, where fewer facts stand than here, and a counterexample to
/// more facts is one to fewer: such a fact is not stated there either
/// (`lang.md` 4.6). A goal that is proved here, that waits for an unknown,
/// or that meets a limit says nothing of what is decided there.
fn refuted_here<'r>(
    ctx: &mut Ctx<'_, 'r>,
    fact: PairFact,
    (left, right): (&Held<'r>, &Held<'r>),
    origin: Origin,
) -> Elab<'r, bool> {
    let first = (&left.cell, &left.at, &left.part);
    let Some(goals) = asked_of_pair(ctx, fact, first, (&right.at, &right.part))? else {
        return Ok(false);
    };
    for (_, goal) in goals {
        match ctx.attempt(|ctx| ctx.ask_quietly(&goal, origin)) {
            Ok(Asked::Proved(_)) => {}
            Ok(Asked::Refuted(_)) => return Ok(true),
            Ok(Asked::Waits(_)) | Err(_) => return Ok(false),
        }
    }
    Ok(false)
}

/// What `body` makes, with one fact of two tokens stated in front of it:
/// the call takes both and gives both back under their names, with the
/// fact. Where what the call asks is not decided, nothing is stated, and
/// the pair is not asked again.
pub fn state_pair<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    fact: PairFact,
    (left, right): (&crate::moves::Token, &crate::moves::Token),
    spoken_of: &[Value<'r>],
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let Some(function) = fact.function(ctx.cx().signature().builtins()) else {
        return body(ctx);
    };
    let builtins = *ctx.cx().signature().builtins();
    let Some(access) = builtins.global(Known::MemoryAccess) else {
        return body(ctx);
    };
    let checkpoint = ctx.checkpoint();
    let called = (|ctx: &mut Ctx<'_, 'r>| {
        let (left_path, _, left_ty) = at_path(ctx, left.root, &left.steps, origin)?;
        let (right_path, _, right_ty) = at_path(ctx, right.root, &right.steps, origin)?;
        let (Some(one), Some(other)) = (
            arguments_of(ctx, &left_ty, access, 4)?,
            arguments_of(ctx, &right_ty, access, 4)?,
        ) else {
            return Ok(None);
        };
        let ([cell, at, x, p], [other_cell, to, y, q]) = (one.as_slice(), other.as_slice()) else {
            return Ok(None);
        };
        let mut of = vec![*at, *to];
        if fact == PairFact::Agree {
            of = vec![*at, *x, *y];
        }
        // `apart` is of two cells of one type, by conversion (`lang.md`
        // 4.6). The address of a field is at the values its type leaves out
        // that the type it is written at names (`lang.md` 2.10), so the call
        // is written at the cell of the access whose address is one: the
        // other address is at that type by conversion alone.
        let cell = match fact == PairFact::Apart
            && !is_field_address(ctx, at)?
            && is_field_address(ctx, to)?
        {
            true => other_cell,
            false => cell,
        };
        let Some(goals) = asked_of_pair(ctx, fact, (cell, at, p), (to, q))? else {
            return Ok(None);
        };
        let mut entries: Vec<(&str, Entry)> = Vec::new();
        if fact == PairFact::Apart {
            let Some(cell_ty) = crate::memory::type_of_value(ctx, cell) else {
                return Ok(None);
            };
            entries.push(("T", Entry::Term(ctx.quote(cell)?, cell_ty)));
        }
        let part_ty = builtins
            .type_con(Known::MemoryPart)
            .map(|part| Value::TypeCon(part, ctx.cx().region().run(Vec::new())));
        for (name, goal) in goals {
            // The two parts are written before the proof of their sum,
            // which no unknown stands in.
            if name == "above" {
                let Some(part_ty) = &part_ty else {
                    return Ok(None);
                };
                for (name, value) in [("p", p), ("q", q)] {
                    entries.push((name, Entry::Term(ctx.quote(value)?, *part_ty)));
                }
            }
            let Some((proof, goal)) = decided(ctx, goal, origin)? else {
                return Ok(None);
            };
            entries.push((name, Entry::Term(proof, goal)));
        }
        entries.push(("left", Entry::Term(left_path, left_ty)));
        entries.push(("right", Entry::Term(right_path, right_ty)));
        let floor = ctx.request_floor();
        let called = apply_named(ctx, function, &entries, origin, fact.name())?;
        settle_statement(ctx, floor)?;
        let loc = ctx.loc(origin);
        used_by_kept(ctx, left_path, loc, fact.name());
        used_by_kept(ctx, right_path, loc, fact.name());
        Ok::<_, ElabError>(Some((called, of)))
    })(ctx);
    let (called, of) = match called {
        Ok(Some(called)) => called,
        Ok(None) | Err(_) => {
            ctx.rewind(checkpoint);
            decline(ctx, fact, spoken_of);
            return body(ctx);
        }
    };
    let callee = fact.name();
    let places = [
        path_text(ctx, left.root, &left.steps),
        path_text(ctx, right.root, &right.steps),
    ];
    let names: Vec<_> = [left, right]
        .iter()
        .map(|token| match token.steps.is_empty() {
            true => ctx.local_of(token.root).and_then(|local| local.sym),
            false => None,
        })
        .collect();
    let name = ctx.made_name(&format!("{callee}({}, {})", places[0], places[1]));
    let labels = places.to_vec();
    quiet(ctx);
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let [first, second, stated] = levels.as_slice() else {
                return body(ctx);
            };
            if let Some(pushed) = ctx.local_of(*first).map(|local| local.pushed()) {
                ctx.token_facts_mut().stated.push(Stated {
                    level: *first,
                    pushed,
                    function,
                    of: of.clone(),
                });
            }
            // Every hole reads a fact of two tokens.
            ctx.set_anonymous_at(*stated, Anonymous::Token(Spoken::Value));
            if let Some(tuple) = local_before(ctx, *first)
                && ctx.local_of(tuple).is_some_and(|local| local.name == name)
            {
                ctx.set_anonymous_at(tuple, Anonymous::Token(Spoken::Value));
            }
            for (token, sym) in [first, second].into_iter().zip(&names) {
                if let Some(sym) = sym {
                    ctx.reached_by(*token, *sym);
                }
            }
            body(ctx)
        },
    )
}
