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

use lus_core::arith::layout::{Layout, layout};
use lus_core::arith::rational::Rational;
use lus_core::ids::{GlobalId, Lvl, Name, Origin, TermId};
use lus_core::value::{FormValue, Head, Value};

use crate::call::{Entry, apply_named, converts_as_is};
use crate::ctx::{Ctx, LocalKind};
use crate::error::{Elab, ElabError};
use crate::holes::Asked;
use crate::hypotheses::{Anonymous, Spoken};
use crate::memory::{Rest, applied, arguments_of, with_tuple};
use crate::tokens::{at_path, path_text, settle_statement, unspent, used_by};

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
        match self {
            Fact::Placed => "placed",
            Fact::Bounded => "bounded",
            Fact::BelowFrozen => "below_frozen",
        }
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

/// The functions of `memory.lus` that state the facts, each once the
/// library has declared it, and the facts in scope.
#[derive(Clone, Default)]
pub struct Declared {
    placed: Option<GlobalId>,
    bounded: Option<GlobalId>,
    below_frozen: Option<GlobalId>,
    /// `address` and `Aligned` of `memory.lus`, which the facts of `placed`
    /// speak of.
    address: Option<GlobalId>,
    aligned: Option<GlobalId>,
    /// The facts stated so far. One whose local is gone is dropped where
    /// the list is read.
    stated: Vec<Stated>,
    /// The tokens a fact was not stated of, since the cell is not known to
    /// have a size there: the question is not asked of one twice.
    declined: Vec<(u64, GlobalId)>,
    /// Whether the next tuple that is taken apart states nothing: it is
    /// what a call that states a fact gives, or what `thaw` gives.
    quiet: bool,
}

/// One fact that was stated: the token its call gave back, which is in
/// scope exactly where the fact is, and what the fact speaks of.
#[derive(Clone)]
struct Stated {
    /// The level of the token.
    level: Lvl,
    /// Which local of the run it is.
    pushed: u64,
    /// The function that was called.
    function: GlobalId,
    /// The arguments the fact depends on.
    of: Vec<Value>,
}

impl Declared {
    /// Says that `memory.lus` declares `name`.
    pub fn note(&mut self, name: &str, id: GlobalId) {
        match name {
            "placed" => self.placed = Some(id),
            "bounded" => self.bounded = Some(id),
            "below_frozen" => self.below_frozen = Some(id),
            "address" => self.address = Some(id),
            "Aligned" => self.aligned = Some(id),
            _ => {}
        }
    }

    /// The names that a stated fact speaks of (`lang.md` 4.6): the number of
    /// an address and the size and the alignment of a type, or a part. A
    /// goal and a scope that mention none of them share no unknown with
    /// such a fact, so it decides nothing there (`lang.md` 3.1).
    pub fn spoken_of(&self, cx: &lus_core::eval::Cx, spoken: Spoken) -> Vec<GlobalId> {
        let builtins = cx.signature().builtins();
        let names = match spoken {
            Spoken::Layout => vec![self.address, self.aligned, builtins.size, builtins.align],
            Spoken::Part => vec![
                builtins.part,
                builtins.part_le,
                builtins.part_lt,
                builtins.part_sum,
                builtins.part_half,
                builtins.part_of,
            ],
            Spoken::Value => Vec::new(),
        };
        names.into_iter().flatten().collect()
    }

    /// Drops every function whose number is `globals` or more: the
    /// signature no longer holds it.
    pub fn forget(&mut self, globals: u32) {
        for slot in [
            &mut self.placed,
            &mut self.bounded,
            &mut self.below_frozen,
            &mut self.address,
            &mut self.aligned,
        ] {
            if slot.is_some_and(|id| id.index() >= globals) {
                *slot = None;
            }
        }
    }

    /// Whether the library declares none of the functions.
    fn none(&self) -> bool {
        self.placed.is_none() && self.bounded.is_none() && self.below_frozen.is_none()
    }
}

/// An access in scope that a fact is not stated of yet.
struct Pending {
    /// The fact, and the function that states it.
    fact: Fact,
    function: GlobalId,
    /// The local its path starts at.
    root: Lvl,
    /// The fields of the path, from the local inwards.
    steps: Vec<(u32, Name)>,
    /// What the fact speaks of.
    of: Vec<Value>,
    /// The entries of the call beside the access: the proof that the cell
    /// has a size, and the `Frozen`.
    entries: Vec<(&'static str, TermId, Value)>,
}

/// What `body` makes, with every fact of the tokens in scope that is not
/// stated yet written in front of it (`lang.md` 4.6). `origin` is where the
/// calls stand and `expected` the type of what `body` makes.
pub fn stated(ctx: &mut Ctx, origin: Origin, expected: &Value, body: Rest<'_>) -> Elab<TermId> {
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
pub fn stated_of(
    ctx: &mut Ctx,
    origin: Origin,
    expected: &Value,
    fields: &[Lvl],
    body: &mut dyn FnMut(&mut Ctx, &[Lvl]) -> Elab<TermId>,
) -> Elab<TermId> {
    let mut fields = fields.to_vec();
    stated_but(ctx, origin, expected, &mut fields, body, &mut Vec::new())
}

/// Says that the next tuple taken apart states nothing, and
/// [`take_quiet`] reads it once.
pub fn quiet(ctx: &mut Ctx) {
    ctx.token_facts_mut().quiet = true;
}

/// Whether the tuple that is taken apart here states nothing.
pub fn take_quiet(ctx: &mut Ctx) -> bool {
    std::mem::take(&mut ctx.token_facts_mut().quiet)
}

fn stated_but(
    ctx: &mut Ctx,
    origin: Origin,
    expected: &Value,
    follow: &mut Vec<Lvl>,
    body: &mut dyn FnMut(&mut Ctx, &[Lvl]) -> Elab<TermId>,
    left: &mut Vec<(Lvl, Vec<u32>)>,
) -> Elab<TermId> {
    if ctx.token_facts().none() {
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
    let checkpoint = ctx.checkpoint();
    let changes = ctx.changes_mark();
    let called = (|ctx: &mut Ctx| {
        let (path, _, ty) = at_path(ctx, pending.root, &pending.steps, origin)?;
        let floor = ctx.request_floor();
        let mut entries: Vec<(&str, Entry)> = pending
            .entries
            .iter()
            .map(|(name, term, ty)| (*name, Entry::Term(*term, ty.clone())))
            .collect();
        entries.push(("access", Entry::Term(path, ty.clone())));
        let called = apply_named(ctx, pending.function, &entries, origin, callee)?;
        settle_statement(ctx, floor)?;
        let loc = ctx.loc(origin);
        used_by(ctx, path, loc, callee);
        Ok::<_, ElabError>(called)
    })(ctx);
    let called = match called {
        Ok(called) => called,
        Err(_) => {
            ctx.rewind(checkpoint);
            ctx.changes_back(changes);
            left.push((pending.root, fields));
            return stated_but(ctx, origin, expected, follow, body, left);
        }
    };
    // The token is given back under the name it had: a message writes it as
    // before, and so does the source where it names it.
    let place = path_text(ctx, pending.root, &pending.steps);
    let named = match pending.steps.is_empty() {
        true => ctx.local_at(pending.root).and_then(|local| local.sym),
        false => None,
    };
    let name = ctx.made_name(&format!("{callee}({place})"));
    let labels = vec![place];
    quiet(ctx);
    with_tuple(
        ctx,
        (called.term, called.result.clone()),
        name,
        origin,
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
            let pushed = ctx.local_at(token).map(|local| local.pushed());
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
            if let Some(tuple) = token.0.checked_sub(1).map(Lvl)
                && ctx.local_at(tuple).is_some_and(|local| local.name == name)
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
fn pending(ctx: &mut Ctx, origin: Origin, left: &[(Lvl, Vec<u32>)]) -> Elab<Option<Pending>> {
    let Some(access) = ctx.cx().signature().builtins().access else {
        return Ok(None);
    };
    // A branch of a `match` and the body of a loop leave the tokens around
    // them as they found them (`lang.md` 2.6 and 2.14): a fact of one is
    // stated outside.
    let own = ctx.exit_frames().last().map(|frame| frame.depth());
    // What a read through a `Frozen` gave is frozen again as it is: an
    // access of the part `thaw` gave.
    let thawed: Vec<Lvl> = crate::memory::thawed(ctx)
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
    for token in unspent(ctx)? {
        if own.is_some_and(|own| token.root < own) || held.contains(&token.root) {
            continue;
        }
        let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
            continue;
        };
        let [cell, at, content, part] = args.as_slice() else {
            continue;
        };
        let part_forced = ctx.force(part)?;
        if let Value::Rigid(Head::Var(part), _) = &part_forced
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
        let Some(local) = ctx.local_at(token.root) else {
            continue;
        };
        if local.sym.is_some() && !token.steps.is_empty() {
            continue;
        }
        let pushed = local.pushed();
        let declared = (
            ctx.token_facts().placed,
            ctx.token_facts().bounded,
            ctx.token_facts().below_frozen,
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
                Fact::Placed => {
                    // A fact of `placed` speaks of the size and the alignment
                    // of the type. It is stated where both are read for
                    // sure: as the numbers the layout gives, or as atoms
                    // where the type has no layout.
                    let builtins = *ctx.cx().signature().builtins();
                    if layout(ctx.cx(), &builtins, cell)? == Layout::Unsure {
                        continue;
                    }
                    (vec![cell.clone(), at.clone()], None)
                }
                Fact::Bounded => {
                    // The whole access says nothing: 1 is at most 1.
                    if is_one(&part_forced) {
                        continue;
                    }
                    (vec![part.clone()], None)
                }
                Fact::BelowFrozen => {
                    if frozen.is_none() {
                        frozen = Some(frozen_in_scope(ctx)?);
                    }
                    let known = frozen.as_deref().unwrap_or_default();
                    let Some(frozen) = frozen_at(ctx, known, at, origin)? else {
                        continue;
                    };
                    (
                        vec![at.clone(), part.clone(), content.clone()],
                        Some(frozen),
                    )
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
fn fields_of(value: &Value, into: &mut Vec<Lvl>, rec: u32) {
    if rec >= crate::path::MAX_PATH {
        return;
    }
    let fields = match value {
        Value::Ctor(_, fields) | Value::Tuple(_, fields) => fields,
        _ => return,
    };
    for field in fields.iter() {
        match field {
            Value::Rigid(Head::Var(level), _) => into.push(*level),
            other => fields_of(other, into, rec.saturating_add(1)),
        }
    }
}

/// Whether a part is the literal `1`.
fn is_one(part: &Value) -> bool {
    match part {
        Value::Rigid(Head::Form(form), spine) if spine.is_empty() => {
            matches!(&**form, FormValue::Part(part) if *part == Rational::one())
        }
        _ => false,
    }
}

/// The proof that a cell of this type has a size, `Lt(0, size(T))`, and
/// that type, where 3.1 decides it from the scope.
fn sized(ctx: &mut Ctx, cell: &Value, origin: Origin) -> Elab<Option<(TermId, Value)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(lt), Some(size)) = (builtins.lt, builtins.size) else {
        return Ok(None);
    };
    let of_cell = applied(ctx, size, vec![cell.clone()])?;
    let goal = applied(ctx, lt, vec![Value::Nat(0u8.into()), of_cell])?;
    Ok(match ctx.ask(&goal, origin)? {
        Asked::Proved(proof) => Some((proof, goal)),
        Asked::Refuted(_) | Asked::Waits(_) => None,
    })
}

/// A `Frozen` in scope: where it stands, its type and the address it is of.
struct FrozenFact {
    root: Lvl,
    steps: Vec<(u32, Name)>,
    ty: Value,
    at: Value,
}

/// Every `Frozen` in scope: an erased variable, or a field of a record in
/// scope at any depth, as the search reads them (`lang.md` 4.6).
fn frozen_in_scope(ctx: &mut Ctx) -> Elab<Vec<FrozenFact>> {
    let Some(frozen) = ctx.cx().signature().builtins().frozen else {
        return Ok(Vec::new());
    };
    let mut found = Vec::new();
    for value in crate::tokens::every_value(ctx)? {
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
fn frozen_at(
    ctx: &mut Ctx,
    known: &[FrozenFact],
    at: &Value,
    origin: Origin,
) -> Elab<Option<(TermId, Value)>> {
    for one in known {
        if !converts_as_is(ctx, &one.at, at)? {
            continue;
        }
        let (term, _, _) = at_path(ctx, one.root, &one.steps, origin)?;
        return Ok(Some((term, one.ty.clone())));
    }
    Ok(None)
}

/// Whether a fact of this function is in scope for these arguments.
fn in_scope(ctx: &mut Ctx, function: GlobalId, of: &[Value]) -> Elab<bool> {
    Ok(in_scope_at(ctx, function, of)?.is_some())
}

/// The token that the call of this function gave back for these arguments,
/// when its fact is in scope.
fn in_scope_at(ctx: &mut Ctx, function: GlobalId, of: &[Value]) -> Elab<Option<Lvl>> {
    let stated = std::mem::take(&mut ctx.token_facts_mut().stated);
    let live: Vec<Stated> = stated
        .into_iter()
        .filter(|one| {
            ctx.local_at(one.level)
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
pub fn aligned_in_scope(ctx: &mut Ctx, cell: &Value, at: &Value) -> Elab<Option<Lvl>> {
    let Some(placed) = ctx.token_facts().placed else {
        return Ok(None);
    };
    let of = [cell.clone(), at.clone()];
    let Some(token) = in_scope_at(ctx, placed, &of)? else {
        return Ok(None);
    };
    // The facts stand right after the token their call gave back.
    let aligned = Lvl(token.0.saturating_add(1));
    Ok(ctx.local_at(aligned).map(|local| local.level))
}

/// Says that `placed` was called outside this module, and gave back
/// `token`: the fact is in scope, and is not stated again.
pub fn placed_here(ctx: &mut Ctx, token: Lvl, cell: &Value, at: &Value) {
    let (Some(function), Some(pushed)) = (
        ctx.token_facts().placed,
        ctx.local_at(token).map(|local| local.pushed()),
    ) else {
        return;
    };
    ctx.token_facts_mut().stated.push(Stated {
        level: token,
        pushed,
        function,
        of: vec![cell.clone(), at.clone()],
    });
}
