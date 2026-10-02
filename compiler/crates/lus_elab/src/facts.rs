//! What the checker knows of the tokens it holds (`lang.md` 4.6).
//!
//! Each fact is the result of a `tracked function` that `memory.lus`
//! declares. The checker states it by writing the call in front of a
//! statement, as it writes a move: the call takes the token and gives it
//! back with the fact, and both are in scope for what follows. So nothing is
//! assumed here that the library does not declare, the call is counted as
//! any call is, and a token that was used gives no fact.
//!
//! A fact of an address is stated once where it is in scope: the token that
//! a write or a move gives back at the same address says nothing new.

use lus_core::ids::{GlobalId, Lvl, Name, Origin, TermId};
use lus_core::value::{Head, Value};

use crate::call::{Entry, apply_named, converts_as_is};
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::hypotheses::Anonymous;
use crate::memory::{Rest, arguments_of, with_tuple};
use crate::tokens::{at_path, path_text, settle_statement, unspent, used_by};

/// `placed` of `memory.lus`, as a message names what took a token.
pub const PLACED: &str = "placed";

/// The functions of `memory.lus` that state the facts, each once the
/// library has declared it, and the facts in scope.
#[derive(Clone, Default)]
pub struct Declared {
    placed: Option<GlobalId>,
    /// `address` and `Aligned` of `memory.lus`, which the facts of `placed`
    /// speak of.
    address: Option<GlobalId>,
    aligned: Option<GlobalId>,
    /// The facts stated so far. One whose local is gone is dropped where
    /// the list is read.
    stated: Vec<Stated>,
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
            PLACED => self.placed = Some(id),
            "address" => self.address = Some(id),
            "Aligned" => self.aligned = Some(id),
            _ => {}
        }
    }

    /// The names that a fact of a token speaks of: the number of an
    /// address, and the size and the alignment of a type. A goal and a scope
    /// that mention none of them share no unknown with such a fact, so it
    /// decides nothing there (`lang.md` 3.1).
    pub fn spoken_of(&self, cx: &lus_core::eval::Cx) -> Vec<GlobalId> {
        if self.placed.is_none() {
            return Vec::new();
        }
        let builtins = cx.signature().builtins();
        [self.address, self.aligned, builtins.size, builtins.align]
            .into_iter()
            .flatten()
            .collect()
    }

    /// Drops every function whose number is `globals` or more: the
    /// signature no longer holds it.
    pub fn forget(&mut self, globals: u32) {
        for slot in [&mut self.placed, &mut self.address, &mut self.aligned] {
            if slot.is_some_and(|id| id.index() >= globals) {
                *slot = None;
            }
        }
    }
}

/// An access in scope that a fact is not stated of yet.
struct Pending {
    /// The local its path starts at.
    root: Lvl,
    /// The fields of the path, from the local inwards.
    steps: Vec<(u32, Name)>,
    /// The type of its cell and its address.
    of: Vec<Value>,
}

/// What `body` makes, with every fact of the tokens in scope that is not
/// stated yet written in front of it (`lang.md` 4.6). `origin` is where the
/// calls stand and `expected` the type of what `body` makes.
pub fn stated(ctx: &mut Ctx, origin: Origin, expected: &Value, body: Rest<'_>) -> Elab<TermId> {
    stated_but(ctx, origin, expected, body, &mut Vec::new())
}

fn stated_but(
    ctx: &mut Ctx,
    origin: Origin,
    expected: &Value,
    body: Rest<'_>,
    left: &mut Vec<(Lvl, Vec<u32>)>,
) -> Elab<TermId> {
    let Some(placed) = ctx.token_facts().placed else {
        return body(ctx);
    };
    // A request of the statement before that still waits is answered by a
    // token as it stands: nothing is taken from under it.
    if !ctx.waiting_requests().is_empty() || !crate::tokens::holds_any(ctx) {
        return body(ctx);
    }
    let Some(pending) = pending(ctx, placed, left)? else {
        return body(ctx);
    };
    let fields: Vec<u32> = pending.steps.iter().map(|(number, _)| *number).collect();
    // The call is written as a call of the source is. One that cannot be
    // written is undone, and the token keeps no fact.
    let checkpoint = ctx.checkpoint();
    let changes = ctx.changes_mark();
    let called = (|ctx: &mut Ctx| {
        let (path, _, ty) = at_path(ctx, pending.root, &pending.steps, origin)?;
        let floor = ctx.request_floor();
        let entries = [("access", Entry::Term(path, ty.clone()))];
        let called = apply_named(ctx, placed, &entries, origin, PLACED)?;
        settle_statement(ctx, floor)?;
        let loc = ctx.loc(origin);
        used_by(ctx, path, loc, PLACED);
        Ok::<_, ElabError>(called)
    })(ctx);
    let called = match called {
        Ok(called) => called,
        Err(_) => {
            ctx.rewind(checkpoint);
            ctx.changes_back(changes);
            left.push((pending.root, fields));
            return stated_but(ctx, origin, expected, body, left);
        }
    };
    // The token is given back under the name it had: a message writes it as
    // before, and so does the source where it names it.
    let place = path_text(ctx, pending.root, &pending.steps);
    let named = match pending.steps.is_empty() {
        true => ctx.local_at(pending.root).and_then(|local| local.sym),
        false => None,
    };
    let name = ctx.made_name(&format!("{PLACED}({place})"));
    let labels = vec![place];
    with_tuple(
        ctx,
        (called.term, called.result.clone()),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let Some(token) = levels.first().copied() else {
                return body(ctx);
            };
            let pushed = ctx.local_at(token).map(|local| local.pushed());
            if let Some(pushed) = pushed {
                ctx.token_facts_mut().stated.push(Stated {
                    level: token,
                    pushed,
                    function: placed,
                    of: pending.of.clone(),
                });
            }
            // A fact is listed by the call that gives it, and is read
            // where the goal speaks of what it speaks of.
            for fact in levels.iter().skip(1) {
                ctx.set_anonymous_at(*fact, Anonymous::Token);
            }
            // The tuple stands right before its fields.
            if let Some(tuple) = token.0.checked_sub(1).map(Lvl)
                && ctx.local_at(tuple).is_some_and(|local| local.name == name)
            {
                ctx.set_anonymous_at(tuple, Anonymous::Token);
            }
            if let Some(sym) = named {
                ctx.reached_by(token, sym);
            }
            stated_but(ctx, origin, expected, body, left)
        },
    )
}

/// The first access in scope that `placed` is not stated of: one that
/// nothing used, that the source cannot name by a path, and whose address
/// has no fact in scope.
fn pending(ctx: &mut Ctx, placed: GlobalId, left: &[(Lvl, Vec<u32>)]) -> Elab<Option<Pending>> {
    let Some(access) = ctx.cx().signature().builtins().access else {
        return Ok(None);
    };
    // A branch of a `match` and the body of a loop leave the tokens around
    // them as they found them (`lang.md` 2.6 and 2.14): a fact of one is
    // stated outside, in front of the statement.
    let own = ctx.exit_frames().last().map(|frame| frame.depth());
    // What a read through a `Frozen` gave is frozen again as it is: an
    // access of the part `thaw` gave.
    let thawed: Vec<Lvl> = crate::memory::thawed(ctx)
        .iter()
        .map(|one| one.part)
        .collect();
    for token in unspent(ctx)? {
        if own.is_some_and(|own| token.root < own) {
            continue;
        }
        let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
            continue;
        };
        let [cell, at, _, part] = args.as_slice() else {
            continue;
        };
        if let Value::Rigid(Head::Var(part), _) = ctx.force(part)?
            && thawed.contains(&part)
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
        let named = ctx
            .local_at(token.root)
            .is_some_and(|local| local.sym.is_some());
        if named && !token.steps.is_empty() {
            continue;
        }
        // A fact of `placed` speaks of the size and the alignment of the
        // type. It is stated where both are read for sure: as the numbers
        // the layout gives, or as atoms where the type has no layout.
        let builtins = *ctx.cx().signature().builtins();
        if lus_core::arith::layout::layout(ctx.cx(), &builtins, cell)?
            == lus_core::arith::layout::Layout::Unsure
        {
            continue;
        }
        let of = vec![cell.clone(), at.clone()];
        if in_scope(ctx, placed, &of)? {
            continue;
        }
        return Ok(Some(Pending {
            root: token.root,
            steps: token.steps,
            of,
        }));
    }
    Ok(None)
}

/// Whether a fact of this function is in scope for these arguments.
fn in_scope(ctx: &mut Ctx, function: GlobalId, of: &[Value]) -> Elab<bool> {
    let stated = std::mem::take(&mut ctx.token_facts_mut().stated);
    let live: Vec<Stated> = stated
        .into_iter()
        .filter(|one| {
            ctx.local_at(one.level)
                .is_some_and(|local| local.pushed() == one.pushed)
        })
        .collect();
    let mut found = false;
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
            found = true;
            break;
        }
    }
    ctx.token_facts_mut().stated = live;
    Ok(found)
}
