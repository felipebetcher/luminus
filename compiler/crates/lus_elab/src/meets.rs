//! Where paths of control meet: what the branches of a `match` leave, and
//! what a loop leaves of the tokens it captured (`lang.md` 2.6, 2.14 and
//! 4.6).
//!
//! A token made on one path is a variable of that path, so it leaves only
//! in the value the path gives. The branches of a `match` therefore give a
//! tuple: their value, then each token they leave. A loop is a function
//! called where it is written, and a token its body uses is one more state
//! of it, which every `self` gives and every exit gives back beside the
//! value of the loop, unless that value took it. So the passes over the
//! core count each token once on each path, as they count any variable.
//!
//! A path ends at an expression in tail position: the last expression of a
//! branch, the branch of a `match` there, the `else` of a binding with
//! exits. The value is made first. Then each token the paths leave is asked
//! of the tokens in scope, as a call asks a found binder, and what is left
//! over is compared. A path that never gets there, a `match` with no branch
//! or a call of a loop's name, is asked nothing.
//!
//! The first path that falls through says what the others leave. It is
//! found by elaborating the `match` once and undoing that, as the locals a
//! `match` rebinds are found.

use lus_core::class::Class4;
use lus_core::error::CoreError;
use lus_core::ids::{Lvl, Name, Origin, TermId};
use lus_core::term::Written;
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::ExprId;

use crate::ctx::{Ctx, TokenUse};
use crate::error::{Elab, ElabError};
use crate::hypotheses::line_of;
use crate::loops::{Ends, ExitFrame};
use crate::tokens::{self, Met, Unused};

/// A token that every path leaves where the paths meet.
#[derive(Clone)]
pub struct Leaving {
    /// The name its field or its state prints with.
    pub name: Name,
    /// The token as a message writes it.
    pub text: String,
    /// Its type, in the scope around the `match` or the loop.
    pub ty: Value,
    /// For a token a loop captures: its path in the scope around the loop.
    pub path: Option<(Lvl, Vec<(u32, Name)>)>,
}

impl Leaving {
    /// What the binder of the field or of the state writes: `tracked` on a
    /// type whose class alone does not say so (`lang.md` 1.2).
    pub fn written(&self, ctx: &Ctx) -> Elab<Written> {
        Ok(match crate::roles::class_here(ctx, &self.ty)? {
            Class4::Tracked => Written::None,
            _ => Written::Tracked,
        })
    }

    fn of(ctx: &Ctx, token: &Unused, ty: Value) -> Leaving {
        Leaving {
            name: token.name(ctx),
            text: token.text.clone(),
            ty,
            path: Some((token.root, token.steps.clone())),
        }
    }
}

/// One place where paths meet, while it is elaborated.
pub enum Meet {
    /// A `match` elaborated once to find what its branches leave.
    Probe(Probe),
    /// A `match` whose branches are held to what the first one leaves.
    Branches(Branches),
    /// A loop that captures tokens.
    Turns(Turns),
}

/// The first walk of a `match`.
pub struct Probe {
    /// The bodies of its branches.
    bodies: Vec<ExprId>,
    /// The depth it stands at: a local at or past it is a branch's own.
    depth: Lvl,
    /// How many uses were noted where it starts.
    from: usize,
    /// The tokens in scope and unused where it starts.
    around: Vec<Unused>,
    /// What the first path that falls through used of the tokens around
    /// the `match`, and the tokens of its own it left.
    first: Option<(Vec<TokenUse>, Vec<Leaving>)>,
}

/// What the first walk of a `match` found.
pub struct Found {
    /// The tokens every branch leaves, in the order of its tuple.
    pub leaving: Vec<Leaving>,
    /// The tokens around the `match` that some branch uses.
    pub used: Vec<Unused>,
}

/// A `match` whose branches leave the same tokens.
pub struct Branches {
    /// The bodies of its branches.
    bodies: Vec<ExprId>,
    /// The depth it stands at.
    depth: Lvl,
    /// How many uses were noted where it starts.
    from: usize,
    /// What the first walk found.
    found: Found,
    /// The locals and twins its branches change, which leave in the same
    /// tuple (`lang.md` 2.7).
    carried: Vec<crate::loops::Carried>,
    /// Whether the branches give a tuple: there is something to leave in.
    wraps: bool,
    /// Where the first path that fell through ends, and what it used.
    first: Option<(Loc, Vec<TokenUse>)>,
}

/// A loop that captures tokens: what its exits told so far.
pub struct Turns {
    /// For each captured token, the first exit whose value took it.
    took: Vec<Option<Loc>>,
}

/// Whether a `match` here may have tokens to leave: some are in scope.
pub fn tokens_around(ctx: &mut Ctx) -> Elab<bool> {
    Ok(!tokens::unused(ctx)?.is_empty())
}

/// Starts the first walk of a `match` with those branch bodies.
pub fn start_probe(ctx: &mut Ctx, bodies: Vec<ExprId>) -> Elab<()> {
    let around = tokens::unused(ctx)?;
    let probe = Probe {
        bodies,
        depth: ctx.depth(),
        from: ctx.token_uses_len(),
        around,
        first: None,
    };
    ctx.meets().push(Meet::Probe(probe));
    Ok(())
}

/// Ends the first walk, before it is undone: the tokens the branches leave
/// are the ones of its own the first path left, and each token around the
/// `match` that some path used and the first one did not.
pub fn end_probe(ctx: &mut Ctx) -> Option<Found> {
    let Some(Meet::Probe(probe)) = ctx.meets().pop() else {
        return None;
    };
    let any: Vec<TokenUse> = ctx
        .token_uses()
        .iter()
        .skip(probe.from)
        .filter(|used| used.root < probe.depth)
        .cloned()
        .collect();
    let used: Vec<Unused> = probe
        .around
        .into_iter()
        .filter(|token| {
            let fields = token.fields();
            any.iter().any(|one| one.covers(token.root, &fields))
        })
        .collect();
    let mut leaving = Vec::new();
    if let Some((first, left)) = probe.first {
        leaving = left;
        for token in &used {
            let fields = token.fields();
            if !first.iter().any(|one| one.covers(token.root, &fields)) {
                leaving.push(Leaving::of(ctx, token, token.ty.clone()));
            }
        }
    }
    Some(Found { leaving, used })
}

/// Starts the walk of a `match` whose branches are held to what the first
/// walk found. `wraps` says whether they give a tuple.
pub fn start_branches(
    ctx: &mut Ctx,
    bodies: Vec<ExprId>,
    found: Found,
    carried: Vec<crate::loops::Carried>,
    wraps: bool,
) {
    let branches = Branches {
        bodies,
        depth: ctx.depth(),
        from: ctx.token_uses_len(),
        found,
        carried,
        wraps,
        first: None,
    };
    ctx.meets().push(Meet::Branches(branches));
}

/// Ends that walk.
pub fn end_branches(ctx: &mut Ctx) {
    ctx.meets().pop();
}

/// Starts the body of a loop that captures that many tokens.
pub fn start_turns(ctx: &mut Ctx, tokens: usize) -> usize {
    ctx.meets().push(Meet::Turns(Turns {
        took: vec![None; tokens],
    }));
    ctx.meets().len().saturating_sub(1)
}

/// Ends the body of the loop: for each captured token, the first exit
/// whose value took it.
pub fn end_turns(ctx: &mut Ctx) -> Vec<Option<Loc>> {
    match ctx.meets().pop() {
        Some(Meet::Turns(turns)) => turns.took,
        _ => Vec::new(),
    }
}

/// Enters the body of a branch of a `match` that is held to what its
/// branches leave: each expression in tail position of the body is the end
/// of a path. `expected` is what the branch gives. True when a frame was
/// entered, which [`leave_path`] leaves.
pub fn enter_path(ctx: &mut Ctx, body: Option<ExprId>, expected: &Value) -> Elab<bool> {
    let Some(body) = body else {
        return Ok(false);
    };
    let listed = |meet: &Meet| match meet {
        Meet::Probe(probe) => probe.bodies.contains(&body),
        Meet::Branches(branches) => branches.bodies.contains(&body),
        Meet::Turns(_) => false,
    };
    let Some(at) = ctx.meets().iter().rposition(listed) else {
        return Ok(false);
    };
    let (wraps, carried, tokens) = match ctx.meets().get(at) {
        Some(Meet::Branches(branches)) => (
            branches.wraps,
            branches.carried.clone(),
            branches.found.leaving.clone(),
        ),
        _ => (false, Vec::new(), Vec::new()),
    };
    // The value of the branch is the first field of the tuple it gives.
    let result = match wraps {
        false => expected.clone(),
        true => {
            let Value::TupleTy(fields, _) = ctx.force(expected)? else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let first = ctx
                .cx()
                .store()
                .telescope(fields.telescope)
                .and_then(|list| list.first().map(|binder| binder.ty))
                .ok_or(ElabError::Core(CoreError::BadId))?;
            ctx.eval_in(&fields.env, first)?
        }
    };
    let leaves = crate::loops::exit_leaves(ctx, body);
    let back = vec![true; tokens.len()];
    let self_level = ctx.depth();
    ctx.exit_frames().push(ExitFrame::of_path(
        self_level,
        Ends {
            wraps,
            leaves,
            result,
            tuple: expected.clone(),
        },
        carried,
        (tokens, back),
        at,
    ));
    Ok(true)
}

/// Leaves the body of a branch that [`enter_path`] entered.
pub fn leave_path(ctx: &mut Ctx) {
    ctx.exit_frames().pop();
}

/// What an exit of a loop holds of each captured token before its value is
/// made: whether a token of that type is in scope. The end of a branch
/// needs nothing of it.
pub fn before_value(ctx: &mut Ctx, frame: &ExitFrame) -> Elab<Vec<bool>> {
    let Some(Meet::Turns(_)) = frame.meet.and_then(|at| ctx.meets().get(at)) else {
        return Ok(Vec::new());
    };
    let mut held = Vec::with_capacity(frame.tokens.len());
    for token in &frame.tokens {
        held.push(tokens::holds(ctx, &token.ty)?);
    }
    Ok(held)
}

/// The end of a path, once its value is made: the tokens it gives beside
/// that value, in the order of the frame, each asked of the tokens in
/// scope (`lang.md` 4.6). A path that leaves another set is LUS4023.
pub fn after_value(
    ctx: &mut Ctx,
    frame: &ExitFrame,
    before: &[bool],
    origin: Origin,
) -> Elab<Vec<TermId>> {
    let Some(at) = frame.meet else {
        return Ok(Vec::new());
    };
    match ctx.meets().get(at) {
        Some(Meet::Probe(_)) => {
            end_of_probed_path(ctx, at)?;
            Ok(Vec::new())
        }
        Some(Meet::Branches(_)) => end_of_branch(ctx, at, origin),
        Some(Meet::Turns(_)) => exit_of_loop(ctx, frame, at, before, origin),
        None => Ok(Vec::new()),
    }
}

/// The end of a path in the first walk of a `match`: the first one says
/// what it used and what it left.
fn end_of_probed_path(ctx: &mut Ctx, at: usize) -> Elab<()> {
    let Some(Meet::Probe(probe)) = ctx.meets().get(at) else {
        return Ok(());
    };
    if probe.first.is_some() {
        return Ok(());
    }
    let (depth, from) = (probe.depth, probe.from);
    let used: Vec<TokenUse> = ctx
        .token_uses()
        .iter()
        .skip(from)
        .filter(|used| used.root < depth)
        .cloned()
        .collect();
    let mut left = Vec::new();
    for token in tokens::unused(ctx)? {
        if token.root < depth {
            continue;
        }
        // A type that names what only the branch has is no type outside
        // it: the walk that holds the branches to this says so.
        if let Some(ty) = crate::block::settled(ctx, &token.ty, depth, 0)? {
            let mut one = Leaving::of(ctx, &token, ty);
            one.path = None;
            left.push(one);
        }
    }
    if let Some(Meet::Probe(probe)) = ctx.meets().get_mut(at) {
        probe.first = Some((used, left));
    }
    Ok(())
}

/// The end of a branch: each token the first branch left is asked here,
/// and nothing else is left.
fn end_of_branch(ctx: &mut Ctx, at: usize, origin: Origin) -> Elab<Vec<TermId>> {
    let Some(Meet::Branches(branches)) = ctx.meets().get(at) else {
        return Ok(Vec::new());
    };
    let (depth, from) = (branches.depth, branches.from);
    let leaving = branches.found.leaving.clone();
    let used = branches.found.used.clone();
    let first = branches.first.clone();
    let here = ctx.loc(origin);
    let mut terms = Vec::with_capacity(leaving.len());
    for token in &leaving {
        match tokens::meet(ctx, &token.text, &token.ty, origin)? {
            Met::Found(term) => terms.push(term),
            Met::Gone(went) => return Err(branch_leaves_less(ctx, here, token, &first, &went)),
        }
    }
    for token in tokens::unused(ctx)? {
        let fields = token.fields();
        if token.root >= depth {
            // A token of the branch that the first branch does not leave
            // has nowhere to go, which is the usage error of the end of a
            // block (`lang.md` 2.7). One whose type names the branch could
            // not leave it as a token anyway.
            if crate::block::settled(ctx, &token.ty, depth, 0)?.is_none() {
                return Err(names_the_branch(ctx, here, &token));
            }
            continue;
        }
        let shared = used
            .iter()
            .any(|one| one.root == token.root && one.fields() == fields);
        if let (true, Some((loc, uses))) = (shared, &first) {
            let went = tokens::went_texts(ctx, &token, uses);
            return Err(branch_leaves_more(ctx, here, &token, *loc, &went));
        }
    }
    if first.is_none() {
        let uses: Vec<TokenUse> = ctx.token_uses().iter().skip(from).cloned().collect();
        if let Some(Meet::Branches(branches)) = ctx.meets().get_mut(at) {
            branches.first = Some((here, uses));
        }
    }
    Ok(terms)
}

/// An exit of a loop: a captured token that the value of the loop did not
/// take has the type it had at the entry, and every exit takes the same
/// ones (`lang.md` 2.14). It gives the tokens the exit gives back.
fn exit_of_loop(
    ctx: &mut Ctx,
    frame: &ExitFrame,
    at: usize,
    before: &[bool],
    origin: Origin,
) -> Elab<Vec<TermId>> {
    let here = ctx.loc(origin);
    let mut terms = Vec::new();
    for (number, token) in frame.tokens.iter().enumerate() {
        let back = frame.back.get(number).copied().unwrap_or(false);
        let held_before = before.get(number).copied().unwrap_or(false);
        if !held_before {
            // The body used it up or left it with another type.
            let went = match tokens::meet(ctx, &token.text, &token.ty, origin)? {
                Met::Gone(went) => went,
                Met::Found(_) => Vec::new(),
            };
            return Err(not_as_found(ctx, here, token, "exit", &went));
        }
        let held_after = tokens::holds(ctx, &token.ty)?;
        match (back, held_after) {
            (true, true) => match tokens::meet(ctx, &token.text, &token.ty, origin)? {
                Met::Found(term) => terms.push(term),
                Met::Gone(went) => return Err(not_as_found(ctx, here, token, "exit", &went)),
            },
            // The value of the loop took it: no exit gives it back, and the
            // loop is elaborated again with that known. What stands here
            // meanwhile is never read.
            (true, false) => {
                if let Some(Meet::Turns(turns)) = ctx.meets().get_mut(at)
                    && let Some(slot) = turns.took.get_mut(number)
                    && slot.is_none()
                {
                    *slot = Some(here);
                }
                terms.push(ctx.fresh_meta(&token.ty, origin)?.0);
            }
            (false, false) => {}
            (false, true) => {
                let took = frame.took.get(number).copied().flatten();
                return Err(exits_differ(ctx, here, token, took));
            }
        }
    }
    Ok(terms)
}

/// A `self` of a loop: each captured token is asked there with the type it
/// had at the entry (`lang.md` 2.14).
pub fn at_self(ctx: &mut Ctx, token: &Leaving, origin: Origin) -> Elab<TermId> {
    match tokens::meet(ctx, &token.text, &token.ty, origin)? {
        Met::Found(term) => Ok(term),
        Met::Gone(went) => {
            let here = ctx.loc(origin);
            Err(not_as_found(ctx, here, token, "`self`", &went))
        }
    }
}

// ---- the errors ----------------------------------------------------------------

/// LUS4023, with the token and its type.
fn differ(ctx: &mut Ctx, at: Loc, message: String, text: &str, ty: &Value) -> Diagnostic {
    let ty = tokens::type_text(ctx, ty);
    Diagnostic::new(codes::TOKENS_DIFFER_WHERE_PATHS_MEET, at, message)
        .with_data("token", Data::str(text))
        .with_data("type", Data::str(ty))
}

/// Where each token went, after a message.
fn after_colon(went: &[String]) -> String {
    match went.is_empty() {
        true => String::new(),
        false => format!(": {}", went.join(", ")),
    }
}

/// A branch that does not leave a token the first branch leaves.
fn branch_leaves_less(
    ctx: &mut Ctx,
    at: Loc,
    token: &Leaving,
    first: &Option<(Loc, Vec<TokenUse>)>,
    went: &[String],
) -> ElabError {
    let ty = tokens::type_text(ctx, &token.ty);
    let text = &token.text;
    let tail = after_colon(went);
    let Some((loc, _)) = first else {
        let message = format!("this branch does not leave `{text}`, a `{ty}`{tail}");
        return ElabError::of(differ(ctx, at, message, text, &token.ty));
    };
    let line = line_of(ctx, *loc);
    let message = format!(
        "this branch does not leave `{text}`, a `{ty}`, which the branch that ends at line {line} leaves{tail}"
    );
    let mut diagnostic = differ(ctx, at, message, text, &token.ty)
        .with_data("leaves", Data::str(format!("line {line}")));
    if !went.is_empty() {
        diagnostic = diagnostic.with_data(
            "went",
            Data::List(went.iter().cloned().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic.with_note(*loc, format!("this branch leaves `{text}`")))
}

/// A branch that leaves a token the first branch does not leave.
fn branch_leaves_more(
    ctx: &mut Ctx,
    at: Loc,
    token: &Unused,
    first: Loc,
    went: &[String],
) -> ElabError {
    let ty = tokens::type_text(ctx, &token.ty);
    let text = &token.text;
    let line = line_of(ctx, first);
    let tail = after_colon(went);
    let message = format!(
        "this branch leaves `{text}`, a `{ty}`, which the branch that ends at line {line} does not leave{tail}"
    );
    let mut diagnostic =
        differ(ctx, at, message, text, &token.ty).with_data("leaves", Data::str("here"));
    if !went.is_empty() {
        diagnostic = diagnostic.with_data(
            "went",
            Data::List(went.iter().cloned().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic.with_note(first, format!("this branch does not leave `{text}`")))
}

/// A token whose type names what only its branch has.
fn names_the_branch(ctx: &mut Ctx, at: Loc, token: &Unused) -> ElabError {
    let ty = tokens::type_text(ctx, &token.ty);
    let text = &token.text;
    let message = format!(
        "`{text}`, a `{ty}`, does not leave this branch: its type names what only the branch has: give it in the value of the branch"
    );
    ElabError::of(
        differ(ctx, at, message, text, &token.ty)
            .with_data("fix", Data::str("give it in the value of the branch")),
    )
}

/// A captured token that a `self` or an exit does not leave as the loop
/// found it.
fn not_as_found(ctx: &mut Ctx, at: Loc, token: &Leaving, what: &str, went: &[String]) -> ElabError {
    let ty = tokens::type_text(ctx, &token.ty);
    let text = &token.text;
    let tail = after_colon(went);
    let message = format!(
        "this {what} does not leave `{text}`, a `{ty}`, as the loop found it{tail}: carry it as a state"
    );
    let mut diagnostic = differ(ctx, at, message, text, &token.ty);
    if !went.is_empty() {
        diagnostic = diagnostic.with_data(
            "went",
            Data::List(went.iter().cloned().map(Data::Str).collect()),
        );
    }
    ElabError::of(diagnostic.with_data("fix", Data::str("carry it as a state")))
}

/// Two exits of a loop, of which one takes a captured token in the value
/// of the loop and this one does not.
fn exits_differ(ctx: &mut Ctx, at: Loc, token: &Leaving, took: Option<Loc>) -> ElabError {
    let ty = tokens::type_text(ctx, &token.ty);
    let text = &token.text;
    let Some(took) = took else {
        let message = format!(
            "this exit leaves `{text}`, a `{ty}`, which another exit takes in the value of the loop: every exit takes the same tokens"
        );
        return ElabError::of(differ(ctx, at, message, text, &token.ty));
    };
    let line = line_of(ctx, took);
    let message = format!(
        "this exit leaves `{text}`, a `{ty}`, which the exit at line {line} takes in the value of the loop: every exit takes the same tokens"
    );
    ElabError::of(
        differ(ctx, at, message, text, &token.ty)
            .with_data("takes", Data::str(format!("line {line}")))
            .with_note(took, format!("this exit takes `{text}`")),
    )
}
