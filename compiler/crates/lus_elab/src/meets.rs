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
//!
//! A token that the branches leave with different contents is one token.
//! Where the scrutinee is a variable that each branch refines, its content after the `match`
//! is the `match` of the scrutinee over what each branch left, written in
//! the type of the token, so a later `match` on the same scrutinee reads it
//! back. Anywhere else the content is an erased field of the tuple, which
//! the type of the token names, and where every branch left the cell full
//! the field is the value in it and the content `.Initialized` of the field.

use lus_core::class::Class4;
use lus_core::value::{Elim, Head, Spine, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_syntax::ast::ExprId;
use lus_term::error::CoreError;
use lus_term::ids::{Lvl, MetaId, Name, Origin, TermId};
use lus_term::library::Known;
use lus_term::term::Written;

use crate::ctx::{Ctx, TokenUse};
use crate::error::{Elab, ElabError};
use crate::hypotheses::line_of;
use crate::loops::{Ends, ExitFrame};
use crate::tokens::{self, Met, Unused};

/// A token that every path leaves where the paths meet.
#[derive(Clone)]
pub struct Leaving<'r> {
    /// The name its field or its state prints with.
    pub name: Name,
    /// The token as a message writes it.
    pub text: String,
    /// Its type, in the scope around the `match` or the loop.
    pub ty: Value<'r>,
    /// For a token a loop captures: its path in the scope around the loop.
    pub path: Option<(Lvl, Vec<(u32, Name)>)>,
    /// The contents in its type that the branches leave different: each is
    /// a field of the tuple too, which every branch gives as it left it
    /// (`lang.md` 2.6).
    pub open: Vec<Open<'r>>,
}

/// A content in the type of a token that the branches of a `match` leave
/// different (`lang.md` 2.6).
#[derive(Clone)]
pub struct Open<'r> {
    /// Which argument of the type former it is.
    pub arg: usize,
    /// The name of that argument.
    pub name: Name,
    /// Its type, in the scope around the `match`.
    pub ty: Value<'r>,
    /// The branches that left another content than the first one did, by
    /// their place among the branches, each with what it left. `None` for
    /// a content that names what only its branch has.
    pub left: Vec<(usize, Option<Value<'r>>)>,
    /// Whether a branch ends twice with two contents: an exit inside it
    /// leaves another one than its last expression.
    pub mixed: bool,
    /// Where every branch left the cell full and the content is no `match`
    /// of the scrutinee: `.Initialized` and the type of the cell. The field of the
    /// tuple is then the value in the cell, and the content stays `.Initialized`
    /// of it (`lang.md` 2.6).
    pub init: Option<(lus_term::ids::CtorId, Value<'r>)>,
    /// For the trace of a `Host` that stays a field: `append` and the type
    /// of the events, and the trace in scope where the `match` starts. The
    /// field is then what the branch did, and the trace after the `match`
    /// is `append` of it and that one (`lang.md` 2.6, 4.2).
    pub trace: Option<(Value<'r>, Value<'r>, Value<'r>)>,
}

impl<'r> Leaving<'r> {
    /// What the binder of the field or of the state writes: `tracked` on a
    /// type whose class alone does not say so (`lang.md` 1.2).
    ///
    /// # Cost
    ///
    /// One [`crate::roles::class_here`] of the type of the token: the class of
    /// a type, read under the types of the scope.
    pub fn written(&self, ctx: &Ctx<'_, 'r>) -> Elab<'r, Written> {
        Ok(match crate::roles::class_here(ctx, &self.ty)? {
            Class4::Tracked => Written::None,
            _ => Written::Tracked,
        })
    }

    fn of(ctx: &Ctx<'_, 'r>, token: &Unused<'r>, ty: Value<'r>) -> Leaving<'r> {
        Leaving {
            name: token.name(ctx),
            text: token.text.clone(),
            ty,
            path: Some((token.root, token.steps.clone())),
            open: Vec::new(),
        }
    }

    /// The type of the token with each content that differs read from
    /// `contents`, in order.
    ///
    /// # Cost
    ///
    /// Linear in the arguments of the type of the token: it copies them into a
    /// new list and writes each content that differs. A trace of a `Host`
    /// that stays a field is one call of `append` more.
    ///
    /// # Called by
    ///
    /// `crate::loops::carried_tuple`, [`ask_leaving`].
    pub fn with_contents(&self, ctx: &Ctx<'_, 'r>, contents: &[Value<'r>]) -> Elab<'r, Value<'r>> {
        let Value::Rigid(head, spine) = &self.ty else {
            return Ok(self.ty);
        };
        let [Elim::App(args)] = spine.as_slice() else {
            return Ok(self.ty);
        };
        let mut args = args.to_vec();
        for (open, content) in self.open.iter().zip(contents) {
            if let Some(slot) = args.get_mut(open.arg) {
                *slot = match (&open.init, &open.trace) {
                    (Some((init, elem)), _) => lus_core::make::ctor_value(
                        ctx.cx(),
                        *init,
                        ctx.cx().region().run([*elem, *content]),
                    ),
                    (None, Some((append, item, before))) => lus_core::eval::apply(
                        ctx.cx(),
                        *append,
                        ctx.cx().region().run([*item, *content, *before]),
                    )?,
                    (None, None) => *content,
                };
            }
        }
        Ok(Value::Rigid(
            *head,
            Spine::one(Elim::App(ctx.cx().region().run(args))),
        ))
    }
}

/// One place where paths meet, while it is elaborated.
pub enum Meet<'r> {
    /// A `match` elaborated once to find what its branches leave.
    Probe(Probe<'r>),
    /// A `match` whose branches are held to what the first one leaves.
    Branches(Branches<'r>),
    /// A loop that captures tokens.
    Turns(Turns),
}

/// The first walk of a `match`.
///
/// # Invariants
///
/// `open` and `ends_around` have one entry for each token of `around`, in its
/// order. `ends_left` has one entry for each token of the first path's `left`
/// once that path is found. `branch` is the place of the branch being
/// elaborated among the `entered` ones.
pub struct Probe<'r> {
    /// The bodies of its branches.
    bodies: Vec<ExprId>,
    /// The depth it stands at: a local at or past it is a branch's own.
    depth: Lvl,
    /// How many uses were noted where it starts.
    from: usize,
    /// The tokens in scope and unused where it starts.
    around: Vec<Unused<'r>>,
    /// What the first path that falls through used of the tokens around
    /// the `match`, and the tokens of its own it left.
    first: Option<(Vec<TokenUse>, Vec<Leaving<'r>>)>,
    /// For each token around the `match`, the contents in its type that a
    /// later path left different.
    open: Vec<Vec<Open<'r>>>,
    /// How many branches were entered, and which one is being elaborated.
    entered: usize,
    branch: usize,
    /// For each token around the `match`, and for each one the first path
    /// left: the branches that ended holding it, and whether each held it
    /// as the first path left it.
    ends_around: Vec<Vec<(usize, bool)>>,
    ends_left: Vec<Vec<(usize, bool)>>,
    /// The tokens around the `match` that a path after the first one ended
    /// holding, by their local and fields.
    held_later: Vec<(Lvl, Vec<u32>)>,
    /// Whether a path ended holding a token of its own whose type names
    /// what only its branch has.
    names_a_branch: bool,
    /// The trace of the one `Host` in scope where it starts.
    trace: Option<Value<'r>>,
}

/// What the first walk of a `match` found.
pub struct Found<'r> {
    /// The tokens every branch leaves, in the order of its tuple.
    pub leaving: Vec<Leaving<'r>>,
    /// The tokens around the `match` that some branch uses.
    pub used: Vec<Unused<'r>>,
    /// How many branches it has.
    pub branches: usize,
    /// Whether the ends of the branches, held to what they leave, find
    /// nothing wrong: no path ends holding a token of its own whose type
    /// names its branch, and none after the first one ends holding a token
    /// around the `match` that a path used.
    pub quiet: bool,
    /// The trace of the one `Host` in scope where the `match` starts.
    pub trace: Option<Value<'r>>,
}

/// A `match` whose branches leave the same tokens.
pub struct Branches<'r> {
    /// The bodies of its branches.
    bodies: Vec<ExprId>,
    /// The depth it stands at.
    depth: Lvl,
    /// How many uses were noted where it starts.
    from: usize,
    /// What the first walk found.
    found: Found<'r>,
    /// The locals its branches change, which leave in the same tuple
    /// (`lang.md` 2.7).
    carried: Vec<crate::loops::Carried<'r>>,
    /// Whether the branches give a tuple: there is something to leave in.
    wraps: bool,
    /// Where the first path that fell through ends, and what it used.
    first: Option<(Loc, Vec<TokenUse>)>,
    /// Whether paths meet here: a `match` the program wrote. A block is a
    /// `match` of one branch (`lang.md` 2.7), and a `match` the checker
    /// wrote, as the step of an async function matches on its state
    /// (`lang.md` 2.5), holds a path of the program alone.
    meet: bool,
}

/// A loop that captures tokens: what its exits told so far.
///
/// # Invariants
///
/// `took` has one entry for each token the loop captured, in the order of the
/// loop's frame.
pub struct Turns {
    /// For each captured token, the first exit whose value took it.
    took: Vec<Option<Loc>>,
}

/// Whether a `match` here may have tokens to leave: some are in scope.
///
/// # Cost
///
/// One [`crate::tokens::unused`]: a scan of the locals in scope for tokens,
/// with a text and a type for each one found, only to ask whether the list is
/// empty.
///
/// # Called by
///
/// `crate::block::match_changes`.
pub fn tokens_around<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, bool> {
    Ok(!tokens::unused(ctx)?.is_empty())
}

/// Starts the first walk of a `match` with those branch bodies.
///
/// # Cost
///
/// One [`crate::tokens::unused`] (a scan of the locals in scope for tokens) and
/// a few lists the size of the tokens found.
///
/// # Called by
///
/// `crate::block::match_walk`.
pub fn start_probe<'r>(ctx: &mut Ctx<'_, 'r>, bodies: Vec<ExprId>) -> Elab<'r, ()> {
    let around = tokens::unused(ctx)?;
    let trace = match trace_of_host(ctx, &around)? {
        Some(trace) => Some(trace),
        None => trace_of_spent_host(ctx)?,
    };
    let probe = Probe {
        trace,
        bodies,
        depth: ctx.depth(),
        from: ctx.token_uses_len(),
        open: vec![Vec::new(); around.len()],
        ends_around: vec![Vec::new(); around.len()],
        ends_left: Vec::new(),
        held_later: Vec::new(),
        names_a_branch: false,
        entered: 0,
        branch: 0,
        around,
        first: None,
    };
    ctx.meets().push(Meet::Probe(probe));
    Ok(())
}

/// Ends the first walk, before it is undone: the tokens the branches leave
/// are the ones of its own the first path left, and each token around the
/// `match` that some path used and the first one did not.
///
/// # Cost
///
/// Copies the uses of tokens noted since the walk began, and for each token
/// around the `match` looks through them for a use that covers it: the tokens
/// around times the uses. It clones each token the branches leave.
///
/// # Called by
///
/// `crate::block::match_walk`.
pub fn end_probe<'r>(ctx: &mut Ctx<'_, 'r>) -> Option<Found<'r>> {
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
    let mut used = Vec::new();
    let mut leaving = Vec::new();
    let first = probe.first;
    if let Some((_, left)) = &first {
        for (token, ends) in left.iter().zip(&probe.ends_left) {
            let mut one = token.clone();
            mark_mixed(&mut one.open, ends);
            leaving.push(one);
        }
    }
    let around = probe.around.into_iter().zip(probe.open);
    for ((token, open), ends) in around.zip(probe.ends_around) {
        let fields = token.fields();
        if !any.iter().any(|one| one.covers(token.root, &fields)) {
            continue;
        }
        let by_first = first
            .as_ref()
            .is_some_and(|(uses, _)| uses.iter().any(|one| one.covers(token.root, &fields)));
        // A token the first path left in scope and another path used leaves
        // the `match` as the first path left it. Where no path falls
        // through, the `match` never returns, as a `match` with no branch
        // does: a token its branches took is owed to no one, and nothing
        // leaves, while each branch has counted what it used (`lang.md`
        // 2.6). What no branch used stays in scope as it was.
        if first.is_some() && !by_first {
            let mut one = Leaving::of(ctx, &token, token.ty);
            one.open = open;
            mark_mixed(&mut one.open, &ends);
            leaving.push(one);
        }
        used.push(token);
    }
    let quiet = !probe.names_a_branch
        && !probe.held_later.iter().any(|(root, fields)| {
            used.iter()
                .any(|one| one.root == *root && one.fields() == *fields)
        });
    Some(Found {
        leaving,
        used,
        branches: probe.entered,
        quiet,
        trace: probe.trace,
    })
}

/// Starts the walk of a `match` whose branches are held to what the first
/// walk found. `wraps` says whether they give a tuple, `meet` whether paths
/// meet there ([`Branches::meet`]).
///
/// # Cost
///
/// Constant: it pushes the walk, which owns what the first one found.
///
/// # Called by
///
/// `crate::block::in_front`.
pub fn start_branches<'r>(
    ctx: &mut Ctx<'_, 'r>,
    bodies: Vec<ExprId>,
    found: Found<'r>,
    carried: Vec<crate::loops::Carried<'r>>,
    (wraps, meet): (bool, bool),
) {
    let branches = Branches {
        bodies,
        depth: ctx.depth(),
        from: ctx.token_uses_len(),
        found,
        carried,
        wraps,
        first: None,
        meet,
    };
    ctx.meets().push(Meet::Branches(branches));
}

/// Ends that walk.
///
/// # Cost
///
/// Constant.
///
/// # Called by
///
/// `crate::block::in_front`.
pub fn end_branches<'r>(ctx: &mut Ctx<'_, 'r>) {
    ctx.meets().pop();
}

/// Starts the body of a loop that captures that many tokens.
///
/// # Cost
///
/// Linear in the tokens the loop captures: one empty slot for each.
///
/// # Called by
///
/// `crate::loops::fix_term`.
pub fn start_turns<'r>(ctx: &mut Ctx<'_, 'r>, tokens: usize) -> usize {
    ctx.meets().push(Meet::Turns(Turns {
        took: vec![None; tokens],
    }));
    ctx.meets().len().saturating_sub(1)
}

/// Ends the body of the loop: for each captured token, the first exit
/// whose value took it.
///
/// # Cost
///
/// Constant: it moves the list out.
///
/// # Called by
///
/// `crate::loops::fix_term`.
pub fn end_turns<'r>(ctx: &mut Ctx<'_, 'r>) -> Vec<Option<Loc>> {
    match ctx.meets().pop() {
        Some(Meet::Turns(turns)) => turns.took,
        _ => Vec::new(),
    }
}

/// Enters the body of a branch of a `match` that is held to what its
/// branches leave: each expression in tail position of the body is the end
/// of a path. `expected` is what the branch gives. True when a frame was
/// entered, which [`leave_path`] leaves.
///
/// # Cost
///
/// Looks for the walk the body belongs to among the places where paths meet,
/// from the innermost: linear in them, each a scan of its branch bodies. On
/// a hit it copies the carried locals and the tokens the branches leave
/// (`found.leaving`, whole), and, when the branches give a tuple, forces the
/// expected type once and evaluates the type of its first field. The ends of
/// the body are listed once and looked up among those of the innermost
/// frame, so a body that frame ends at already pushes nothing. Called once for every branch
/// body of a `match` in front of a statement, and once more for a body that
/// is a block.
///
/// # Called by
///
/// `crate::block::check_block`, `crate::matching::body_of`.
pub fn enter_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    body: Option<ExprId>,
    expected: &Value<'r>,
) -> Elab<'r, bool> {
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
    let leaves = crate::loops::exit_leaves(ctx, body);
    // A body whose ends the path around it ends at already is part of that
    // path: each end gives what it leaves once.
    if ctx
        .exit_frames()
        .last()
        .is_some_and(|frame| frame.ends_at(at, &leaves))
    {
        return Ok(false);
    }
    if let Some(Meet::Probe(probe)) = ctx.meets().get_mut(at) {
        probe.branch = probe.entered;
        probe.entered = probe.entered.saturating_add(1);
    }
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
        false => *expected,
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
    let back = vec![true; tokens.len()];
    let self_level = ctx.depth();
    ctx.exit_frames().push(ExitFrame::of_path(
        self_level,
        Ends {
            wraps,
            leaves,
            result,
            tuple: *expected,
        },
        carried,
        (tokens, back),
        at,
    ));
    Ok(true)
}

/// Leaves the body of a branch that [`enter_path`] entered.
///
/// # Cost
///
/// Constant.
///
/// # Called by
///
/// `crate::block::check_block`, `crate::matching::body_of`.
pub fn leave_path<'r>(ctx: &mut Ctx<'_, 'r>) {
    ctx.exit_frames().pop();
}

/// What an exit of a loop holds of each captured token before its value is
/// made: whether a token of that type is in scope, whole or in the parts
/// that the checker split it into for the value. The end of a branch needs
/// nothing of it. A loop that passes its tokens on to the path around it
/// holds them to the same rule at its exits: the path asks what it leaves
/// only after (`lang.md` 2.14).
///
/// # Cost
///
/// One [`crate::tokens::holds_a_part`] for each captured token: each forces and
/// quotes the type, scans the locals in scope for candidates and asks each of
/// them whether it answers. So an exit costs the tokens captured times a scan
/// of the scope.
///
/// # Called by
///
/// `crate::loops::befores`.
pub fn before_value<'r>(ctx: &mut Ctx<'_, 'r>, frame: &ExitFrame<'r>) -> Elab<'r, Vec<bool>> {
    let turns = matches!(
        frame.meet.and_then(|at| ctx.meets().get(at)),
        Some(Meet::Turns(_))
    );
    if !turns && !frame.passes_on {
        return Ok(Vec::new());
    }
    let mut held = Vec::with_capacity(frame.tokens.len());
    for token in &frame.tokens {
        // A `Host` a state carried is asked at the exit by its trace, which
        // the loop changed: whether it is held is what that ask finds.
        let traced = token.open.iter().any(|open| open.trace.is_some());
        held.push(traced || tokens::holds_a_part(ctx, &token.ty)?);
    }
    Ok(held)
}

/// The end of a path, once its value is made: the tokens it gives beside
/// that value, in the order of the frame, each asked of the tokens in
/// scope (`lang.md` 4.6). A path that leaves another set is LUS4023.
///
/// # Cost
///
/// Depends on the place where paths meet the end stands at. In the first walk
/// of a `match`, for each token around it and each one the first path left
/// ([`held_at_this_end`]: one [`crate::tokens::holds`] and one scan of the
/// scope for tokens in [`contents_that_differ`]) and one more scan for what is
/// still held: a square of the tokens over the locals, at every path end. In
/// a branch held to the first walk, one ask for each token left
/// ([`ask_leaving`]: fresh unknowns, a scan of the scope, one
/// [`Ctx::attempt`] of an equation, one [`crate::tokens::meet`]) and one scan
/// of the scope for what is left over. At the exit of a loop, one
/// [`crate::tokens::meet`] and one [`crate::tokens::holds_a_part`] for each
/// captured token.
///
/// # Called by
///
/// `crate::loops::ends`.
pub fn after_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    frame: &ExitFrame<'r>,
    (before, made): (&[bool], &[bool]),
    holds: bool,
    origin: Origin,
) -> Elab<'r, Vec<TermId>> {
    let Some(at) = frame.meet else {
        if frame.passes_on {
            passed_on_as_found(ctx, frame, (before, made), holds, origin)?;
        }
        return Ok(Vec::new());
    };
    match ctx.meets().get(at) {
        Some(Meet::Probe(_)) => {
            end_of_probed_path(ctx, at)?;
            Ok(Vec::new())
        }
        Some(Meet::Branches(_)) => end_of_branch(ctx, at, origin),
        Some(Meet::Turns(_)) => exit_of_loop(ctx, frame, at, before, holds, origin),
        None => Ok(Vec::new()),
    }
}

/// The end of a path in the first walk of a `match`: the first one says
/// what it used and what it left.
fn end_of_probed_path<'r>(ctx: &mut Ctx<'_, 'r>, at: usize) -> Elab<'r, ()> {
    let Some(Meet::Probe(probe)) = ctx.meets().get(at) else {
        return Ok(());
    };
    let (depth, from, branch) = (probe.depth, probe.from, probe.branch);
    mend_variants(ctx, depth, Origin::CHECKER)?;
    let Some(Meet::Probe(probe)) = ctx.meets().get(at) else {
        return Ok(());
    };
    let trace = probe.trace;
    // A token that a path holds with another content than the first path
    // left is the same token, and the content is what differs
    // (`lang.md` 2.6).
    let around: Vec<Value> = probe.around.iter().map(|one| one.ty).collect();
    let left: Option<Vec<Value>> = probe
        .first
        .as_ref()
        .map(|(_, left)| left.iter().map(|one| one.ty).collect());
    for (number, ty) in around.iter().enumerate() {
        let Some((as_first, open)) = held_at_this_end(ctx, ty, depth, branch)? else {
            continue;
        };
        if let Some(Meet::Probe(probe)) = ctx.meets().get_mut(at) {
            if let Some(slot) = probe.open.get_mut(number) {
                add_open(slot, open);
            }
            if let Some(ends) = probe.ends_around.get_mut(number) {
                ends.push((branch, as_first));
            }
        }
    }
    if let Some(left) = left {
        for (number, ty) in left.iter().enumerate() {
            let Some((as_first, open)) = held_at_this_end(ctx, ty, depth, branch)? else {
                continue;
            };
            if let Some(Meet::Probe(probe)) = ctx.meets().get_mut(at) {
                if let Some((_, left)) = &mut probe.first
                    && let Some(one) = left.get_mut(number)
                {
                    add_open(&mut one.open, open);
                }
                if let Some(ends) = probe.ends_left.get_mut(number) {
                    ends.push((branch, as_first));
                }
            }
        }
        // What [`end_of_branch`] refuses here: a token around the `match`
        // still held that another path used, and one of the branch's own
        // whose type names the branch. The walk notes it and goes on.
        let mut held = Vec::new();
        let mut names = false;
        for token in tokens::unused(ctx)? {
            if token.root < depth {
                held.push((token.root, token.fields()));
            } else if crate::block::settled(ctx, &token.ty, depth, 0)?.is_none() {
                names = true;
            }
        }
        if let Some(Meet::Probe(probe)) = ctx.meets().get_mut(at) {
            probe.held_later.extend(held);
            probe.names_a_branch |= names;
        }
        return Ok(());
    }
    let used: Vec<TokenUse> = ctx
        .token_uses()
        .iter()
        .skip(from)
        .filter(|used| used.root < depth)
        .cloned()
        .collect();
    let mut left = Vec::new();
    let mut names = false;
    for token in tokens::unused(ctx)? {
        if token.root < depth {
            continue;
        }
        // A type that names what only the branch has is no type outside
        // it: the walk that holds the branches to this says so. A `Host`
        // leaves at the trace the `match` started with, and what the branch
        // did is a field of its value (`lang.md` 2.6, 4.2).
        match crate::block::settled(ctx, &token.ty, depth, 0)? {
            Some(ty) => {
                let mut one = Leaving::of(ctx, &token, ty);
                one.path = None;
                left.push(one);
            }
            None => match host_at_start(ctx, &token, trace.as_ref(), branch)? {
                Some(one) => left.push(one),
                None => names = true,
            },
        }
    }
    if let Some(Meet::Probe(probe)) = ctx.meets().get_mut(at) {
        probe.names_a_branch |= names;
        probe.ends_left = vec![vec![(branch, true)]; left.len()];
        probe.first = Some((used, left));
    }
    Ok(())
}

/// How the end of a path holds a token of that type: as it is asked, or
/// with other contents, which are given with the branch that left them.
/// `None` when the path does not hold it.
fn held_at_this_end<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    depth: Lvl,
    branch: usize,
) -> Elab<'r, Option<(bool, Vec<Open<'r>>)>> {
    if tokens::holds(ctx, ty)? {
        return Ok(Some((true, Vec::new())));
    }
    let mut open = Vec::new();
    for (mut one, content) in contents_that_differ(ctx, ty)? {
        let content = crate::block::settled(ctx, &content, depth, 0)?;
        one.left.push((branch, content));
        open.push(one);
    }
    Ok(match open.is_empty() {
        true => None,
        false => Some((false, open)),
    })
}

/// Says of the contents of a token whether a branch ended twice, once
/// with another content than the first path left.
fn mark_mixed<'r>(open: &mut [Open<'r>], ends: &[(usize, bool)]) {
    let mixed = ends.iter().enumerate().any(|(at, (branch, as_first))| {
        ends.iter()
            .skip(at + 1)
            .any(|(other, other_as_first)| other == branch && !(*as_first && *other_as_first))
    });
    for one in open {
        one.mixed = mixed;
    }
}

/// Where the scrutinee of a `match` is a variable, a content that its
/// branches leave different is, after it, the `match` of the scrutinee
/// over what each branch left (`lang.md` 2.6): the type of the token says
/// so, and a later `match` on the same scrutinee reads it back. Where every
/// branch left the cell full, the content is `.Initialized` of the `match` of the
/// values, and where the scrutinee is no variable, `.Initialized` of a field of the
/// tuple of the `match` that holds the value. Any other content stays a
/// field of the tuple.
///
/// # Cost
///
/// For each token the branches leave with contents that differ, and for each
/// such content: one [`Ctx::checkpoint`] (a copy of the context that also
/// drops the caches of the core), one [`init_of_each`], and one elaboration of
/// the `match` of the source over what each branch left
/// ([`crate::matching::run`], after inferring the scrutinee again), with one
/// quote of a content for each branch; a failure is one [`Ctx::rewind`]. So a
/// `match` in front of a statement costs a re-elaboration of its patterns for
/// each differing content of each token.
///
/// # Called by
///
/// `crate::block::in_front`.
pub fn contents_by_branch<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: ExprId,
    found: &mut Found<'r>,
) -> Elab<'r, ()> {
    let lus_syntax::ast::Expr::Match {
        scrutinee,
        branches,
    } = ctx.expr(block)
    else {
        return Ok(());
    };
    // Only a variable that a branch refines reads the content back: a
    // catch-all refines nothing, and neither does a branch on a path or on
    // a name that stands for another value.
    let refines = crate::matching::cases_of(ctx, branches).iter().all(|case| {
        let (pat, _) = crate::matching::without_as(ctx, case.pat);
        !matches!(
            ctx.pat(pat),
            lus_syntax::ast::Pat::Name(_) | lus_syntax::ast::Pat::Wildcard
        )
    });
    let before = found.trace;
    for token in found.leaving.iter_mut() {
        let written = token
            .open
            .iter()
            .all(|open| !open.mixed && open.left.iter().all(|(_, content)| content.is_some()));
        if token.open.is_empty() {
            continue;
        }
        if !written {
            // A trace a branch left that names what only the branch has is
            // no content of the type after the `match`: it stays a field,
            // what the branch did, behind the trace the `match` started
            // with (`lang.md` 2.6, 4.2).
            let ty = token.ty;
            for open in token.open.iter_mut() {
                if open.trace.is_none() {
                    open.trace = trace_field(ctx, &ty, open, before.as_ref())?;
                }
            }
            continue;
        }
        let Value::Rigid(_, spine) = &token.ty else {
            continue;
        };
        let [Elim::App(args)] = spine.as_slice() else {
            continue;
        };
        let args = args.to_vec();
        let mut contents = Vec::with_capacity(token.open.len());
        let mut fields = Vec::with_capacity(token.open.len());
        for open in &token.open {
            let Some(first) = args.get(open.arg) else {
                break;
            };
            // The trace of a `Host` is a field whatever the scrutinee, what
            // each branch did, found with its proof: a `match` of the
            // scrutinee over the traces would hold only where a branch's
            // trace and the `match` convert under what the branch refines,
            // which the kernel may not reduce (`lang.md` 2.6, 4.2).
            let trace = trace_field(ctx, &token.ty, open, before.as_ref())?;
            if trace.is_some() {
                contents.push(None);
                fields.push(Open {
                    trace,
                    ..open.clone()
                });
                continue;
            }
            let checkpoint = ctx.checkpoint();
            let init = init_of_each(ctx, open, first)?;
            let made = match (&init, refines) {
                // Every branch left the cell full: the content is full, of
                // the `match` of the values each branch left, so a read
                // after the `match` sees a full cell (`lang.md` 2.6, 2.10).
                (Some((init, elem, values, value)), true) => {
                    match match_of_contents(
                        ctx,
                        (scrutinee, branches),
                        values,
                        value,
                        found.branches,
                    ) {
                        Ok(Some(inner)) => Ok(Some(lus_core::make::ctor_value(
                            ctx.cx(),
                            *init,
                            ctx.cx().region().run([*elem, inner]),
                        ))),
                        other => other,
                    }
                }
                (Some(_), false) => Ok(None),
                (None, true) => {
                    match_of_contents(ctx, (scrutinee, branches), open, first, found.branches)
                }
                (None, false) => Ok(None),
            };
            match made {
                Ok(Some(content)) => {
                    contents.push(Some(content));
                    fields.push(open.clone());
                }
                Ok(None) | Err(_) => {
                    ctx.rewind(checkpoint);
                    // The value in a cell every branch left full is the
                    // field, and the content stays `.Initialized` of it.
                    let field = match init {
                        Some((ctor, elem, _, _)) => Open {
                            ty: elem,
                            init: Some((ctor, elem)),
                            ..open.clone()
                        },
                        None => open.clone(),
                    };
                    contents.push(None);
                    fields.push(field);
                }
            }
        }
        if contents.len() != token.open.len() {
            continue;
        }
        // The contents that are a `match` of the scrutinee go into the
        // type; the others stay fields of the tuple.
        let mut ty_args = args;
        let mut open = Vec::new();
        for (content, field) in contents.into_iter().zip(fields) {
            match content {
                Some(content) => {
                    if let Some(slot) = ty_args.get_mut(field.arg) {
                        *slot = content;
                    }
                }
                None => open.push(field),
            }
        }
        if let Value::Rigid(head, _) = &token.ty {
            token.ty = Value::Rigid(*head, Spine::one(Elim::App(ctx.cx().region().run(ty_args))));
        }
        token.open = open;
    }
    Ok(())
}

/// A `Host` of a branch whose trace names what only the branch has, as it
/// leaves the `match`: at the trace the `match` started with, behind what
/// the branch did, which is a field of the branch's value.
fn host_at_start<'r>(
    ctx: &mut Ctx<'_, 'r>,
    token: &Unused<'r>,
    before: Option<&Value<'r>>,
    branch: usize,
) -> Elab<'r, Option<Leaving<'r>>> {
    let Some(before) = before else {
        return Ok(None);
    };
    let Value::Rigid(head, spine) = ctx.force(&token.ty)? else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    let [left] = &**args else {
        return Ok(None);
    };
    let ty = Value::Rigid(
        head,
        Spine::one(Elim::App(ctx.cx().region().run([*before]))),
    );
    let Some((mut open, _)) = contents_that_differ_from(ctx, &ty, &token.ty)?
        .into_iter()
        .next()
    else {
        return Ok(None);
    };
    open.trace = trace_field(ctx, &ty, &open, Some(before))?;
    if open.trace.is_none() {
        return Ok(None);
    }
    open.left.push((branch, Some(*left)));
    let mut one = Leaving::of(ctx, token, ty);
    one.path = None;
    one.open = vec![open];
    Ok(Some(one))
}

/// The `Host` a state of a loop carries, as an exit gives it back after
/// the loop: at the trace the loop started from, behind what the loop did,
/// which is a field of the exit's value (`lang.md` 2.6, 2.14, 4.2). `ty` is
/// the type of the state at its start value. `None` for any other type.
///
/// # Cost
///
/// One read of the former of the type, and one [`trace_field`].
///
/// # Called by
///
/// `crate::loops::loop_pass`.
pub(crate) fn host_of_state<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: Name,
    text: String,
    ty: &Value<'r>,
) -> Elab<'r, Option<Leaving<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(host), Some(append), Some(nil)) = (
        builtins.global(Known::EffectsHost),
        builtins.global(Known::PreludeAppend),
        builtins.ctor(Known::PreludeListNil),
    ) else {
        return Ok(None);
    };
    let Value::Rigid(head, spine) = ctx.force(ty)? else {
        return Ok(None);
    };
    let ([Elim::App(args)], Head::Global(global, ..)) = (spine.as_slice(), &head) else {
        return Ok(None);
    };
    let ([trace], true) = (&**args, *global == host) else {
        return Ok(None);
    };
    // A state starts with nothing ran: `append(.Nil, done)` starts at
    // `done`.
    let before = match trace.call() {
        Some((called, [_, front, rest]))
            if called == append
                && matches!(ctx.force(front)?, Value::Ctor(id, ..) if id == nil) =>
        {
            *rest
        }
        _ => *trace,
    };
    let at_start = Value::Rigid(head, Spine::one(Elim::App(ctx.cx().region().run([before]))));
    // Any other trace says which argument is the trace, and its type.
    let elsewhere = Value::Rigid(
        head,
        Spine::one(Elim::App(ctx.cx().region().run([Value::var(Lvl(1 << 30))]))),
    );
    let Some((mut open, _)) = contents_that_differ_from(ctx, &at_start, &elsewhere)?
        .into_iter()
        .next()
    else {
        return Ok(None);
    };
    open.left.clear();
    open.trace = trace_field(ctx, &at_start, &open, Some(&before))?;
    if open.trace.is_none() {
        return Ok(None);
    }
    Ok(Some(Leaving {
        name,
        text,
        ty: at_start,
        path: None,
        open: vec![open],
    }))
}

/// The trace of the one `Host` among the tokens in scope, where there is
/// one.
fn trace_of_host<'r>(ctx: &Ctx<'_, 'r>, around: &[Unused<'r>]) -> Elab<'r, Option<Value<'r>>> {
    let Some(host) = ctx.cx().signature().builtins().global(Known::EffectsHost) else {
        return Ok(None);
    };
    let mut found = None;
    for token in around {
        let ty = ctx.force(&token.ty)?;
        let Some((global, [done])) = ty.call() else {
            continue;
        };
        if global != host {
            continue;
        }
        let done = *done;
        if found.is_some() {
            return Ok(None);
        }
        found = Some(done);
    }
    Ok(found)
}

/// How far back the uses of tokens are read for the `Host` a scrutinee
/// took.
const MAX_USES_BACK: usize = 64;

/// The trace of the `Host` used last, where none is in scope where a
/// `match` starts: the scrutinee, bound in front of its statement, took it,
/// and its branches have the `Host` the scrutinee gave back in its value,
/// one in each. The `match` starts at the trace that `Host` was at, and what
/// each branch did is a field in front of it, whatever the scrutinee
/// (`lang.md` 2.6, 4.2).
///
/// # Cost
///
/// Reads the uses of tokens from the last one back, at most
/// [`MAX_USES_BACK`], and for each the type at its path: a force and the
/// fields of each record on it.
///
/// # Called by
///
/// [`start_probe`].
fn trace_of_spent_host<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Option<Value<'r>>> {
    let Some(host) = ctx.cx().signature().builtins().global(Known::EffectsHost) else {
        return Ok(None);
    };
    let uses: Vec<TokenUse> = ctx
        .token_uses()
        .iter()
        .rev()
        .take(MAX_USES_BACK)
        .cloned()
        .collect();
    for used in uses {
        let Some(local) = ctx.local_at(used.root).cloned() else {
            continue;
        };
        // A binding is transparent (`lang.md` 2.7): the fields of a local a
        // binding defines are read off its value.
        let mut value = match &local.kind {
            crate::ctx::LocalKind::Defined(defined) if !used.fields.is_empty() => *defined,
            _ => Value::var(used.root),
        };
        let mut ty = local.ty;
        let mut reached = true;
        for &number in &used.fields {
            let forced = ctx.force(&ty)?;
            let Some(field) = crate::path::fields_of(ctx, &forced, &value)?
                .and_then(|fields| fields.into_iter().find(|field| field.number == number))
            else {
                reached = false;
                break;
            };
            value = lus_core::eval::project(ctx.cx(), value, number, field.name)?;
            ty = field.ty;
        }
        if !reached {
            continue;
        }
        let forced = ctx.force(&ty)?;
        if let Some((global, [done])) = forced.call()
            && global == host
        {
            return Ok(Some(*done));
        }
    }
    Ok(None)
}

/// For the trace of a `Host` that stays a field of the branch's value,
/// `append`, the type of the events and the trace where the `match` starts:
/// the field is what the branch did, so the trace after the `match` is
/// still the one before it behind events (`lang.md` 2.6, 4.2).
fn trace_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    open: &Open<'r>,
    before: Option<&Value<'r>>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(host), Some(append), Some(list), Some(before)) = (
        builtins.global(Known::EffectsHost),
        builtins.global(Known::PreludeAppend),
        builtins.type_con(Known::PreludeList),
        before,
    ) else {
        return Ok(None);
    };
    if !matches!(ctx.force(ty)?.call(), Some((global, _)) if global == host) {
        return Ok(None);
    }
    let Value::TypeCon(id, args, ..) = ctx.force(&open.ty)? else {
        return Ok(None);
    };
    let ([item], true) = (&*args, id == list) else {
        return Ok(None);
    };
    let global = ctx.add_mention(lus_core::make::Head::Global(append), Origin::CHECKER);
    let append = ctx.eval(global)?;
    Ok(Some((append, *item, *before)))
}

/// Where the content each branch left, and the one the first path left, is
/// `.Initialized` of a value: the constructor, the type of the cell, and the
/// values each branch left as an [`Open`] of that type with the first one.
fn init_of_each<'r>(
    ctx: &mut Ctx<'_, 'r>,
    open: &Open<'r>,
    first: &Value<'r>,
) -> Elab<'r, Option<(lus_term::ids::CtorId, Value<'r>, Open<'r>, Value<'r>)>> {
    let Some(init) = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeContentInitialized)
    else {
        return Ok(None);
    };
    let value_of =
        |ctx: &mut Ctx<'_, 'r>, content: &Value<'r>| -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
            match ctx.force(content)? {
                Value::Ctor(ctor, args, ..) if ctor == init && args.len() == 2 => {
                    Ok(Some((args[0], args[1])))
                }
                _ => Ok(None),
            }
        };
    let Some((elem, value)) = value_of(ctx, first)? else {
        return Ok(None);
    };
    let mut left = Vec::with_capacity(open.left.len());
    for (branch, content) in &open.left {
        let Some(content) = content else {
            return Ok(None);
        };
        let Some((_, value)) = value_of(ctx, content)? else {
            return Ok(None);
        };
        left.push((*branch, Some(value)));
    }
    let values = Open {
        arg: open.arg,
        name: open.name,
        ty: elem,
        left,
        mixed: open.mixed,
        init: None,
        trace: None,
    };
    Ok(Some((init, elem, values, value)))
}

/// The `match` of a scrutinee over the content each branch left: the walk
/// of the `match` the source wrote, with its patterns, where the body of
/// each branch is what that branch left. `first` is what the first path
/// left, which is what a branch that left nothing else leaves.
fn match_of_contents<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (scrutinee, branches): (ExprId, lus_syntax::ast::Range<lus_syntax::ast::Branch>),
    open: &Open<'r>,
    first: &Value<'r>,
    count: usize,
) -> Elab<'r, Option<Value<'r>>> {
    let cases: Vec<crate::matching::Case> = crate::matching::cases_of(ctx, branches)
        .into_iter()
        .map(|case| crate::matching::Case {
            pat: case.pat,
            body: None,
        })
        .collect();
    // A content is an erased value: nothing here runs or is counted.
    let was = ctx.set_erased(crate::ctx::ErasedAs::Argument);
    let made = (|ctx: &mut Ctx<'_, 'r>| {
        let origin = ctx.origin_of_expr(scrutinee);
        let (term, ty) = crate::expr::infer(ctx, scrutinee)?;
        let variable = match ctx.cx().store().term(term) {
            Some(lus_term::term::Term::Var(ix)) => Lvl::of_index(ctx.depth(), ix),
            _ => None,
        };
        let bound = variable
            .and_then(|level| ctx.local_at(level))
            .is_some_and(|local| matches!(local.kind, crate::ctx::LocalKind::Bound));
        if !bound {
            return Ok(None);
        }
        let mut entered = 0usize;
        let mut body = |ctx: &mut Ctx<'_, 'r>| {
            let content = open
                .left
                .iter()
                .find(|(branch, _)| *branch == entered)
                .and_then(|(_, content)| *content)
                .unwrap_or(*first);
            entered = entered.saturating_add(1);
            ctx.quote(&content)
        };
        let subject = crate::matching::Subject {
            term,
            ty,
            origin,
            from_field: false,
            place: None,
        };
        let (term, _) = crate::matching::run(
            ctx,
            subject,
            &cases,
            origin,
            Some(&open.ty),
            &mut Some(&mut body),
        )?;
        // The branches are the ones the first walk entered, in its order.
        if entered != count {
            return Ok(None);
        }
        Ok(Some(ctx.eval(term)?))
    })(ctx);
    ctx.set_position(was);
    made
}

/// Adds the contents that differ on one more path to the ones known.
fn add_open<'r>(known: &mut Vec<Open<'r>>, more: Vec<Open<'r>>) {
    for open in more {
        match known.iter_mut().find(|one| one.arg == open.arg) {
            Some(one) => one.left.extend(open.left),
            None => known.push(open),
        }
    }
    known.sort_by_key(|one| one.arg);
}

/// The contents in which the one token in scope of that type former
/// differs from that type, when no token in scope has the type itself and
/// nothing else differs: the arguments whose binder is a `Content`
/// (`lang.md` 2.6), each with what the token in scope has there. Empty when
/// the path holds none that a content alone tells from it.
fn contents_that_differ<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
) -> Elab<'r, Vec<(Open<'r>, Value<'r>)>> {
    let Some(former) = Former::of(ctx, ty)? else {
        return Ok(Vec::new());
    };
    let mut found: Option<Vec<(Open, Value)>> = None;
    for token in tokens::unused(ctx)? {
        let Some(open) = former.differ(ctx, &token.ty)? else {
            continue;
        };
        // Two tokens that a content alone tells from it say nothing.
        if found.is_some() {
            return Ok(Vec::new());
        }
        found = Some(open);
    }
    Ok(found.unwrap_or_default())
}

/// The contents in which a type `held` differs from `ty`, where it differs
/// in contents alone (`lang.md` 2.6).
fn contents_that_differ_from<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    held: &Value<'r>,
) -> Elab<'r, Vec<(Open<'r>, Value<'r>)>> {
    let Some(former) = Former::of(ctx, ty)? else {
        return Ok(Vec::new());
    };
    Ok(former.differ(ctx, held)?.unwrap_or_default())
}

/// A declared former applied to its arguments, read for the contents in
/// which another type of it differs.
struct Former<'r> {
    global: lus_term::ids::GlobalId,
    asked: Vec<Value<'r>>,
    closure: lus_core::value::Closure<'r>,
    binders: Vec<lus_term::term::Binder>,
    content: lus_term::ids::TypeConId,
    /// Whether it is the `Host`, whose trace merges as a content does
    /// (`lang.md` 2.6, 4.2): it says what was done, never which token is
    /// meant.
    host: bool,
}

impl<'r> Former<'r> {
    fn of(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Former<'r>>> {
        let Value::Rigid(Head::Global(global, ..), spine) = ctx.force(ty)? else {
            return Ok(None);
        };
        let [Elim::App(asked)] = spine.as_slice() else {
            return Ok(None);
        };
        let builtins = *ctx.cx().signature().builtins();
        let Some(content) = builtins.type_con(Known::PreludeContent) else {
            return Ok(None);
        };
        let host = builtins.global(Known::EffectsHost) == Some(global);
        let Some(declared) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
            return Ok(None);
        };
        let declared = ctx.eval_in(&lus_core::value::Env::empty(), declared)?;
        let Value::Pi(closure, _) = ctx.force(&declared)? else {
            return Ok(None);
        };
        let binders = ctx
            .cx()
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        Ok(Some(Former {
            global,
            asked: asked.to_vec(),
            closure,
            binders,
            content,
            host,
        }))
    }

    /// The contents of `held` that differ from the type, where nothing else
    /// does.
    fn differ(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        held: &Value<'r>,
    ) -> Elab<'r, Option<Vec<(Open<'r>, Value<'r>)>>> {
        let (global, asked, closure, binders) =
            (self.global, &self.asked, &self.closure, &self.binders);
        let (content, host) = (self.content, self.host);
        let Value::Rigid(Head::Global(other, ..), spine) = ctx.force(held)? else {
            return Ok(None);
        };
        let [Elim::App(held)] = spine.as_slice() else {
            return Ok(None);
        };
        if other != global || held.len() != asked.len() || binders.len() != asked.len() {
            return Ok(None);
        }
        let mut open = Vec::new();
        let mut only_contents = true;
        for (arg, (one, other)) in asked.iter().zip(held.iter()).enumerate() {
            if crate::call::converts_as_is(ctx, one, other)? {
                continue;
            }
            let Some(binder) = binders.get(arg) else {
                continue;
            };
            let env = closure
                .env
                .extend(ctx.cx().region(), asked.iter().take(arg).cloned());
            let binder_ty = ctx.eval_in(&env, binder.ty)?;
            match ctx.force(&binder_ty)? {
                Value::TypeCon(id, ..) if id == content || host => open.push((
                    Open {
                        arg,
                        name: binder.name,
                        ty: binder_ty,
                        left: Vec::new(),
                        mixed: false,
                        init: None,
                        trace: None,
                    },
                    *other,
                )),
                _ => only_contents = false,
            }
        }
        if !only_contents || open.is_empty() {
            return Ok(None);
        }
        Ok(Some(open))
    }
}

/// Asks a token the branches leave at the end of one of them. A content
/// that the branches leave different is found from the token, and given
/// in front of it, as the field of the tuple that the type of the token
/// names.
fn ask_leaving<'r>(
    ctx: &mut Ctx<'_, 'r>,
    token: &Leaving<'r>,
    depth: Lvl,
    origin: Origin,
) -> Elab<'r, Result<Vec<TermId>, Vec<String>>> {
    let mut terms = Vec::with_capacity(token.open.len() + 1);
    let mut contents = Vec::with_capacity(token.open.len());
    let mut unknowns: Vec<MetaId> = Vec::with_capacity(token.open.len());
    for open in &token.open {
        let was = ctx.set_erased(crate::ctx::ErasedAs::Argument);
        let made = ctx.fresh_meta(&open.ty, origin);
        ctx.set_position(was);
        let (term, value) = made?;
        if let Value::Flex(meta, _) = &value {
            unknowns.push(*meta);
        }
        terms.push(term);
        contents.push(value);
    }
    let asked = token.with_contents(ctx, &contents)?;
    // A trace is found by the search, whose step says what the branch did
    // (`lang.md` 4.2); unification alone does not take `append` apart.
    let traced = token.open.iter().any(|open| open.trace.is_some());
    let here = match traced {
        true => None,
        false => at_its_path(ctx, token, &asked, depth, origin)?,
    };
    let found = match here {
        Some(term) => term,
        None => match tokens::meet(ctx, &token.text, &asked, &unknowns, origin)? {
            Met::Found(term) => term,
            Met::Gone(went) => return Ok(Err(went)),
        },
    };
    // What a branch left in the cell is read after the `match` under the
    // scrutinee, so it names nothing that only the branch has. What a
    // branch did is a field of its value, made inside it, and may.
    for (content, open) in contents.iter().zip(&token.open) {
        if open.trace.is_none() && crate::block::settled(ctx, content, depth, 0)?.is_none() {
            let here = ctx.loc(origin);
            return Err(content_names_the_branch(ctx, here, token, content));
        }
    }
    terms.push(found);
    Ok(Ok(terms))
}

/// A token of the scope around the `match` that a branch leaves, where it
/// is still at its own path, unused, with the type asked: that token
/// leaves as the path found it, and no other of its type stands for it, so
/// two tokens of one type in scope do not make the ask ambiguous (`lang.md`
/// 2.6). `None` anywhere else: the token is then asked as a call asks a
/// found binder. A token of the branch is a local of that branch, and the
/// same level in another branch is another local, so it is always asked.
fn at_its_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    token: &Leaving<'r>,
    asked: &Value<'r>,
    depth: Lvl,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let Some((root, steps)) = &token.path else {
        return Ok(None);
    };
    if *root >= depth {
        return Ok(None);
    }
    let fields: Vec<u32> = steps.iter().map(|(number, _)| *number).collect();
    let here = tokens::unused(ctx)?
        .into_iter()
        .find(|one| one.root == *root && one.fields() == fields);
    let Some(here) = here else {
        return Ok(None);
    };
    if ctx
        .attempt(|ctx| ctx.unify(origin, &here.ty, asked))
        .is_err()
    {
        return Ok(None);
    }
    let (term, _, _) = tokens::at_path(ctx, *root, steps, origin)?;
    let at = ctx.loc(origin);
    tokens::used(ctx, term, at);
    Ok(Some(term))
}

/// The end of a branch: each token the first branch left is asked here,
/// and nothing else is left.
fn end_of_branch<'r>(ctx: &mut Ctx<'_, 'r>, at: usize, origin: Origin) -> Elab<'r, Vec<TermId>> {
    let Some(Meet::Branches(branches)) = ctx.meets().get(at) else {
        return Ok(Vec::new());
    };
    let depth = branches.depth;
    mend_variants(ctx, depth, origin)?;
    let Some(Meet::Branches(branches)) = ctx.meets().get(at) else {
        return Ok(Vec::new());
    };
    let (depth, from, meet) = (branches.depth, branches.from, branches.meet);
    let leaving = branches.found.leaving.clone();
    let used = branches.found.used.clone();
    let first = branches.first.clone();
    let here = ctx.loc(origin);
    let mut terms = Vec::with_capacity(leaving.len());
    for token in &leaving {
        match ask_leaving(ctx, token, depth, origin)? {
            Ok(found) => terms.extend(found),
            Err(went) => return Err(branch_leaves_less(ctx, here, token, &first, &went)),
        }
    }
    for token in tokens::unused(ctx)? {
        let fields = token.fields();
        if token.root >= depth {
            // A token of the branch that the first branch does not leave
            // has nowhere to go, which is the usage error of the end of a
            // block (`lang.md` 2.7). Where paths meet, one whose type names
            // the branch could not leave it as a token anyway: the branches
            // differ. Where they do not, it is that usage error too.
            if meet && crate::block::settled(ctx, &token.ty, depth, 0)?.is_none() {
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

/// The variants cut in a branch are mended at its end: the pieces of such a
/// cut hold the fields of the constructor the branch refined, which name
/// what only the branch has, so none of them could leave it (`lang.md`
/// 2.6, 2.10). The shell keeps the content the cell had where it was cut,
/// which names the scope around the branch. The mend is asked as any
/// request at the address of the cell asks it, and is written in front of
/// the end of the branch.
fn mend_variants<'r>(ctx: &mut Ctx<'_, 'r>, depth: Lvl, origin: Origin) -> Elab<'r, ()> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(shell), Some(access), Some(part_ty)) = (
        builtins.global(Known::MemoryShell),
        builtins.global(Known::MemoryAccess),
        builtins.type_con(Known::MemoryPart),
    ) else {
        return Ok(());
    };
    for token in tokens::unused(ctx)? {
        if token.root < depth {
            continue;
        }
        let Some(args) =
            crate::memory::arguments_of(ctx, &token.ty, shell, crate::memory::SHELL_ARITY)?
        else {
            continue;
        };
        let [cell, at, ..] = args.as_slice() else {
            continue;
        };
        if !lus_core::check::tokens::variant(ctx.cx(), cell, 0)?
            || crate::block::settled(ctx, at, depth, 0)?.is_none()
        {
            continue;
        }
        let content_ty = lus_core::make::type_con_value(
            ctx.cx(),
            builtins
                .type_con(Known::PreludeContent)
                .ok_or(ElabError::Core(lus_term::error::CoreError::BadId))?,
            ctx.cx().region().run(vec![*cell]),
        );
        let checkpoint = ctx.checkpoint();
        let (_, content) = ctx.fresh_meta(&content_ty, origin)?;
        let part =
            lus_core::make::type_con_value(ctx.cx(), part_ty, ctx.cx().region().run(Vec::new()));
        let (_, part) = ctx.fresh_meta(&part, origin)?;
        let asked = crate::memory::applied(ctx, access, vec![*cell, *at, content, part])?;
        let request = tokens::request_here(ctx, "the end of the branch", &asked, &[], origin)?;
        let held = tokens::unused(ctx)?;
        let loc = ctx.loc(origin);
        let otherwise = Diagnostic::new(
            codes::NO_ACCESS_HERE,
            loc,
            "a cell cut in this branch is not mended at its end".to_string(),
        );
        let moved = crate::memory::pieces(ctx, &request, &asked, &held, &otherwise);
        ctx.rewind(checkpoint);
        if let Err(error @ ElabError::Move(_)) = moved {
            return Err(error);
        }
    }
    Ok(())
}

/// An exit of a loop: a captured token that the value of the loop did not
/// take has the type it had at the entry, and every exit takes the same
/// ones (`lang.md` 2.14). It gives the tokens the exit gives back.
fn exit_of_loop<'r>(
    ctx: &mut Ctx<'_, 'r>,
    frame: &ExitFrame<'r>,
    at: usize,
    before: &[bool],
    holds: bool,
    origin: Origin,
) -> Elab<'r, Vec<TermId>> {
    let here = ctx.loc(origin);
    let mut terms = Vec::new();
    for (number, token) in frame.tokens.iter().enumerate() {
        let back = frame.back.get(number).copied().unwrap_or(false);
        // The `Host` a state carried leaves at the trace the loop started
        // from, behind what the loop did (`lang.md` 2.14, 4.2).
        if back && token.open.iter().any(|open| open.trace.is_some()) {
            match ask_leaving(ctx, token, frame.depth(), origin)? {
                Ok(found) => terms.extend(found),
                Err(went) => return Err(not_as_found(ctx, here, token, "exit", &went)),
            }
            continue;
        }
        let held_before = before.get(number).copied().unwrap_or(false);
        if !held_before {
            // The body used it up or left it with another type.
            let went = match tokens::meet(ctx, &token.text, &token.ty, &[], origin)? {
                Met::Gone(went) => went,
                Met::Found(_) => Vec::new(),
            };
            return Err(not_as_found(ctx, here, token, "exit", &went));
        }
        let held_after = tokens::holds_a_part(ctx, &token.ty)?;
        match (back, held_after) {
            (true, true) => match tokens::meet(ctx, &token.text, &token.ty, &[], origin)? {
                Met::Found(term) => terms.push(term),
                Met::Gone(went) => return Err(not_as_found(ctx, here, token, "exit", &went)),
            },
            // A value that cannot hold the token as a `tracked` field used
            // it up as the body does: a call that spends it at the exit.
            (true, false) if !holds => {
                let went = match tokens::meet(ctx, &token.text, &token.ty, &[], origin)? {
                    Met::Gone(went) => went,
                    Met::Found(_) => Vec::new(),
                };
                return Err(not_as_found(ctx, here, token, "exit", &went));
            }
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

/// Whether the value an exit made may hold a captured token it took as a
/// `tracked` field of it (`lang.md` 2.14): a value that holds a token is
/// used once, of class `linear` or `tracked` (rule 2 of `lang.md` 1.3). A type
/// that is not known yet may be one.
///
/// # Cost
///
/// One [`Ctx::eval`] of the value, one lookup of its type
/// ([`crate::memory::type_of_value`]), one [`crate::equal_types::is_known`]
/// and one [`crate::roles::class_here`].
///
/// # Called by
///
/// `crate::loops::ends`.
pub fn may_hold<'r>(ctx: &mut Ctx<'_, 'r>, value: TermId) -> Elab<'r, bool> {
    let made = ctx.eval(value)?;
    let Some(ty) = crate::memory::type_of_value(ctx, &made) else {
        return Ok(true);
    };
    if !crate::equal_types::is_known(ctx, &ty)? {
        return Ok(true);
    }
    Ok(matches!(
        crate::roles::class_here(ctx, &ty)?,
        Class4::One | Class4::Tracked
    ))
}

/// An exit of a loop that passes its tokens on to the path around it: each
/// token it captured is held there as the loop found it before the value is
/// made, as at any exit, and the path around asks what it leaves after
/// (`lang.md` 2.14).
fn passed_on_as_found<'r>(
    ctx: &mut Ctx<'_, 'r>,
    frame: &ExitFrame<'r>,
    (before, made): (&[bool], &[bool]),
    holds: bool,
    origin: Origin,
) -> Elab<'r, ()> {
    let here = ctx.loc(origin);
    for (number, token) in frame.tokens.iter().enumerate() {
        let held = before.get(number).copied().unwrap_or(true);
        // A value that cannot hold the token and took it used it up as the
        // body does.
        let used = !holds && !made.get(number).copied().unwrap_or(true);
        if held && !used {
            continue;
        }
        let went = match tokens::meet(ctx, &token.text, &token.ty, &[], origin)? {
            Met::Gone(went) => went,
            Met::Found(_) => Vec::new(),
        };
        return Err(not_as_found(ctx, here, token, "exit", &went));
    }
    Ok(())
}

/// A `self` of a loop: each captured token is asked there with the type it
/// had at the entry (`lang.md` 2.14).
///
/// # Cost
///
/// One [`crate::tokens::meet`]: it asks the token of the tokens in scope, as a
/// call asks a found binder.
///
/// # Called by
///
/// `crate::loops::call_of_self`.
pub fn at_self<'r>(ctx: &mut Ctx<'_, 'r>, token: &Leaving<'r>, origin: Origin) -> Elab<'r, TermId> {
    match tokens::meet(ctx, &token.text, &token.ty, &[], origin)? {
        Met::Found(term) => Ok(term),
        Met::Gone(went) => {
            let here = ctx.loc(origin);
            Err(not_as_found(ctx, here, token, "`self`", &went))
        }
    }
}

// ---- the errors ----------------------------------------------------------------

/// LUS4023, with the token and its type.
fn differ<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: Loc,
    message: String,
    text: &str,
    ty: &Value<'r>,
) -> Diagnostic {
    let ty = tokens::type_text(ctx, ty);
    Diagnostic::new(codes::TOKENS_DIFFER_WHERE_PATHS_MEET, at, message)
        .with_data("token", Data::str(text))
        .with_data("type", Data::str(ty))
}

/// The line a branch ends on: its last expression, or its `}`.
fn end_line<'r>(ctx: &Ctx<'_, 'r>, at: Loc) -> u32 {
    ctx.session()
        .sources
        .position(at.file, at.span.end.saturating_sub(1))
        .line
}

/// Where each token went, after a message.
fn after_colon(went: &[String]) -> String {
    match went.is_empty() {
        true => String::new(),
        false => format!(": {}", went.join(", ")),
    }
}

/// A branch that does not leave a token the first branch leaves.
fn branch_leaves_less<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: Loc,
    token: &Leaving<'r>,
    first: &Option<(Loc, Vec<TokenUse>)>,
    went: &[String],
) -> ElabError<'r> {
    let ty = tokens::type_text(ctx, &token.ty);
    let text = &token.text;
    let tail = after_colon(went);
    let Some((loc, _)) = first else {
        let message = format!("this branch does not leave `{text}`, a `{ty}`{tail}");
        return ElabError::of(differ(ctx, at, message, text, &token.ty));
    };
    let line = end_line(ctx, *loc);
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
fn branch_leaves_more<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: Loc,
    token: &Unused<'r>,
    first: Loc,
    went: &[String],
) -> ElabError<'r> {
    let ty = tokens::type_text(ctx, &token.ty);
    let text = &token.text;
    let line = end_line(ctx, first);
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
fn names_the_branch<'r>(ctx: &mut Ctx<'_, 'r>, at: Loc, token: &Unused<'r>) -> ElabError<'r> {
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

/// A content a branch left that names what only the branch has.
fn content_names_the_branch<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: Loc,
    token: &Leaving<'r>,
    content: &Value<'r>,
) -> ElabError<'r> {
    let names = ctx.names();
    let shown = ctx.show(content, &names);
    let text = &token.text;
    let message = format!(
        "this branch leaves `{text}` with the content `{shown}`, which names what only the branch has: give it in the value of the branch"
    );
    ElabError::of(
        differ(ctx, at, message, text, &token.ty)
            .with_data("content", Data::str(shown))
            .with_data("fix", Data::str("give it in the value of the branch")),
    )
}

/// A captured token that a `self` or an exit does not leave as the loop
/// found it.
fn not_as_found<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: Loc,
    token: &Leaving<'r>,
    what: &str,
    went: &[String],
) -> ElabError<'r> {
    let ty = tokens::type_text(ctx, &token.ty);
    let text = &token.text;
    // That the loop took the token at its entry is no news.
    let went: Vec<String> = went
        .iter()
        .filter(|one| !one.contains("went to `loop`"))
        .cloned()
        .collect();
    let went = went.as_slice();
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
fn exits_differ<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: Loc,
    token: &Leaving<'r>,
    took: Option<Loc>,
) -> ElabError<'r> {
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
