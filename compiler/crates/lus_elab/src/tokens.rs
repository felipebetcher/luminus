//! Tokens: what a body holds, and how a call finds the one each `tracked`
//! binder asks for (`lang.md` 4.6).
//!
//! A token is a value held `tracked`. It is a local, named or not, or a
//! field of a local that holds a record, at any depth (`lang.md` 2.10). The
//! scope keeps where each one that was used went, so the search offers no
//! token twice and LUS4018 says where the one that is asked went.
//!
//! A binder declared `tracked` that a call leaves out is a [`Request`]: its
//! type, with the arguments the call fixes and the others not known yet. A
//! candidate answers when each argument the request fixes is its own, which
//! [`same_argument`] decides. Exactly one answers, or it is LUS4020. The
//! search never guesses and never goes back, and it reads the scope as a
//! set: the order of the tokens in it decides nothing.
//!
//! A request that no candidate answers is built where its type leaves one
//! constructor, visible here, or is a tuple type: each `tracked` field is a
//! request in its turn. Where a token in scope holds what is asked and its
//! type leaves one constructor, that token is taken apart in front of the
//! statement, as a pattern binding would ([`crate::moves::Kind::Open`]).
//! Anything else is LUS4018, or LUS4022 where the constructor is not
//! visible.
//!
//! A request is asked where its call ends. One that the tokens in scope do
//! not settle while its type still mentions an unknown waits for the end of
//! its statement, and is asked there for the last time.
//!
//! The usage of a token is counted by the passes over the core, as that of
//! any variable is (`lang.md` 1.1). What is kept here only says which tokens
//! the search may still give.

use std::rc::Rc;

use lus_core::class::Class4;
use lus_core::value::{Elim, Head, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Lvl, MetaId, Name, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::term::{Binder, Role, Term, Written};

use crate::call::{Binders, match_tuple};
use crate::ctx::{By, Ctx, LocalKind, Position, TokenUse};
use crate::error::{Elab, ElabError};
use crate::hypotheses::line_of;

pub(crate) mod scope;

use scope::Wanted;
pub(crate) use scope::{
    Defs, FactKept, FieldsKept, Kept, Tries, holds_a_fact, holds_no_unknown, is_goal_form,
    keep_fact, keep_fields, kept_fact, kept_fields,
};

/// A binder declared `tracked` that a call, a constructor or a tuple value
/// leaves out (`lang.md` 4.6), or an implicit binder of a fact that the
/// search reads.
///
/// # Invariants
///
/// `limit` is the number of locals that were in scope where the request was made:
/// a token that came in after it is no candidate, unless `after` says a move of
/// the checker brought it. `own` holds the unknowns of the binders the call
/// itself leaves out, and no other. `builds` is at most [`MAX_BUILDS`]: one more
/// is LUS9006. A request with `fact` set uses nothing when it finds a token.
#[derive(Clone)]
pub struct Request<'r> {
    /// The name of the binder.
    pub name: String,
    /// What asks: the name of the callee, when it has one.
    pub callee: Option<String>,
    /// Whether the callee gives the token it takes back at its address, as
    /// a read, a write and a move of the checker do (`lang.md` 4.6).
    pub back: bool,
    /// The type that is asked, with what the call fixes and what it leaves
    /// open.
    pub ty: Value<'r>,
    /// The unknown that stands for the token until it is found.
    pub stands_for: Value<'r>,
    /// The node of the core that stands where the token goes. It is written
    /// again as the path of the token, so that its one use stands at the
    /// call.
    pub node: TermId,
    /// The call.
    pub origin: Origin,
    /// How many locals were in scope where the request was made: a token
    /// that came into scope after it is no candidate.
    pub limit: usize,
    /// The depth the node stands at.
    pub depth: Lvl,
    /// How many builds the request is nested in.
    pub builds: u32,
    /// The request whose value this one is a field of, when the checker
    /// builds that value.
    pub within: Option<String>,
    /// The unknowns of the binders that the call itself leaves out. An
    /// argument of the request that is one of them is open: only the token
    /// that is found fixes it. Any other unknown is one the statement still
    /// fixes.
    pub own: Rc<[MetaId]>,
    /// True for a fact that the search reads: finding one uses nothing.
    pub fact: bool,
    /// True for a proposition of its call, which any hypothesis of its type
    /// answers (`lang.md` 2.3). It is a fact too.
    pub proposition: bool,
    /// Where the locals that a move of the checker brought into scope after
    /// the request was made start: each is a candidate too. What the call
    /// itself gave, between `limit` and this, is none.
    pub after: Option<usize>,
    /// True for a found field of a tuple value: the token is in the value,
    /// and asked by no call (`lang.md` 2.5).
    pub field: bool,
}

/// How a value in scope holds what the search looks at.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Held {
    /// Held `tracked`: the value is a token, and so is each field of it that
    /// may be used once (the table of `lang.md` 2.4).
    Tracked,
    /// Held in the program: a record there is its fields (`lang.md` 2.10),
    /// and a `tracked` field of it is a token.
    Program,
}

/// One value in scope that may answer a request.
#[derive(Clone)]
struct Candidate<'r> {
    /// The local its path starts at.
    root: Lvl,
    /// The fields of the path, from the local inwards.
    steps: Path,
    /// The value, as unification reads it.
    value: Value<'r>,
    /// Its type.
    ty: Value<'r>,
    /// Where it went, when it was used.
    used: Option<TokenUse>,
    /// The former of its type, as it was read where the scope was.
    former: Former,
}

/// The fields of a path from a local inwards, as the walk over the scope
/// builds it: each field with the path before it, which the candidates above
/// it and beside it share. A candidate under a record `n` deep then costs
/// one step of its own and the walk of the record costs `n`, where a list
/// of its own for each candidate would cost the square of `n`.
///
/// # Invariants
///
/// `count` of a step counts the steps up to and including it.
#[derive(Clone, Default)]
pub(crate) struct Path(Option<Rc<Step>>);

/// One field of a path, with the path before it.
struct Step {
    number: u32,
    name: Name,
    len: usize,
    before: Path,
}

// A path is as long as a record is deep, so it is let go one step at a time
// rather than by a recursion as deep as the record.
impl Drop for Step {
    fn drop(&mut self) {
        let mut next = self.before.0.take();
        while let Some(step) = next {
            match Rc::try_unwrap(step) {
                Ok(mut step) => next = step.before.0.take(),
                Err(_) => break,
            }
        }
    }
}

impl Path {
    /// The local itself, with no field.
    pub(crate) fn root() -> Path {
        Path(None)
    }

    /// This path and one field more after it.
    ///
    /// # Cost
    ///
    /// Constant: one step, which shares this path.
    fn then(&self, number: u32, name: Name) -> Path {
        Path(Some(Rc::new(Step {
            number,
            name,
            len: self.len().saturating_add(1),
            before: self.clone(),
        })))
    }

    /// How many fields the path has.
    fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |step| step.len)
    }

    /// The fields, from the local inwards.
    ///
    /// # Cost
    ///
    /// Linear in the fields: one walk of the path.
    pub(crate) fn to_vec(&self) -> Vec<(u32, Name)> {
        let mut out = Vec::with_capacity(self.len());
        let mut at = &self.0;
        while let Some(step) = at {
            out.push((step.number, step.name));
            at = &step.before.0;
        }
        out.reverse();
        out
    }

    /// The fields by number, from the local inwards.
    fn fields(&self) -> Vec<u32> {
        self.to_vec()
            .into_iter()
            .map(|(number, _)| number)
            .collect()
    }

    /// The path `count` fields shorter, from the end.
    fn up(&self, count: usize) -> &Path {
        let mut at = self;
        for _ in 0..count {
            match &at.0 {
                Some(step) => at = &step.before,
                None => return at,
            }
        }
        at
    }

    /// True when the path and `fields` agree as far as both go: a use of
    /// `fields` covers the path, or the path holds what the use took.
    ///
    /// # Cost
    ///
    /// Linear in the length of the path.
    pub(crate) fn agrees_with(&self, fields: &[u32]) -> bool {
        let shared = fields.len().min(self.len());
        let mut at = self.up(self.len() - shared);
        for &field in fields.get(..shared).unwrap_or(&[]).iter().rev() {
            let Some(step) = &at.0 else {
                return false;
            };
            if step.number != field {
                return false;
            }
            at = &step.before;
        }
        true
    }

    /// True when the path goes on from `prefix`: longer, and the same up to
    /// there.
    ///
    /// # Cost
    ///
    /// Linear in the length of the path; constant from where the two share a
    /// step.
    fn extends(&self, prefix: &Path) -> bool {
        self.len() > prefix.len() && self.up(self.len() - prefix.len()) == prefix
    }
}

impl PartialEq for Path {
    fn eq(&self, other: &Path) -> bool {
        if self.len() != other.len() {
            return false;
        }
        let (mut one, mut other) = (self, other);
        loop {
            match (&one.0, &other.0) {
                (None, None) => return true,
                (Some(a), Some(b)) => {
                    if Rc::ptr_eq(a, b) {
                        return true;
                    }
                    if (a.number, a.name) != (b.number, b.name) {
                        return false;
                    }
                    (one, other) = (&a.before, &b.before);
                }
                _ => return false,
            }
        }
    }
}

/// What a candidate needs to answer a request beyond conversion.
#[derive(Clone, Default)]
struct Fit<'r> {
    /// The arguments proved the same as the ones asked: the place of each,
    /// the argument asked and the proof. The token is cast along each
    /// (`lang.md` 4.6).
    casts: Vec<(usize, Value<'r>, crate::memory::Along)>,
    /// An address neither proved the same as the one asked nor apart.
    doubt: Option<crate::memory::Doubt<'r>>,
    /// What keeps the candidate that the address chose from answering.
    trouble: Option<crate::memory::Trouble>,
    /// The unknowns the candidate fixes before it is taken, each with its
    /// value: the `did` of a trace of the `Host` (`lang.md` 4.2).
    solved: Vec<(Value<'r>, Value<'r>)>,
    /// True where only a candidate that answers as it stands counts: an
    /// address that does not convert is then not asked of 3.1, since a proof
    /// would ask a cast and a doubt would not answer either.
    as_it_stands: bool,
}

/// A token in scope whose fields the search does not reach by a path: its
/// constructor is not visible here, or its type has more constructors than
/// one, of which its indices may leave one.
#[derive(Clone)]
struct Whole<'r> {
    /// The token.
    at: Candidate<'r>,
    /// Its type former.
    type_con: TypeConId,
}

/// What the scope holds for one request.
#[derive(Default)]
struct Scan<'r> {
    /// The tokens, used or not.
    candidates: Vec<Candidate<'r>>,
    /// The tokens that no path goes into.
    wholes: Vec<Whole<'r>>,
    /// Whether the walk stopped somewhere before the end of a value: at a
    /// field of a type that holds itself, or at the depth limit of the
    /// checker. A token past it was not read, so finding none says nothing
    /// of the program.
    cut: bool,
}

/// Whether a candidate answers a request.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    /// Every argument the request fixes is the candidate's own.
    Yes,
    /// One argument is another.
    No,
    /// One argument still mentions an unknown that the statement fixes.
    Unknown,
    /// Its address is neither proved the one asked nor proved apart from
    /// it.
    NotKnown,
    /// Its address is the one asked, and its content or its part is not.
    Chosen,
}

impl Answer {
    /// Both hold.
    fn and(self, other: Answer) -> Answer {
        match (self, other) {
            (Answer::No, _) | (_, Answer::No) => Answer::No,
            (Answer::NotKnown, _) | (_, Answer::NotKnown) => Answer::NotKnown,
            (Answer::Unknown, _) | (_, Answer::Unknown) => Answer::Unknown,
            (Answer::Chosen, _) | (_, Answer::Chosen) => Answer::Chosen,
            (Answer::Yes, Answer::Yes) => Answer::Yes,
        }
    }
}

/// When a request is asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pass {
    /// Where its call ends, for the requests that one candidate answers.
    Unique,
    /// Where its call ends, after those.
    Rest,
    /// Where its statement ends: nothing more will be known.
    Last,
}

/// What asking a request gave.
enum Asked {
    /// It is answered.
    Taken,
    /// It waits for the end of its statement.
    Waits,
}

// ---- where a request is asked --------------------------------------------------

/// Asks the requests made since `from`, where the call that made them ends
/// (`lang.md` 4.6): the ones that exactly one candidate answers are taken
/// first, and the others are asked again after them. One that still
/// mentions an unknown waits for the end of its statement.
///
/// # Cost
///
/// Asks the requests the call left, by [`take_unique`] and then [`ask_all`]. The
/// first loops until no request is taken, and taking one may fix what another
/// asks, so a call that left `r` requests asks each up to `r` times; each asking
/// works out the rivals of the request (a pass over the later and the waiting
/// requests, one conversion per pair that asks the same part, so quadratic in `r`)
/// and then reads the scope once for the request and asks each unused candidate of
/// its former, by conversion of the arguments the request fixes. [`ask_all`] is one
/// more pass of the same. Nothing is asked when the call left none.
///
/// # Called by
///
/// [`crate::call::apply_binders`], `crate::call::match_with`.
pub fn settle_call<'r>(ctx: &mut Ctx<'_, 'r>, from: usize) -> Elab<'r, ()> {
    settle(ctx, from, false)
}

/// Asks the requests that wait, where their statement ends: what the
/// statement fixes is fixed, so each is answered here or is an error.
///
/// # Cost
///
/// As [`settle_call`], with the requests that waited, and then
/// `crate::memory::pending_full`. Where defaults wait it asks the requests with
/// them first and again without, so [`ask_all`] may run twice, inside
/// [`Ctx::attempt`], which rewinds the context on a failure.
///
/// # Called by
///
/// `crate::block::one_statement`, `crate::block::statements_in_scope`,
/// [`crate::ctx::Ctx::end_of_definition`], `crate::hoist::bindings`,
/// `crate::loops::ends`.
pub fn settle_statement<'r>(ctx: &mut Ctx<'_, 'r>, from: usize) -> Elab<'r, ()> {
    settle(ctx, from, true)?;
    // What waited on an unknown the statement solved is tried again
    // (`compiler.md` 3.3).
    ctx.settle_waiting(crate::ctx::Ending::Nothing)?;
    // A proof that a cell is full, left out of a call, is decided once the
    // token the call asks is found (`lang.md` 3.1).
    crate::memory::pending_full(ctx)
}

fn settle<'r>(ctx: &mut Ctx<'_, 'r>, from: usize, last: bool) -> Elab<'r, ()> {
    if ctx.requests_len() <= from {
        if last {
            crate::call::put_in_defaults(ctx, from)?;
        }
        return Ok(());
    }
    take_unique(ctx, from)?;
    // The propositions are asked after the tokens: a hypothesis fixes only
    // what no token fixed (`lang.md` 2.3).
    if !last {
        return ask_all(ctx, from, Pass::Rest);
    }
    // A default goes in where its statement ends, once the tokens and the
    // hypotheses fixed what they fix (`lang.md` 2.3). Where what waits is
    // not answered without the defaults, it is asked again with them.
    if !crate::call::defaults_wait(ctx, from) {
        return ask_all(ctx, from, Pass::Last);
    }
    match ctx.attempt(|ctx| ask_all(ctx, from, Pass::Last)) {
        Ok(()) => crate::call::put_in_defaults(ctx, from),
        Err(_) => {
            crate::call::put_in_defaults(ctx, from)?;
            take_unique(ctx, from)?;
            ask_all(ctx, from, Pass::Last)
        }
    }
}

/// Takes the requests that one candidate answers. Taking one token may fix
/// what another request asks, so they are taken until none is left.
fn take_unique<'r>(ctx: &mut Ctx<'_, 'r>, from: usize) -> Elab<'r, ()> {
    loop {
        let mut taken = false;
        let batch = ctx.take_requests(from);
        for (at, request) in batch.iter().enumerate() {
            let later = batch.get(at.saturating_add(1)..).unwrap_or_default();
            let rivals = rivals(ctx, request, later, from)?;
            match ask(ctx, request, Pass::Unique, rivals)? {
                Asked::Taken => taken = true,
                Asked::Waits => ctx.push_request(request.clone()),
            }
        }
        if !taken {
            return Ok(());
        }
    }
}

/// Asks every request made since `from`, the propositions last.
fn ask_all<'r>(ctx: &mut Ctx<'_, 'r>, from: usize, pass: Pass) -> Elab<'r, ()> {
    let mut batch = ctx.take_requests(from);
    batch.sort_by_key(|request| request.proposition);
    // Where the statement ends, a token whose type is stuck on an unknown is
    // asked after the propositions: no token answers it, and a hypothesis
    // may fix that unknown (`lang.md` 2.3).
    let propositions = batch.iter().any(|request| request.proposition);
    let mut stuck = Vec::new();
    if pass == Pass::Last && propositions {
        let mut now = Vec::with_capacity(batch.len());
        for request in batch {
            match (request.proposition, ctx.force(&request.ty)?) {
                (false, Value::Flex(..)) => stuck.push(request),
                _ => now.push(request),
            }
        }
        batch = now;
    }
    for list in [batch, stuck] {
        for (at, request) in list.iter().enumerate() {
            let later = list.get(at.saturating_add(1)..).unwrap_or_default();
            let rivals = rivals(ctx, request, later, from)?;
            match ask(ctx, request, pass, rivals)? {
                Asked::Taken => {}
                Asked::Waits => ctx.push_request(request.clone()),
            }
        }
    }
    Ok(())
}

/// The address a request asks an `Access` at, when it leaves the part open:
/// the part is an unknown of a binder its own call leaves out, which only
/// the token found fixes (`lang.md` 4.6).
///
/// # Cost
///
/// Two [`Ctx::force`] of the type of the request and of its part, and one more of
/// its address. Constant besides those.
///
/// # Called by
///
/// [`crate::memory::pieces`], [`crate::tokens::open_part`].
pub(crate) fn open_access<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    if request.fact || !crate::memory::addresses_are_values(ctx) {
        return Ok(None);
    }
    let access = ctx.cx().signature().builtins().global(Known::MemoryAccess);
    let Value::Rigid(Head::Global(id, ..), spine) = ctx.force(&request.ty)? else {
        return Ok(None);
    };
    let [Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    let [_, at, _, part] = args.as_ref() else {
        return Ok(None);
    };
    if Some(id) != access {
        return Ok(None);
    }
    Ok(match ctx.force(part)? {
        Value::Flex(meta, _) if request.own.contains(&meta) => Some(ctx.force(at)?),
        _ => None,
    })
}

/// The token a request asks any part of, when it leaves the part open: the
/// former of its type and the arguments that say which token it is, the
/// address of an `Access` and every argument but the part of an `Allocation`, a
/// `Stake` or a `Seen` (`lang.md` 4.6).
fn open_part<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
) -> Elab<'r, Option<(lus_core::value::Former, Vec<Value<'r>>)>> {
    if request.fact {
        return Ok(None);
    }
    let forced = ctx.force(&request.ty)?;
    let Some((former, args)) = lus_core::value::Former::of(&forced) else {
        return Ok(None);
    };
    let access = ctx.cx().signature().builtins().global(Known::MemoryAccess);
    if access.map(lus_core::value::Former::Global) == Some(former) {
        return Ok(open_access(ctx, request)?.map(|at| (former, vec![at])));
    }
    if crate::moves::parted(ctx, former).is_none() {
        return Ok(None);
    }
    let Some((part, which)) = args.split_last() else {
        return Ok(None);
    };
    Ok(match ctx.force(part)? {
        Value::Flex(meta, _) if request.own.contains(&meta) => Some((former, which.to_vec())),
        _ => None,
    })
}

/// Whether a request is for a token that is taken by part: an `Access`,
/// which its address chooses, an `Allocation`, a `Stake` or a `Seen`.
fn fit_by_part<'r>(ctx: &Ctx<'_, 'r>, asked: &Value<'r>) -> bool {
    fit_by_address(ctx, asked)
        || matches!(lus_core::value::Former::of(asked), Some((former, _))
            if crate::moves::parted(ctx, former).is_some())
}

/// The other requests of the same call that ask any part of what this one
/// asks any part of, and are not answered yet: the requests after it, and
/// the ones since `from` that wait (`lang.md` 4.6).
#[derive(Clone, Copy, Default)]
struct Rivals {
    /// How many are at its address or at a step below it. One token
    /// answers each of them and this one, so each takes a share of what is
    /// held.
    share: usize,
    /// Whether one is at a step above its address. That one takes its share
    /// of the token first, and this one is cut from the rest.
    above: bool,
}

/// The rivals of a request of an open part. A request of a fixed part has
/// none: it takes exactly its part.
fn rivals<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    later: &[Request<'r>],
    from: usize,
) -> Elab<'r, Rivals> {
    let mut rivals = Rivals::default();
    let Some((former, which)) = open_part(ctx, request)? else {
        return Ok(rivals);
    };
    let waiting: Vec<Request> = ctx
        .waiting_requests()
        .get(from..)
        .unwrap_or_default()
        .to_vec();
    // An `Access` and a `Device` are cut by field, by range and by cell: a
    // request at a step below or above another is answered by the same
    // token, cut down or mended (`lang.md` 4.6).
    let mine = crate::moves::at_record(ctx, &request.ty)?;
    let mut pieces: Option<Vec<Value>> = None;
    for other in later.iter().chain(waiting.iter()) {
        if other.origin != request.origin || other.callee != request.callee {
            continue;
        }
        let Some((theirs, others)) = open_part(ctx, other)? else {
            continue;
        };
        if theirs != former {
            continue;
        }
        let mut same = others.len() == which.len();
        for (one, other) in which.iter().zip(&others) {
            same = same && crate::call::converts_as_is(ctx, one, other)?;
        }
        if same {
            rivals.share = rivals.share.saturating_add(1);
            continue;
        }
        let (Some(mine), Some(theirs)) = (&mine, crate::moves::at_record(ctx, &other.ty)?) else {
            continue;
        };
        if below(ctx, &theirs.at, &mine.at)? {
            // A piece in scope between the two addresses answers the one
            // below, cut down where it needs: it takes no share of the
            // token at this address.
            let pieces = match &mut pieces {
                Some(pieces) => pieces,
                None => pieces.insert(pieces_below(ctx, request, &mine.at)?),
            };
            let mut covered = false;
            for piece in pieces.iter() {
                if at_or_below(ctx, &theirs.at, piece)? {
                    covered = true;
                    break;
                }
            }
            if !covered {
                rivals.share = rivals.share.saturating_add(1);
            }
        } else if below(ctx, &mine.at, &theirs.at)? {
            rivals.above = true;
        }
    }
    Ok(rivals)
}

/// The addresses of the tokens in scope, not used, of the former a request
/// asks, that are at a step below `at`: the pieces of a token at `at`.
fn pieces_below<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    at: &Value<'r>,
) -> Elab<'r, Vec<Value<'r>>> {
    let asked = ctx.force(&request.ty)?;
    let Some(taken) = crate::moves::at_record(ctx, &asked)?.map(|one| one.taken) else {
        return Ok(Vec::new());
    };
    let former = Some(former_of(&asked));
    let scan = scan_unused(ctx, request.limit, request.after, request.fact, former)?;
    let mut pieces = Vec::new();
    for candidate in scan.candidates.iter().filter(|one| one.used.is_none()) {
        let Some(held) = crate::moves::at_record(ctx, &candidate.ty)? else {
            continue;
        };
        if held.taken == taken && below(ctx, &held.at, at)? {
            pieces.push(held.at);
        }
    }
    Ok(pieces)
}

/// Whether the address `lower` is at a step below `upper`: one of the
/// steps above it on its path is `upper`, by conversion (`lang.md` 4.6).
fn below<'r>(ctx: &mut Ctx<'_, 'r>, lower: &Value<'r>, upper: &Value<'r>) -> Elab<'r, bool> {
    let mut same =
        |ctx: &mut Ctx<'_, 'r>, base: &Value<'r>| crate::call::converts_as_is(ctx, base, upper);
    let through = crate::address::Through::All;
    Ok(crate::address::above(ctx, lower, through, &mut same)?.is_some())
}

/// Whether the address `lower` is `upper`, by conversion, or at a step
/// below it.
fn at_or_below<'r>(ctx: &mut Ctx<'_, 'r>, lower: &Value<'r>, upper: &Value<'r>) -> Elab<'r, bool> {
    Ok(crate::call::converts_as_is(ctx, lower, upper)? || below(ctx, lower, upper)?)
}

/// Asks one request of the tokens in scope. `rivals` are the other
/// requests of its call that take a share of the token it asks.
///
/// The value at the end of a path that gives an `Exited` is never given: a
/// found field of its tuple that no token answers is the `match` with no
/// branch on that `Exited`, as the end is (`lang.md` 2.6). The error is
/// kept, for an end that turns out to give none.
fn ask<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    pass: Pass,
    rivals: Rivals,
) -> Elab<'r, Asked> {
    match ask_held(ctx, request, pass, rivals) {
        Err(ElabError::Plain(diagnostic))
            if diagnostic.code == codes::NO_ACCESS_HERE && ctx.stopping() && request.field =>
        {
            let Some(stopped) = exited_in_scope(ctx, request)? else {
                return Err(ElabError::Plain(diagnostic));
            };
            stopped_trace(ctx, request, stopped)?;
            stopped_answers(ctx, request, stopped)?;
            ctx.note_stopped(ElabError::Plain(diagnostic));
            Ok(Asked::Taken)
        }
        asked => asked,
    }
}

/// Asks one request of the tokens in scope, as [`ask`] does, and fails
/// where none answers.
fn ask_held<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    pass: Pass,
    rivals: Rivals,
) -> Elab<'r, Asked> {
    ctx.counts_mut().requests += 1;
    // A request at a step below another of its call waits for it: the one
    // above takes its share of the token first, and this one is cut from
    // what is left (`lang.md` 4.6). Where its statement ends it is asked
    // whatever waits.
    if rivals.above && pass != Pass::Last {
        return Ok(Asked::Waits);
    }
    let rivals = rivals.share;
    let asked = ctx.force(&request.ty)?;
    if let Value::Flex(..) = asked {
        return match pass {
            Pass::Last if request.fact => Ok(Asked::Taken),
            Pass::Last => Err(cannot_infer(ctx, request)),
            _ => Ok(Asked::Waits),
        };
    }
    if request.proposition {
        return proposition(ctx, request, &asked, pass);
    }
    // The tokens that may answer: not used, and of the former asked. What
    // an error names of the others is read where the error is made.
    let former = Some(former_of(&asked));
    let scan = scan_unused(ctx, request.limit, request.after, request.fact, former)?;
    let mut yes: Vec<&Candidate> = Vec::new();
    let mut fits: Vec<Fit> = Vec::new();
    let mut unknown: Vec<&Candidate> = Vec::new();
    let mut doubted: Vec<(&Candidate, Fit)> = Vec::new();
    let mut chosen: Vec<(&Candidate, Fit)> = Vec::new();
    for candidate in scan.candidates.iter().filter(|one| one.used.is_none()) {
        let mut fit = Fit::default();
        let last = pass == Pass::Last;
        let answer = match answers(ctx, request, &asked, &candidate.ty, last, &mut fit) {
            Err(ElabError::Core(CoreError::TooDeep)) => {
                let all = everything(ctx, request)?;
                return Err(compared_too_deep(no_token(
                    ctx, request, &asked, &all, true,
                )));
            }
            answer => answer?,
        };
        match answer {
            Answer::Yes => {
                yes.push(candidate);
                fits.push(fit);
            }
            Answer::Unknown => unknown.push(candidate),
            Answer::NotKnown => doubted.push((candidate, fit)),
            Answer::Chosen => chosen.push((candidate, fit)),
            Answer::No => {}
        }
    }
    // The candidates that answer a request for an `Access` are parts of
    // one access, at one address (`lang.md` 4.6). A request of an open
    // part takes all that is held, and shares it with the other requests
    // of its call that ask the same: a part is split in two halves, and
    // parts are joined, until each has one. A request of a fixed part
    // takes any part that is the one asked.
    // An `Allocation`, a `Stake` and a `Seen` are taken the same way: the
    // candidates that answer are parts of one token.
    let by_address = !request.fact && fit_by_part(ctx, &asked);
    if by_address
        && unknown.is_empty()
        && let (Some(first), Some(fit)) = (yes.first(), fits.first())
    {
        let open = open_part(ctx, request)?.is_some();
        let wanted = match open {
            true => rivals.saturating_add(1),
            false => 1,
        };
        if open && yes.len() < wanted {
            let all = everything(ctx, request)?;
            let otherwise = no_token(ctx, request, &asked, &all, pass == Pass::Last);
            return Err(moved(
                request,
                crate::moves::Kind::Split {
                    token: token_of(first),
                    parts: None,
                },
                otherwise,
            ));
        }
        if let (true, Some(second)) = (open && yes.len() > wanted, yes.get(1)) {
            let otherwise = several_answer(ctx, request, &yes);
            return Err(moved(
                request,
                crate::moves::Kind::Join {
                    left: token_of(first),
                    right: token_of(second),
                },
                otherwise,
            ));
        }
        take(ctx, request, first, fit)?;
        return Ok(Asked::Taken);
    }
    if let ([only], [fit], true) = (yes.as_slice(), fits.as_slice(), unknown.is_empty()) {
        take(ctx, request, only, fit)?;
        return Ok(Asked::Taken);
    }
    // A candidate proved at the address answers, whatever is known of the
    // others (`lang.md` 4.6).
    if let ([only], [fit], true) = (yes.as_slice(), fits.as_slice(), fit_by_address(ctx, &asked)) {
        take(ctx, request, only, fit)?;
        return Ok(Asked::Taken);
    }
    // A request of a fixed part whose address chose one token, held at more,
    // is answered by that token alone: it takes its part and leaves the rest
    // (`lang.md` 4.6). So it is split with the requests that one candidate
    // answers, before a request of the same call at a step below or above
    // cuts or mends that token, whatever the order of the binders.
    if pass == Pass::Unique
        && by_address
        && yes.is_empty()
        && unknown.is_empty()
        && doubted.is_empty()
        && let [(candidate, fit)] = chosen.as_slice()
        && matches!(fit.trouble, Some(crate::memory::Trouble::Part))
    {
        let all = everything(ctx, request)?;
        let split = another_part(ctx, request, &asked, candidate, &all)?;
        if let ElabError::Move(_) = split {
            return Err(split);
        }
    }
    if pass == Pass::Unique {
        return Ok(Asked::Waits);
    }
    if request.fact {
        return fact(ctx, request, &yes, &unknown, pass);
    }
    // A candidate that may answer once an unknown is fixed says nothing
    // before the statement ends.
    if pass == Pass::Rest && !unknown.is_empty() {
        return Ok(Asked::Waits);
    }
    let waits = pass == Pass::Rest && mentions_an_unknown(ctx, request, &asked)?;
    if yes.len() > 1 || (!yes.is_empty() && !unknown.is_empty()) {
        if waits {
            return Ok(Asked::Waits);
        }
        let all: Vec<&Candidate> = yes.iter().chain(unknown.iter()).copied().collect();
        return Err(several_answer(ctx, request, &all));
    }
    // Where the statement ends, one candidate that no argument rules out is
    // the only one that can answer: unification says whether it does, as it
    // finds what the request leaves open under a former (`lang.md` 2.3).
    // One that unification rules out is no candidate at all: the request is
    // then built where its type allows it, as when nothing was in scope. A
    // string literal gives its own access so, whatever token of another
    // address waits on an unknown beside it.
    if let [only] = unknown.as_slice() {
        match ctx.attempt(|ctx| take(ctx, request, only, &Fit::default())) {
            Ok(()) => return Ok(Asked::Taken),
            Err(ElabError::Mismatch(_)) => {}
            Err(other) => return Err(other),
        }
    } else if !unknown.is_empty() {
        return Err(cannot_infer(ctx, request));
    }
    // For an `Access` the address chooses the candidate (`lang.md` 4.6). One
    // that is chosen and holds another content or another part is not the
    // token asked, and one that is neither proved at the address nor apart
    // from it stops the search.
    if yes.is_empty() {
        // Parts of one address are joined when more is asked than one of
        // them has (`lang.md` 4.6).
        if let (true, Some((first, _)), Some((second, _))) =
            (by_address, chosen.first(), chosen.get(1))
        {
            let all = everything(ctx, request)?;
            let otherwise = no_token(ctx, request, &asked, &all, pass == Pass::Last);
            return Err(moved(
                request,
                crate::moves::Kind::Join {
                    left: token_of(first),
                    right: token_of(second),
                },
                otherwise,
            ));
        }
        if let Some((candidate, fit)) = chosen.first()
            && let Some(trouble) = &fit.trouble
        {
            if let crate::memory::Trouble::Part = trouble {
                let all = everything(ctx, request)?;
                let error = another_part(ctx, request, &asked, candidate, &all)?;
                // Less is held at the address than is asked. Pieces at the
                // steps below or above it are tokens at that address too,
                // once mended or cut: that move comes first, and the parts
                // are joined after it (`lang.md` 4.6).
                if let ElabError::Plain(otherwise) = &error
                    && by_address
                {
                    let held = unused_of(ctx, &all);
                    crate::memory::pieces(ctx, request, &asked, &held, otherwise)?;
                }
                return Err(error);
            }
            let steps = candidate.steps.to_vec();
            let text = path_text(ctx, candidate.root, &steps);
            let path = (candidate.root, steps.as_slice());
            return Err(crate::memory::in_the_way(
                ctx, request, path, &text, trouble,
            ));
        }
        if fit_by_address(ctx, &asked) {
            let all = everything(ctx, request)?;
            let held = unused_of(ctx, &all);
            // Pieces proved at the address answer, whatever is known of the
            // other candidates. Only where none does, a candidate that is
            // neither proved at the address nor apart from it stops the
            // search (`lang.md` 4.6): it is the error of a move that fails.
            let none = match doubted.first().and_then(|(_, fit)| fit.doubt.as_ref()) {
                Some(doubt) => crate::memory::not_known(ctx, request, doubt),
                None => no_token(ctx, request, &asked, &all, pass == Pass::Last),
            };
            if let ElabError::Plain(otherwise) = none {
                crate::memory::pieces(ctx, request, &asked, &held, &otherwise)?;
            }
        }
        // A `Device` is cut and mended by field as an access is, where no
        // `Device` at the address asked is in scope (`lang.md` 4.6).
        if chosen.is_empty() && is_device(ctx, &asked) {
            let all = everything(ctx, request)?;
            let held = unused_of(ctx, &all);
            let none = no_token(ctx, request, &asked, &all, pass == Pass::Last);
            if let ElabError::Plain(otherwise) = none {
                crate::memory::pieces(ctx, request, &asked, &held, &otherwise)?;
            }
        }
        if let Some((_, fit)) = doubted.first()
            && let Some(doubt) = &fit.doubt
        {
            // The question names the address of the candidate, and may
            // name the address of a second token through a hypothesis: the
            // fact of the pair is stated in front of the statement, and the
            // request is asked again under it (`lang.md` 4.6).
            let (question, held) = &doubt.question;
            crate::facts::pairs_read(ctx, question, request.origin, Some(held))?;
            // An address that is a `match`, or that an equation in scope
            // makes one, is answered under each case of its scrutinee
            // (`lang.md` 4.6).
            let made = (request.origin, request.name.as_str());
            if let Some(kind) = crate::cases::by_case(ctx, &asked, question, made)? {
                let otherwise = crate::memory::not_known(ctx, request, doubt);
                return Err(moved(request, kind, otherwise));
            }
            return Err(crate::memory::not_known(ctx, request, doubt));
        }
    }
    // Another request of the same call took the access this one asks: the
    // two ask more than there is (`lang.md` 4.6).
    if by_address
        && yes.is_empty()
        && chosen.is_empty()
        && doubted.is_empty()
        && unknown.is_empty()
        && let Some(error) = taken_by_its_call(ctx, request, &asked)?
    {
        return Err(error);
    }
    // No candidate answers: the request is built where its type allows it
    // (`lang.md` 4.6).
    match build(ctx, request, &asked, pass)? {
        Built::Made => return Ok(Asked::Taken),
        Built::Waits => return Ok(Asked::Waits),
        Built::Closed(type_con) => {
            return Err(built_outside(ctx, request, type_con));
        }
        Built::No => {}
    }
    if waits {
        return Ok(Asked::Waits);
    }
    let all = everything(ctx, request)?;
    let none = no_token(ctx, request, &asked, &all, pass == Pass::Last);
    Err(inside_a_token(ctx, request, &asked, &all, none)?)
}

/// A fact that the search reads, where more or fewer than one candidate
/// answers. A fact is copied and says the same whichever proof of it is
/// read, so the first that answers is taken. One that nothing answers stays
/// an unknown, as an implicit binder that nothing fixes does
/// (`lang.md` 2.3): a fact is never built.
fn fact<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    yes: &[&Candidate<'r>],
    unknown: &[&Candidate<'r>],
    pass: Pass,
) -> Elab<'r, Asked> {
    if pass != Pass::Last && !unknown.is_empty() {
        return Ok(Asked::Waits);
    }
    if let Some(first) = yes.first() {
        take(ctx, request, first, &Fit::default())?;
        return Ok(Asked::Taken);
    }
    // One fact that no argument rules out says what the request leaves open
    // under a constructor, when unification agrees.
    if let [only] = unknown {
        ctx.attempt(|ctx| take(ctx, request, only, &Fit::default()))
            .ok();
    }
    Ok(Asked::Taken)
}

/// A proposition of a call, asked of the hypotheses in scope
/// (`lang.md` 2.3). A goal form that holds no unknown is left to the
/// decisions of section 3. A type that holds no unknown is answered by the
/// innermost hypothesis of that type: any proof says the same. One that
/// still holds an unknown is answered only where the hypotheses that unify
/// with it all state one proposition, which then fixes the unknown; where
/// they state several, the call says which it means. One that nothing
/// answers stays an unknown, as an implicit binder that nothing fixes does.
fn proposition<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
    pass: Pass,
) -> Elab<'r, Asked> {
    let last = pass == Pass::Last;
    let known = crate::equal_types::is_known(ctx, asked)?;
    if known && crate::holes::decides_a_hole(ctx.cx(), asked, 0).is_some() {
        return Ok(Asked::Taken);
    }
    // A hypothesis fixes an unknown last: where the statement ends, after
    // unification, the tokens and the defaults fixed what they fix.
    if !known && !last {
        return Ok(Asked::Waits);
    }
    let scan = scan(ctx, request.limit, request.after, true)?;
    let mut found: Vec<&Candidate> = Vec::new();
    for candidate in scan.candidates.iter().rev() {
        let held = ctx.force(&candidate.ty)?;
        if !same_head(asked, &held) {
            continue;
        }
        if known {
            if crate::call::converts_as_is(ctx, asked, &held)? {
                found.push(candidate);
                break;
            }
            continue;
        }
        // A hypothesis answers when the two unify; one that only leaves an
        // equation waiting says nothing of what is asked.
        let unifies = ctx.probe(|ctx| {
            ctx.unify(request.origin, &held, &request.ty).is_ok()
                && ctx.waiting_equation().is_none()
        });
        if !unifies {
            continue;
        }
        // Two hypotheses of one proposition are one answer.
        let mut new = true;
        for one in &found {
            new = new && !crate::call::converts_as_is(ctx, &one.ty, &held)?;
        }
        if new {
            found.push(candidate);
        }
    }
    match found.as_slice() {
        [only] => {
            take(ctx, request, only, &Fit::default())?;
            Ok(Asked::Taken)
        }
        [] => Ok(Asked::Taken),
        _ => Err(several_propositions(ctx, request, &found)),
    }
}

/// Whether two types have one head: the same `type`, the same declared
/// former, or two types of one other kind, which only conversion tells
/// apart.
fn same_head<'r>(asked: &Value<'r>, held: &Value<'r>) -> bool {
    match (asked, held) {
        (Value::TypeCon(one, ..), Value::TypeCon(other, ..)) => one == other,
        (Value::Rigid(Head::Global(one, ..), _), Value::Rigid(Head::Global(other, ..), _)) => {
            one == other
        }
        (Value::Rigid(Head::Var(one), _), Value::Rigid(Head::Var(other), _)) => one == other,
        (Value::Pi(..), Value::Pi(..)) | (Value::TupleTy(..), Value::TupleTy(..)) => true,
        _ => false,
    }
}

/// LUS2002: several hypotheses in scope unify with a proposition that the
/// call leaves an unknown in, and they state different propositions
/// (`lang.md` 2.3).
fn several_propositions<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    found: &[&Candidate<'r>],
) -> ElabError<'r> {
    let texts: Vec<String> = found
        .iter()
        .map(|one| path_text(ctx, one.root, &one.steps.to_vec()))
        .collect();
    let asked = request.ty;
    let ty = asked_text(ctx, &asked);
    let loc = ctx.loc(request.origin);
    let name = &request.name;
    let listed: Vec<String> = texts.iter().map(|text| format!("`{text}`")).collect();
    ElabError::of(
        Diagnostic::new(
            codes::CANNOT_INFER,
            loc,
            format!(
                "cannot infer `{name}`: {} are each a `{ty}`; write `{name} = ...`",
                listed.join(", ")
            ),
        )
        .with_data("type", Data::str(ty))
        .with_data("binder", Data::str(name))
        .with_data("write", Data::str(format!("{name} = ...")))
        .with_data(
            "candidates",
            Data::List(texts.into_iter().map(Data::Str).collect()),
        ),
    )
}

/// The candidates of a scan that were not used.
fn unused_of<'r>(ctx: &Ctx<'_, 'r>, scan: &Scan<'r>) -> Vec<Unused<'r>> {
    scan.candidates
        .iter()
        .filter(|one| one.used.is_none())
        .map(|one| Unused {
            root: one.root,
            steps: one.steps.to_vec(),
            text: path_text(ctx, one.root, &one.steps.to_vec()),
            ty: one.ty,
        })
        .collect()
}

/// Whether a request is for a `Device`.
fn is_device<'r>(ctx: &Ctx<'_, 'r>, asked: &Value<'r>) -> bool {
    let device = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::DeviceDevice);
    device.is_some() && matches!(asked, Value::TypeCon(id, ..) if Some(*id) == device)
}

/// Whether a request is for an `Access`, which its address chooses.
fn fit_by_address<'r>(ctx: &Ctx<'_, 'r>, asked: &Value<'r>) -> bool {
    let access = ctx.cx().signature().builtins().global(Known::MemoryAccess);
    crate::memory::addresses_are_values(ctx)
        && matches!(asked, Value::Rigid(Head::Global(id, ..), _) if Some(*id) == access)
}

/// Whether the type a request asks mentions an unknown that the rest of the
/// statement may still fix.
fn mentions_an_unknown<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
) -> Elab<'r, bool> {
    let depth = ctx.depth();
    let (cx, _) = ctx.core_mut();
    let metas = crate::unify::mentioned_metas(cx, depth, asked)?;
    Ok(metas.iter().any(|meta| !request.own.contains(meta)))
}

// ---- the candidates ------------------------------------------------------------

/// The path a term is: the local it starts at and the fields it goes
/// through. A name the checker bound to a path is that path.
///
/// # Cost
///
/// Reads the term down its projections to the variable, at most
/// `MAX_PATH` of them, and then through the names that are bound to
/// a path, at most as many again, one lookup of a local each. Linear in the length
/// of the path.
///
/// # Called by
///
/// [`crate::tokens::used`], [`crate::tokens::used_by`],
/// [`crate::tokens::used_by_kept`], [`crate::tokens::not_used_whole`].
pub fn path_of<'r>(ctx: &Ctx<'_, 'r>, term: TermId) -> Option<(Lvl, Vec<u32>)> {
    let (root, fields) = chain_of(ctx, term, 0)?;
    Some(through_aliases(ctx, root, fields))
}

/// The variable a term starts at and the fields it projects, when it is a
/// path.
fn chain_of<'r>(ctx: &Ctx<'_, 'r>, term: TermId, rec: u32) -> Option<(Lvl, Vec<u32>)> {
    if rec >= crate::path::MAX_PATH {
        return None;
    }
    match ctx.cx().store().term(term)? {
        Term::Var(ix) => Some((Lvl::of_index(ctx.depth(), ix)?, Vec::new())),
        Term::Proj(base, number, _) => {
            let (root, mut fields) = chain_of(ctx, base, rec.saturating_add(1))?;
            fields.push(number);
            Some((root, fields))
        }
        _ => None,
    }
}

/// A path read through the names the checker bound to a path, with no
/// binding of the core: `y.f`, with `y` such a name for `x.g`, is `x.g.f`.
/// A binding `y = x.g;` of the source moves `x.g` into `y`, so `y.f` stays.
fn through_aliases<'r>(ctx: &Ctx<'_, 'r>, root: Lvl, fields: Vec<u32>) -> (Lvl, Vec<u32>) {
    let mut root = root;
    let mut fields = fields;
    // A binding names a local bound before it, so the walk ends.
    for _ in 0..crate::path::MAX_PATH {
        let Some(local) = ctx.local_at(root) else {
            break;
        };
        let LocalKind::Defined(value) = &local.kind else {
            break;
        };
        // A binding the core makes too took the value: a use of it is its
        // own (`lang.md` 4.6).
        if local.moved_in {
            break;
        }
        let Some((inner, mut before)) = path_of_value(value) else {
            break;
        };
        before.extend(fields);
        root = inner;
        fields = before;
    }
    (root, fields)
}

/// The path a value is, when it is a variable under projections.
fn path_of_value<'r>(value: &Value<'r>) -> Option<(Lvl, Vec<u32>)> {
    let Value::Rigid(Head::Var(level), spine) = value else {
        return None;
    };
    let mut fields = Vec::with_capacity(spine.len());
    for elim in spine {
        match elim {
            Elim::Proj(number, _) => fields.push(*number),
            _ => return None,
        }
    }
    Some((*level, fields))
}

/// Says that the path a term is was used where the program runs, when the
/// term is a path: a token, or a value that holds tokens, went there.
///
/// # Cost
///
/// One [`path_of`] and one [`note_use`]. `note_use` reads every local before the
/// body of the function the term stands in, and every use noted so far, to see
/// that this one is not noted yet: linear in the locals outside the body and in
/// the uses, for each use. A name bound by `as` to a value taken apart notes each
/// of its fields as well.
///
/// # Called by
///
/// [`crate::expr::check`], [`crate::expr::infer`],
/// `crate::expr::check_path`, `crate::expr::infer_path`,
/// `crate::expr::local_value`.
pub fn used<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId, at: Loc) {
    if ctx.position() != Position::Runtime {
        return;
    }
    let Some((root, fields)) = path_of(ctx, term) else {
        return;
    };
    note_use(ctx, root, fields, at, None);
}

/// The same for a token that a move of the checker took, which a message
/// names by `by`.
///
/// # Cost
///
/// As [`used`]: one [`path_of`] and one [`note_use`], which reads the locals
/// outside the body and the uses noted so far.
///
/// # Called by
///
/// `crate::moves::cut`, `crate::moves::split`, `crate::moves::join`,
/// `crate::moves::mend`, `crate::moves::one_token`.
pub fn used_by<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId, at: Loc, by: &str) {
    let Some((root, fields)) = path_of(ctx, term) else {
        return;
    };
    let by = By {
        text: by.to_string(),
        back: true,
    };
    note_use(ctx, root, fields, at, Some(by));
}

/// The same for a use that keeps the token: a split by case, a fact of two
/// tokens, a freeze, and the bytes of a cell taken as it or the other way
/// (`lang.md` 4.6). Where the token went is this use.
///
/// # Cost
///
/// As [`used`]: one [`path_of`] and one [`note_use`], which reads the locals
/// outside the body and the uses noted so far.
///
/// # Called by
///
/// [`crate::cases::split_by_case`], `crate::facts::stated_but`,
/// `crate::moves::as_bytes`, `crate::moves::as_value`,
/// `crate::moves::frozen_again`.
pub fn used_by_kept<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId, at: Loc, by: &str) {
    let Some((root, fields)) = path_of(ctx, term) else {
        return;
    };
    let by = By {
        text: by.to_string(),
        back: false,
    };
    note_use(ctx, root, fields, at, Some(by));
}

/// Asks a request that the checker makes itself, where nothing more will be
/// known of it: it is answered, or it is the error of a request that
/// nothing answers.
///
/// # Cost
///
/// One `ask` with nothing more to wait for: it forces the type, reads the scope
/// once with [`crate::tokens::scope::read`], asks each unused candidate of the
/// former by conversion, and takes the token that answers. A request nothing
/// answers is built or is the error, whose text reads the whole scope again.
///
/// # Called by
///
/// `crate::memory::ends`.
pub fn ask_last<'r>(ctx: &mut Ctx<'_, 'r>, request: &Request<'r>) -> Elab<'r, ()> {
    match ask(ctx, request, Pass::Last, Rivals::default())? {
        Asked::Taken => Ok(()),
        Asked::Waits => Err(cannot_infer(ctx, request)),
    }
}

/// The path of a candidate.
fn token_of<'r>(candidate: &Candidate<'r>) -> crate::moves::Token {
    crate::moves::Token {
        root: candidate.root,
        steps: candidate.steps.to_vec(),
    }
}

/// A request that a move of the checker answers. `otherwise` is its error
/// where no statement stands around it.
fn moved<'r>(
    request: &Request<'r>,
    kind: crate::moves::Kind<'r>,
    otherwise: ElabError<'r>,
) -> ElabError<'r> {
    match otherwise {
        ElabError::Plain(otherwise) => ElabError::Move(Box::new(crate::moves::Move {
            kind,
            at: request.origin,
            binder: request.name.clone(),
            otherwise: *otherwise,
        })),
        other => other,
    }
}

/// The error of a request for a fixed part of an `Access` whose address
/// chose one candidate of another part, or of an `Allocation`, a `Stake` or a
/// `Seen` held at another part (`lang.md` 4.6): a part that is
/// more than is asked is split, and the request takes exactly what it
/// asks. A part that is less is LUS4019, with where each part went.
fn another_part<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
    candidate: &Candidate<'r>,
    scan: &Scan<'r>,
) -> Elab<'r, ElabError<'r>> {
    let part_of = |ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>| -> Elab<'r, Option<Value<'r>>> {
        let forced = ctx.force(ty)?;
        Ok(lus_core::value::Former::of(&forced).and_then(|(_, args)| args.last().cloned()))
    };
    let (Some(wanted), Some(held)) = (part_of(ctx, asked)?, part_of(ctx, &candidate.ty)?) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let otherwise = not_whole(ctx, request, asked, (&wanted, Some(&held)), scan)?;
    // The move is made after the statement is taken back, where an unknown
    // of this call stands for nothing: the part asked is written with what
    // each unknown was solved to.
    let wanted = {
        let written = ctx.quote(&wanted)?;
        ctx.eval(written)?
    };
    Ok(match crate::moves::rest_of(ctx, &wanted, &held)? {
        Some(rest) => moved(
            request,
            crate::moves::Kind::Split {
                token: token_of(candidate),
                parts: Some((wanted, rest)),
            },
            otherwise,
        ),
        None => otherwise,
    })
}

/// LUS4019 for a request whose access went to another binder of the same
/// call: nothing of it is here, and the error says so. `None` when no
/// token at the address went to the call.
fn taken_by_its_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
) -> Elab<'r, Option<ElabError<'r>>> {
    let scan = &everything(ctx, request)?;
    let at = ctx.loc(request.origin);
    let mut found = false;
    for candidate in &scan.candidates {
        let Some(used) = &candidate.used else {
            continue;
        };
        if used.at != at || used.by != request_by(request) || request.callee.is_none() {
            continue;
        }
        let mut fit = Fit::default();
        if matches!(
            answers(ctx, request, asked, &candidate.ty, true, &mut fit),
            Ok(Answer::Yes | Answer::Chosen)
        ) {
            found = true;
        }
    }
    if !found {
        return Ok(None);
    }
    let wanted = lus_core::value::Former::of(asked).and_then(|(_, args)| args.last().cloned());
    let Some(wanted) = wanted else {
        return Ok(None);
    };
    let wanted = ctx.force(&wanted)?;
    // A part that the token found would fix is written as it is asked.
    if !crate::equal_types::is_known(ctx, &wanted)? {
        return Ok(None);
    }
    not_whole(ctx, request, asked, (&wanted, None), scan).map(Some)
}

/// LUS4019: a part is asked and less is held, with where each part went
/// (`lang.md` 4.6): "`data` needs part 1: 1/2 is here, 1/2 went to
/// `keep_half` at line 8".
fn not_whole<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
    (wanted, held): (&Value<'r>, Option<&Value<'r>>),
    scan: &Scan<'r>,
) -> Elab<'r, ElabError<'r>> {
    let names = ctx.names();
    let wanted = ctx.show(wanted, &names);
    let here = match held {
        Some(held) => ctx.show(held, &names),
        None => "nothing".to_string(),
    };
    let mut went = Vec::new();
    for candidate in &scan.candidates {
        let Some(used) = &candidate.used else {
            continue;
        };
        if crate::memory::gives_back(used.by.as_ref()) {
            continue;
        }
        let mut fit = Fit::default();
        if !matches!(
            answers(ctx, request, asked, &candidate.ty, true, &mut fit),
            Ok(Answer::Yes | Answer::Chosen)
        ) {
            continue;
        }
        let forced = ctx.force(&candidate.ty)?;
        let part = lus_core::value::Former::of(&forced).and_then(|(_, args)| args.last().cloned());
        let part = match part {
            Some(part) => ctx.show(&part, &names),
            None => continue,
        };
        let line = line_of(ctx, used.at);
        went.push(match &used.by {
            Some(by) => format!("{part} went to `{by}` at line {line}"),
            None => format!("{part} was used at line {line}"),
        });
    }
    let subject = match crate::memory::asking(ctx) {
        Some(place) => place,
        None => request.name.clone(),
    };
    let mut message = format!("`{subject}` needs part {wanted}: {here} is here");
    for one in &went {
        message.push_str(", ");
        message.push_str(one);
    }
    let mut diagnostic = Diagnostic::new(codes::ACCESS_NOT_WHOLE, ctx.loc(request.origin), message)
        .with_data("binder", Data::str(&request.name))
        .with_data("part", Data::str(here));
    if !went.is_empty() {
        diagnostic = diagnostic.with_data(
            "went",
            Data::List(went.into_iter().map(Data::Str).collect()),
        );
    }
    Ok(ElabError::of(diagnostic))
}

/// The type of the token of a declared former in scope whose address is
/// `at`, by conversion: what the access to a cell says of it where the
/// checker stands, with nothing taken (`lang.md` 2.10).
///
/// # Cost
///
/// One [`Ctx::quote`] of the address and one read of the scope for the tokens of
/// the former, then a [`Ctx::force`] and one conversion of the address for each
/// unused candidate, until one fits.
///
/// # Called by
///
/// `crate::memory::erased_content`, [`crate::memory::write_statement`].
pub fn token_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    former: lus_core::value::Former,
    at: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Value<'r>>> {
    // Nothing is asked: the request only says what the scope is read for.
    let node = ctx.quote(at)?;
    let request = Request {
        name: String::new(),
        callee: None,
        back: false,
        ty: *at,
        stands_for: *at,
        node,
        origin,
        limit: ctx.locals_len(),
        depth: ctx.depth(),
        builds: 0,
        within: None,
        own: Rc::from(Vec::new()),
        fact: false,
        proposition: false,
        after: None,
        field: false,
    };
    let scan = scan_unused(ctx, request.limit, None, request.fact, Some(former.into()))?;
    for candidate in scan.candidates.iter().filter(|one| one.used.is_none()) {
        let forced = ctx.force(&candidate.ty)?;
        let Some(args) = former.arguments(&forced) else {
            continue;
        };
        if let Some(address) = args.get(1)
            && crate::call::converts_as_is(ctx, address, at)?
        {
            return Ok(Some(candidate.ty));
        }
    }
    Ok(None)
}

/// The term, the value and the type of the token at a path, where the
/// checker stands.
///
/// # Cost
///
/// For each field of the path, one [`Ctx::force`] of the type and
/// [`crate::path::fields_of`], which reads every field of the record at that
/// step, and one projection. So linear in the length of the path times the size of
/// the records on it.
///
/// # Called by
///
/// `crate::moves::cut`, `crate::moves::split`, `crate::moves::join`,
/// [`crate::cases::split_by_case`], `crate::meets::at_its_path`.
/// The steps from the local at `root` through the fields numbered
/// `fields`, with the name of each field.
pub fn steps_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    root: Lvl,
    fields: &[u32],
) -> Elab<'r, Vec<(u32, Name)>> {
    let Some(local) = ctx.local_at(root).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut value = match &local.kind {
        crate::ctx::LocalKind::Defined(defined) if !fields.is_empty() => *defined,
        _ => Value::var(root),
    };
    let mut ty = local.ty;
    let mut steps = Vec::with_capacity(fields.len());
    for number in fields {
        let forced = ctx.force(&ty)?;
        let found = crate::path::fields_of(ctx, &forced, &value)?
            .and_then(|all| all.into_iter().find(|field| field.number == *number))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        value = lus_core::eval::project(ctx.cx(), value, *number, found.name)?;
        ty = found.ty;
        steps.push((*number, found.name));
    }
    Ok(steps)
}

pub fn at_path<'r>(
    ctx: &mut Ctx<'_, 'r>,
    root: Lvl,
    steps: &[(u32, Name)],
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>, Value<'r>)> {
    let Some(ix) = root.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(local) = ctx.local_at(root).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut term = ctx.add(Term::Var(ix), origin);
    // A binding is transparent (`lang.md` 2.7): the types of the fields of
    // a local that a binding defines are read off its value, which names
    // only what the scope of an unknown holds.
    let mut value = match &local.kind {
        crate::ctx::LocalKind::Defined(defined) if !steps.is_empty() => *defined,
        _ => Value::var(root),
    };
    let mut ty = local.ty;
    for (number, name) in steps {
        let forced = ctx.force(&ty)?;
        let found = crate::path::fields_of(ctx, &forced, &value)?
            .and_then(|fields| fields.into_iter().find(|field| field.number == *number))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        term = ctx.add(Term::Proj(term, *number, *name), origin);
        value = lus_core::eval::project(ctx.cx(), value, *number, *name)?;
        ty = found.ty;
    }
    Ok((term, value, ty))
}

/// Where each token of a declared former whose address is `at` went, when
/// it was used and did not come back at that address.
///
/// # Cost
///
/// Reads the scope once, with the tokens that were used (`scan`), and for each used
/// token of the former one [`Ctx::force`] of its type and one conversion of the
/// address. Linear in the tokens in scope.
///
/// # Called by
///
/// `crate::moves::not_held`.
pub fn went_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    former: lus_core::value::Former,
    at: &Value<'r>,
) -> Elab<'r, Vec<String>> {
    let scan = scan(ctx, ctx.locals_len(), None, false)?;
    let mut went = Vec::new();
    for candidate in &scan.candidates {
        let Some(used) = &candidate.used else {
            continue;
        };
        if crate::memory::gives_back(used.by.as_ref()) {
            continue;
        }
        let forced = ctx.force(&candidate.ty)?;
        let Some(args) = former.arguments(&forced) else {
            continue;
        };
        if let Some(address) = args.get(1)
            && crate::call::converts_as_is(ctx, address, at)?
        {
            went.push(went_text(ctx, candidate, used));
        }
    }
    Ok(went)
}

/// Takes back the use of a path that was noted since `from`, where the
/// path turned out to be the base of a longer one: `v.f` is a use of that
/// one field and of no other (`lang.md` 2.10).
///
/// # Cost
///
/// One [`path_of`], and then takes the uses noted since `from` off the list and
/// notes back the ones that remain: linear in the uses noted since `from`.
///
/// # Called by
///
/// `crate::path::path_base`.
pub fn not_used_whole<'r>(ctx: &mut Ctx<'_, 'r>, from: usize, term: TermId) {
    let Some((root, fields)) = path_of(ctx, term) else {
        return;
    };
    let mut since = ctx.take_token_uses(from);
    since.retain(|one| one.root != root || one.fields != fields);
    for one in since {
        ctx.note_token_use(one);
    }
}

/// Notes one use, once. A function captures no token, so what its body
/// mentions of the scope around it is no use of it (`lang.md` 2.5).
fn note_use<'r>(ctx: &mut Ctx<'_, 'r>, root: Lvl, fields: Vec<u32>, at: Loc, by: Option<By>) {
    let first = ctx.body_first();
    let outside = ctx
        .locals()
        .iter()
        .take(first)
        .any(|local| local.kind.binds() && local.level == root);
    if outside {
        return;
    }
    // Only a token, or a value that may hold one, is looked for again.
    if !ctx
        .local_at(root)
        .is_some_and(|local| local.tracked || local.once)
    {
        return;
    }
    // A body read for the tokens it takes of the scope around it notes
    // each one (`lang.md` 4.8).
    ctx.note_kept_taken(root, &fields);
    let known = ctx
        .token_uses()
        .iter()
        .any(|one| one.root == root && one.fields == fields && one.at == at);
    if known {
        return;
    }
    // A name that `as` gave to a value taken apart is the constructor
    // applied to its fields: using the name is one use of every field
    // (`lang.md` 2.6), and a field left out of the pattern is in scope by
    // itself too.
    let parts: Vec<(Lvl, Vec<u32>)> = match ctx.local_at(root).map(|local| &local.kind) {
        Some(LocalKind::Defined(Value::Ctor(_, args, ..))) if fields.is_empty() => {
            args.iter().filter_map(path_of_value).collect()
        }
        _ => Vec::new(),
    };
    ctx.note_token_use(TokenUse {
        root,
        fields,
        at,
        by: by.clone(),
    });
    for (part, steps) in parts {
        let (part, steps) = through_aliases(ctx, part, steps);
        note_use(ctx, part, steps, at, by.clone());
    }
}

/// Says that a `match` or a pattern takes the value at a path apart: that
/// is the one use of it (`lang.md` 2.6).
///
/// # Cost
///
/// One walk through the aliases of the path and one `note_use`, which reads the
/// locals outside the body and the uses noted so far.
///
/// # Called by
///
/// `crate::matching::hold_fields`, [`crate::matching::open_token`],
/// `crate::matching::left_out_under_as`, [`crate::memory::with_tuple`].
pub fn taken_apart<'r>(ctx: &mut Ctx<'_, 'r>, root: Lvl, fields: &[u32], at: Loc) {
    let (root, fields) = through_aliases(ctx, root, fields.to_vec());
    note_use(ctx, root, fields, at, None);
}

/// How the value at a path is held: `tracked`, in the program, or neither,
/// which is `None`. The local is read at its own flag and each field by the
/// table of `lang.md` 2.4.
///
/// # Cost
///
/// Goes through the aliases of the path, and for each field on it forces the
/// type, copies the binders of the record, reads all its fields with
/// [`crate::path::fields_of`], asks [`held_in`] of the field and projects. Linear
/// in the length of the path times the size of the records on it.
///
/// # Called by
///
/// `crate::matching::hold_fields`, [`crate::matching::open_token`].
pub fn held_at<'r>(ctx: &mut Ctx<'_, 'r>, root: Lvl, fields: &[u32]) -> Elab<'r, Option<Held>> {
    let (root, fields) = through_aliases(ctx, root, fields.to_vec());
    let Some(local) = ctx.local_at(root).cloned() else {
        return Ok(None);
    };
    let Some(mut held) = held_of_local(&local) else {
        return Ok(None);
    };
    let mut value = Value::var(root);
    let mut ty = local.ty;
    for number in fields {
        let forced = ctx.force(&ty)?;
        let Some(binders) = record_binders(ctx, &forced) else {
            return Ok(None);
        };
        let Some(found) = crate::path::fields_of(ctx, &forced, &value)? else {
            return Ok(None);
        };
        let at = number as usize;
        let (Some(binder), Some(field)) = (binders.get(at), found.get(at)) else {
            return Ok(None);
        };
        let Some(inner) = held_in(ctx, held, binder.written, &field.ty)? else {
            return Ok(None);
        };
        held = inner;
        value = lus_core::eval::project(ctx.cx(), value, field.number, field.name)?;
        ty = field.ty;
    }
    Ok(Some(held))
}

/// How a local holds its value, for the search: `None` for one that only
/// mentions it, or that holds nothing used once.
fn held_of_local<'r>(local: &crate::ctx::Local<'r>) -> Option<Held> {
    if local.tracked {
        return Some(Held::Tracked);
    }
    if local.key {
        return None;
    }
    local.once.then_some(Held::Program)
}

/// How a field is held in a value held so (the table of `lang.md` 2.4), for
/// the search: `None` for a field that holds no token.
///
/// # Cost
///
/// One class read of the type of the field, [`crate::roles::class_here`] or
/// [`crate::roles::held_once`].
///
/// # Called by
///
/// `crate::matching::hold_fields`, [`crate::matching::open_token`],
/// [`crate::tokens::held_at`].
pub fn held_in<'r>(
    ctx: &Ctx<'_, 'r>,
    holder: Held,
    written: Written,
    ty: &Value<'r>,
) -> Elab<'r, Option<Held>> {
    if written == Written::Ghost {
        return Ok(None);
    }
    Ok(match holder {
        Held::Tracked => crate::roles::held_once(ctx, ty)?.then_some(Held::Tracked),
        Held::Program => match crate::roles::class_here(ctx, ty)? {
            // A mark is read at each instance: on a type of class `ghost` there
            // the field holds a fact (`lang.md` 1.2).
            _ if written == Written::Tracked => {
                crate::roles::held_once(ctx, ty)?.then_some(Held::Tracked)
            }
            Class4::Tracked => Some(Held::Tracked),
            Class4::One | Class4::Unknown => Some(Held::Program),
            Class4::Zero | Class4::Many => None,
        },
    })
}

/// The binders of the fields a path reaches in a value of this type, and
/// the search with it: a tuple type, or a type with one constructor, visible
/// here, whatever index it refines (`lang.md` 2.10, 4.6).
fn record_binders<'r>(ctx: &Ctx<'_, 'r>, forced: &Value<'r>) -> Option<Vec<Binder>> {
    let telescope = match forced {
        Value::TupleTy(closure, _) => closure.telescope,
        Value::TypeCon(type_con, ..) => {
            let ctor = crate::path::the_one_constructor(ctx, *type_con)?;
            ctx.cx().signature().ctor(ctor)?.own_fields
        }
        _ => return None,
    };
    Some(ctx.cx().store().telescope(telescope)?.to_vec())
}

/// Whether the body being elaborated holds a token, or a value that may
/// hold one, in scope: only then may a request need one taken apart.
///
/// # Cost
///
/// Walks the locals of the body from its start until one holds a token:
/// linear in the locals, and it stops at the first.
///
/// # Called by
///
/// [`crate::facts::pairs_read`], `crate::facts::stated_but`,
/// `crate::moves::retried_at`.
pub fn holds_any<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    ctx.locals()
        .iter()
        .skip(ctx.body_first())
        .any(|local| local.kind.binds() && held_of_local(local).is_some())
}

/// Whether a local from `from` on holds a token, or a value that may hold
/// one: what a binding that brought them gave.
///
/// # Cost
///
/// Walks the locals from `from` until one holds a token: linear in the locals
/// after it, and it stops at the first.
///
/// # Called by
///
/// `crate::hoist::after_one`.
pub fn holds_any_from<'r>(ctx: &Ctx<'_, 'r>, from: usize) -> bool {
    ctx.locals()
        .iter()
        .skip(from.max(ctx.body_first()))
        .any(|local| local.kind.binds() && held_of_local(local).is_some())
}

/// Everything in scope that a request may look at: the tokens below its
/// limit and after the binders of the function body it stands in, which
/// captures none (`lang.md` 2.5), and the ones from `after` on, which a
/// move of the checker brought. For a fact, every value in scope.
fn scan<'r>(
    ctx: &mut Ctx<'_, 'r>,
    limit: usize,
    after: Option<usize>,
    fact: bool,
) -> Elab<'r, Scan<'r>> {
    scope::read(ctx, limit, after, fact, Wanted::All)
}

/// The tokens in scope that no use covers. With a former, only the ones
/// whose type former may be that one: the others answer no request for it
/// ([`may_answer`]).
fn scan_unused<'r>(
    ctx: &mut Ctx<'_, 'r>,
    limit: usize,
    after: Option<usize>,
    fact: bool,
    former: Option<Former>,
) -> Elab<'r, Scan<'r>> {
    scope::read(ctx, limit, after, fact, Wanted::Unused(former))
}

/// Everything a request may look at, used or not: what its error names.
fn everything<'r>(ctx: &mut Ctx<'_, 'r>, request: &Request<'r>) -> Elab<'r, Scan<'r>> {
    scan(ctx, request.limit, request.after, request.fact)
}

/// One value of the scope and the fields under it. `held` is how the value
/// is held, and `None` where a fact is looked for, which every value may
/// be.
///
/// Every field is read, however deep. A field whose type is the type of a
/// value above it on the path holds itself, and its fields would have no
/// end: it is a candidate, and the walk does not go into it. Only a declared
/// `type` can hold itself: a tuple type is what a term computes, and a term
/// that computes a type ends, so its fields end too. A `Filled` of a closed
/// array of `n` cells is a tuple `n` deep. A declared `type` met at other
/// indices [`crate::path::MAX_SELF`] times on the path is not gone into
/// either: indices that never come back would make the walk endless.
///
/// # Cost
///
/// One forcing of the type, and for a record one [`crate::path::fields_of`]
/// and a walk of each field. A declared `type` is compared by conversion with
/// each value above it on the path that is of the same former, at most
/// [`crate::path::MAX_SELF`] of them; a tuple type is compared with none, so
/// a chain of tuples `n` deep costs `n` steps and no conversion.
///
/// # Called by
///
/// [`fields_of_node`], `crate::tokens::scope::read_under`.
fn walk<'r>(
    ctx: &mut Ctx<'_, 'r>,
    node: Candidate<'r>,
    held: Option<Held>,
    out: &mut Scan<'r>,
    above: &mut Vec<Value<'r>>,
) -> Elab<'r, ()> {
    if above.len() >= lus_term::error::MAX_DEPTH as usize {
        out.cut = true;
        return Ok(());
    }
    let forced = ctx.force(&node.ty)?;
    let mut node = node;
    node.former = former_of(&forced);
    if held != Some(Held::Program) {
        out.candidates.push(node.clone());
    }
    let Some(binders) = record_binders(ctx, &forced) else {
        if let (Some(Held::Tracked), Value::TypeCon(type_con, ..)) = (held, &forced) {
            out.wholes.push(Whole {
                at: node,
                type_con: *type_con,
            });
        }
        return Ok(());
    };
    if let Value::TypeCon(former, ..) = &forced {
        let mut met = 0;
        for one in above.iter() {
            if !matches!(one, Value::TypeCon(other, ..) if other == former) {
                continue;
            }
            met += 1;
            if met >= crate::path::MAX_SELF || crate::call::converts_as_is(ctx, one, &forced)? {
                out.cut = true;
                return Ok(());
            }
        }
    }
    let Some(fields) = crate::path::fields_of(ctx, &forced, &node.value)? else {
        return Ok(());
    };
    above.push(forced);
    let walked = fields_of_node(ctx, &node, held, (&binders, fields), out, above);
    above.pop();
    walked
}

/// The walk of each field of a record `node`, under `above`.
fn fields_of_node<'r>(
    ctx: &mut Ctx<'_, 'r>,
    node: &Candidate<'r>,
    held: Option<Held>,
    (binders, fields): (&[Binder], Vec<crate::path::Field<'r>>),
    out: &mut Scan<'r>,
    above: &mut Vec<Value<'r>>,
) -> Elab<'r, ()> {
    for (binder, field) in binders.iter().zip(fields) {
        let inner = match held {
            Some(held) => match held_in(ctx, held, binder.written, &field.ty)? {
                Some(inner) => Some(inner),
                None => continue,
            },
            None => None,
        };
        let value = lus_core::eval::project(ctx.cx(), node.value, field.number, field.name)?;
        let next = Candidate {
            root: node.root,
            steps: node.steps.then(field.number, field.name),
            value,
            ty: field.ty,
            used: None,
            former: Former::Other,
        };
        walk(ctx, next, inner, out, above)?;
    }
    Ok(())
}

/// The name of the binding that holds what a call gives, where the program
/// wrote none: the call as the source writes it, which no program can
/// write as a name (`lang.md` 2.7). The core term of the call is no name: it
/// writes the unknowns it solved, the arguments the callee finds, and each
/// token the call found by the name of the call that gave it, so it grows
/// with the body before it. Where the text is not to be had, as in a call
/// the checker writes, the core term is printed.
///
/// # Cost
///
/// Takes the text of the call from its source and lexes it once with
/// `written_once`, so linear in the length of the text; where the text is not to
/// be had it prints the whole core term of the call, which grows with the body
/// before it (it names the tokens the call found by the calls that gave them),
/// and tries the rule of each call in it whose rule waited
/// (`lus_core::quote::printed_calls`). One [`Ctx::made_name`] either way.
///
/// # Called by
///
/// `crate::block::one_statement`, `crate::hoist::one_call`,
/// `crate::memory::bind_alloca`.
pub fn name_of_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: lus_syntax::ast::ExprId,
    term: TermId,
) -> Name {
    let loc = ctx.expr_loc(expr);
    let text = ctx.session().sources.text(loc.file);
    let written = text
        .get(loc.span.start as usize..loc.span.end as usize)
        .and_then(|text| written_once(loc.file, text));
    if let Some(written) = written {
        return ctx.made_name(&written);
    }
    let names = ctx.names();
    let text = ctx.print_computed(term, &names);
    ctx.made_name(&text)
}

/// The text of an expression in one form, whatever its layout: its tokens
/// with no comment, one space where the source had any, none inside the
/// parentheses and brackets, and no comma before a closing one. `None` for
/// text with no token or one that does not lex.
fn written_once(file: lus_diag::span::FileId, text: &str) -> Option<String> {
    use lus_syntax::token::TokenKind;
    let (tokens, errors) = lus_syntax::lexer::lex(file, text);
    if !errors.is_empty() {
        return None;
    }
    let tokens: Vec<_> = tokens
        .into_iter()
        .filter(|token| token.kind != TokenKind::Eof)
        .collect();
    let mut out = String::new();
    let mut before: Option<(TokenKind, u32)> = None;
    for (at, token) in tokens.iter().enumerate() {
        let closes = |kind: TokenKind| matches!(kind, TokenKind::RParen | TokenKind::RBracket);
        let next = tokens.get(at.saturating_add(1)).map(|next| next.kind);
        if token.kind == TokenKind::Comma && next.is_some_and(closes) {
            continue;
        }
        if let Some((kind, end)) = before {
            let gap = token.span.start > end;
            let opens = matches!(kind, TokenKind::LParen | TokenKind::LBracket);
            let tight = opens || closes(token.kind) || token.kind == TokenKind::Comma;
            if (gap && !tight) || (kind == TokenKind::Comma && !closes(token.kind)) {
                out.push(' ');
            }
        }
        out.push_str(text.get(token.span.start as usize..token.span.end as usize)?);
        before = Some((token.kind, token.span.end));
    }
    if out.is_empty() {
        return None;
    }
    Some(out)
}

/// Whether a value of this type holds a token where it stands in the
/// program: it is one, or it is a record with a field that is one
/// (`lang.md` 4.6).
///
/// # Cost
///
/// One class read with [`crate::roles::class_here`], one [`Ctx::force`], and a
/// copy of the binders of the record with one pass over them.
///
/// # Called by
///
/// `crate::block::one_statement`.
pub fn gives_tokens<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    if crate::roles::class_here(ctx, ty)? == Class4::Tracked {
        return Ok(true);
    }
    let forced = ctx.force(ty)?;
    let Some(binders) = record_binders(ctx, &forced) else {
        return Ok(false);
    };
    // A token field is found, or written where its declaration has no
    // `= _` (`lang.md` 2.3).
    Ok(binders.iter().any(|binder| {
        binder.written == Written::Tracked
            || matches!(binder.role, Role::Found | Role::Written { token: true })
    }))
}

/// The value of a body with no value, where its result is a tuple type
/// whose fields are all found: each `tracked` field is a request at this
/// exit, and each erased one is found as an implicit binder is
/// (`lang.md` 2.5 and 2.7). `None` for any other type.
///
/// # Cost
///
/// One [`Ctx::force`] of the type, a pass over its binders, one `match_tuple` that
/// makes a request for each `tracked` field, and one [`Ctx::quote`] of the type.
///
/// # Called by
///
/// `crate::block::no_value`.
pub fn found_result<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    expected: &Value<'r>,
) -> Elab<'r, Option<TermId>> {
    let Value::TupleTy(closure, class) = ctx.force(expected)? else {
        return Ok(None);
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    // A field a value writes that does not run is left out here as one
    // declared `= _` is, and the exit is the error that says so (`lang.md`
    // 2.3).
    let found = binders.iter().all(|binder| {
        matches!(
            binder.role,
            Role::Found | Role::Implicit | Role::Defaulted | Role::Written { .. }
        )
    });
    let tokens = binders
        .iter()
        .any(|binder| matches!(binder.role, Role::Found | Role::Written { token: true }));
    if !found || !tokens {
        return Ok(None);
    }
    let matched = match_tuple(
        ctx,
        class,
        &Binders::of(&closure),
        &[],
        origin,
        (false, false),
    )?;
    let ty = ctx.quote(expected)?;
    let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
    Ok(Some(ctx.add(Term::Tuple(ty, range), origin)))
}

// ---- what a path of control holds where it ends --------------------------------

/// A token in scope that nothing used.
///
/// # Invariants
///
/// `steps` are the fields of the path from the local inwards, and `text` is the
/// path as [`path_text`] writes it for them.
#[derive(Clone)]
pub struct Unused<'r> {
    /// The local its path starts at.
    pub root: Lvl,
    /// The fields of the path, from the local inwards.
    pub steps: Vec<(u32, Name)>,
    /// The path as a message writes it.
    pub text: String,
    /// Its type.
    pub ty: Value<'r>,
}

impl<'r> Unused<'r> {
    /// The fields of the path, by number.
    pub fn fields(&self) -> Vec<u32> {
        self.steps.iter().map(|(number, _)| *number).collect()
    }

    /// The name of the token alone: its last field, or its local.
    ///
    /// # Cost
    ///
    /// Constant time: the last step, or one lookup of the local.
    pub fn name(&self, ctx: &Ctx<'_, 'r>) -> Name {
        match self.steps.last() {
            Some((_, name)) => *name,
            None => ctx
                .local_at(self.root)
                .map_or(ctx.no_name(), |local| local.name),
        }
    }
}

/// The tokens in scope that nothing used, each listed once: a record of
/// tokens is its fields (`lang.md` 2.10), so it is listed as them.
///
/// # Cost
///
/// Reads the whole scope once, for every token no use covers, and then compares
/// each token with every other to drop the ones that hold others: quadratic in the
/// unused tokens, with a prefix test of their paths. One [`path_text`] for each
/// token listed.
///
/// # Called by
///
/// `crate::meets::end_of_branch`, `crate::meets::at_its_path`,
/// `crate::loops::loop_pass`, `crate::moves::cut_point`,
/// `crate::moves::frozen_again`.
pub fn unused<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Vec<Unused<'r>>> {
    unused_from(ctx, 0)
}

/// The tokens not used, under the locals at `from` and after it only.
///
/// # Cost
///
/// That of [`scope::read_from`] over the locals from `from`, then quadratic
/// in the tokens found, which are few: each is compared with the others for
/// the one that holds it.
///
/// # Called by
///
/// [`unused`], [`crate::indices::name_the_indices`].
pub fn unused_from<'r>(ctx: &mut Ctx<'_, 'r>, from: usize) -> Elab<'r, Vec<Unused<'r>>> {
    let limit = ctx.locals_len();
    let scan = scope::read_from(ctx, from, (limit, None, false), Wanted::Unused(None))?;
    let left: Vec<&Candidate> = scan
        .candidates
        .iter()
        .filter(|one| one.used.is_none())
        .collect();
    let mut out: Vec<Unused> = Vec::new();
    for candidate in &left {
        let holds_others = left
            .iter()
            .any(|other| other.root == candidate.root && other.steps.extends(&candidate.steps));
        if holds_others {
            continue;
        }
        let steps = candidate.steps.to_vec();
        out.push(Unused {
            root: candidate.root,
            text: path_text(ctx, candidate.root, &steps),
            steps,
            ty: candidate.ty,
        });
    }
    Ok(out)
}

/// A request that no call makes: a token of this type, asked where the
/// elaboration stands.
///
/// # Cost
///
/// One fresh unknown of the type, and a copy of `open`.
///
/// # Called by
///
/// The requests of this module, and `crate::memory::view`, which asks the
/// moves for the empty access at an address.
pub(crate) fn request_here<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: &str,
    ty: &Value<'r>,
    open: &[MetaId],
    origin: Origin,
) -> Elab<'r, Request<'r>> {
    let (node, stands_for) = ctx.fresh_meta(ty, origin)?;
    Ok(Request {
        name: name.to_string(),
        callee: None,
        back: false,
        ty: *ty,
        stands_for,
        node,
        origin,
        limit: ctx.locals_len(),
        depth: ctx.depth(),
        builds: ctx.builds(),
        within: None,
        own: Rc::from(open),
        fact: false,
        proposition: false,
        after: None,
        field: false,
    })
}

/// What a path of control gave where it was asked a token.
pub enum Met {
    /// The token, as the path to it or as the value built for it.
    Found(TermId),
    /// No token in scope answers, with where each one that would have went.
    Gone(Vec<String>),
}

/// Asks a token where paths of control meet: at the end of a branch, at a
/// `self` and at an exit of a loop. It is asked as a call asks a found
/// binder, and nothing more will be known of it (`lang.md` 4.6). `open` are
/// the unknowns in its type that the token found fixes.
///
/// # Cost
///
/// One `request_here`, which makes an unknown with [`Ctx::fresh_meta`], and one
/// `ask` with nothing more to wait for: the scope is read once and each unused
/// candidate of the former is asked by conversion. A request nothing answers
/// reads the scope again to say where the tokens went.
///
/// # Called by
///
/// `crate::meets::ask_leaving`, [`crate::meets::at_self`],
/// `crate::meets::exit_of_loop`, `crate::meets::passed_on_as_found`,
/// `crate::moves::piece`.
pub fn meet<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: &str,
    ty: &Value<'r>,
    open: &[MetaId],
    origin: Origin,
) -> Elab<'r, Met> {
    let request = request_here(ctx, name, ty, open, origin)?;
    match ask(ctx, &request, Pass::Last, Rivals::default()) {
        Ok(Asked::Taken) => Ok(Met::Found(request.node)),
        Ok(Asked::Waits) => Ok(Met::Gone(Vec::new())),
        Err(ElabError::Plain(diagnostic)) if diagnostic.code == codes::NO_ACCESS_HERE => {
            let went = diagnostic
                .data
                .iter()
                .find(|(key, _)| *key == "went")
                .map(|(_, data)| match data {
                    Data::List(list) => list
                        .iter()
                        .filter_map(|one| match one {
                            Data::Str(text) => Some(text.clone()),
                            _ => None,
                        })
                        .collect(),
                    _ => Vec::new(),
                })
                .unwrap_or_default();
            Ok(Met::Gone(went))
        }
        Err(other) => Err(other),
    }
}

/// Finds the token a state of a loop with no start value starts from, at
/// the entry of the loop (`lang.md` 2.14).
///
/// # Cost
///
/// One `request_here` and one `ask` with nothing more to wait for, as [`meet`].
///
/// # Called by
///
/// `crate::loops::loop_pass`.
pub fn found<'r>(
    ctx: &mut Ctx<'_, 'r>,
    name: &str,
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let request = request_here(ctx, name, ty, &[], origin)?;
    match ask(ctx, &request, Pass::Last, Rivals::default())? {
        Asked::Taken => Ok(request.node),
        Asked::Waits => Err(cannot_infer(ctx, &request)),
    }
}

/// Whether a token of this type is in scope and unused, with nothing taken.
///
/// # Cost
///
/// One [`Ctx::force`] and one [`Ctx::quote`] of the type, one read of the scope for
/// the tokens of its former, and one `answers` for each unused candidate until
/// one holds what is asked as it stands. An address is compared by conversion
/// alone: no goal of 3.1 is asked.
///
/// # Called by
///
/// `crate::meets::held_at_this_end`, `crate::moves::holds_every_piece`.
pub fn holds<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    holds_as(ctx, ty, false)
}

/// Whether a token of this type, or a part of it, is in scope and unused.
/// A token that the checker split is held in its parts (`lang.md` 4.6): a
/// candidate that answers but for its part is one of them.
///
/// # Cost
///
/// As [`holds`], and it also accepts a candidate that answers but for its part.
///
/// # Called by
///
/// [`crate::meets::before_value`], `crate::meets::exit_of_loop`.
pub fn holds_a_part<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    holds_as(ctx, ty, true)
}

fn holds_as<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>, parts: bool) -> Elab<'r, bool> {
    let asked = ctx.force(ty)?;
    let node = ctx.quote(&asked)?;
    let request = Request {
        name: String::new(),
        callee: None,
        back: false,
        ty: asked,
        stands_for: asked,
        node,
        origin: Origin::CHECKER,
        limit: ctx.locals_len(),
        depth: ctx.depth(),
        builds: ctx.builds(),
        within: None,
        own: Rc::from([]),
        fact: false,
        proposition: false,
        after: None,
        field: false,
    };
    let former = Some(former_of(&asked));
    let scan = scan_unused(ctx, request.limit, None, false, former)?;
    for candidate in scan.candidates.iter().filter(|one| one.used.is_none()) {
        // A candidate that would need a cast or that leaves a doubt does
        // not hold what is asked as it stands.
        let mut fit = Fit {
            as_it_stands: true,
            ..Fit::default()
        };
        let answer = answers(ctx, &request, &asked, &candidate.ty, true, &mut fit)?;
        if answer == Answer::Yes
            && fit.casts.is_empty()
            && fit.doubt.is_none()
            && fit.trouble.is_none()
        {
            return Ok(true);
        }
        if parts
            && answer == Answer::Chosen
            && fit.casts.is_empty()
            && fit.doubt.is_none()
            && matches!(fit.trouble, Some(crate::memory::Trouble::Part))
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What took a token that a request answered: its callee, when it has one.
fn request_by<'r>(request: &Request<'r>) -> Option<By> {
    request.callee.as_ref().map(|text| By {
        text: text.clone(),
        back: request.back,
    })
}

/// Says that the token at a path went to what `by` names.
///
/// # Cost
///
/// One `note_use`, which reads the locals outside the body and the uses noted so
/// far.
///
/// # Called by
///
/// `crate::loops::loop_pass`.
pub fn went<'r>(ctx: &mut Ctx<'_, 'r>, root: Lvl, fields: Vec<u32>, at: Loc, by: &str) {
    let by = By {
        text: by.to_string(),
        back: false,
    };
    note_use(ctx, root, fields, at, Some(by));
}

/// The uses a path of control made, as LUS4023 says where a token went.
///
/// # Cost
///
/// One pass over the uses given, and one [`line_of`] for each that covers the
/// token.
///
/// # Called by
///
/// `crate::meets::end_of_branch`.
pub fn went_texts<'r>(ctx: &Ctx<'_, 'r>, token: &Unused<'r>, uses: &[TokenUse]) -> Vec<String> {
    let fields = token.fields();
    uses.iter()
        .filter(|used| used.covers(token.root, &fields))
        .map(|used| {
            let line = line_of(ctx, used.at);
            match &used.by {
                Some(by) => format!("`{}` went to `{by}` at line {line}", token.text),
                None => format!("`{}` was used at line {line}", token.text),
            }
        })
        .collect()
}

/// The type of a token as a message writes it.
///
/// # Cost
///
/// One [`Ctx::force`] and one print of the type with [`Ctx::show`], and a pass over
/// the printed text: linear in its length.
///
/// # Called by
///
/// `crate::meets::differ`, `crate::meets::exits_differ`,
/// `crate::moves::piece`, `crate::moves::holds_no_part`,
/// `crate::meets::not_as_found`.
pub fn type_text<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> String {
    let forced = ctx.force(ty).unwrap_or(*ty);
    asked_text(ctx, &forced)
}

// ---- whether a candidate answers -----------------------------------------------

/// Whether a candidate of type `held` answers a request for `asked`: it has
/// the type former of the request, and each argument that the request fixes
/// is its own (`lang.md` 4.6). `last` is true where the statement ends: an
/// argument that is still a bare unknown there is open.
fn answers<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    last: bool,
    fit: &mut Fit<'r>,
) -> Elab<'r, Answer> {
    ctx.counts_mut().candidates += 1;
    let held = ctx.force(held)?;
    match (asked, &held) {
        (Value::TypeCon(one, left, ..), Value::TypeCon(other, right, ..)) => {
            if one != other || left.len() != right.len() {
                return Ok(Answer::No);
            }
            // A `Device` is taken by part (`lang.md` 4.2).
            if crate::moves::parted(ctx, lus_core::value::Former::Type(*one)).is_some() {
                return parted_answers(ctx, request, (asked, left), right, last, fit);
            }
            arguments(ctx, request, (asked, left), right, last, fit)
        }
        (
            Value::Rigid(Head::Global(one, ..), left),
            Value::Rigid(Head::Global(other, ..), right),
        ) => {
            if one != other {
                return Ok(Answer::No);
            }
            match (left.as_slice(), right.as_slice()) {
                ([], []) => Ok(Answer::Yes),
                ([Elim::App(left)], [Elim::App(right)]) if left.len() == right.len() => {
                    let access = ctx.cx().signature().builtins().global(Known::MemoryAccess);
                    if Some(*one) == access
                        && left.len() == 4
                        && crate::memory::addresses_are_values(ctx)
                    {
                        return access_answers(ctx, request, (asked, left), right, last, fit);
                    }
                    if crate::moves::parted(ctx, lus_core::value::Former::Global(*one)).is_some() {
                        return parted_answers(ctx, request, (asked, left), right, last, fit);
                    }
                    arguments(ctx, request, (asked, left), right, last, fit)
                }
                _ => whole(ctx, asked, &held),
            }
        }
        (_, Value::Flex(..)) => Ok(Answer::Unknown),
        // A token of a declared former is no tuple and no built-in mark of a
        // frame, whatever the request leaves open.
        (
            Value::TypeCon(..) | Value::Rigid(Head::Global(..), _),
            Value::TupleTy(..) | Value::Rigid(Head::Form(_), _),
        ) => Ok(Answer::No),
        // A declared type, a type with constructors and a tuple type are
        // three formers: a value of one is never a value of another,
        // whatever the arguments.
        (one, other)
            if former_kind(one)
                .zip(former_kind(other))
                .is_some_and(|(a, b)| a != b) =>
        {
            Ok(Answer::No)
        }
        // A token whose type is a variable, or a field of one as `A.State`
        // is, is of no former, and no tuple, whatever the request leaves
        // open.
        (
            Value::TypeCon(..) | Value::Rigid(Head::Global(..), _) | Value::TupleTy(..),
            Value::Rigid(Head::Var(_), _),
        ) => Ok(Answer::No),
        // Two tuple types of other numbers of fields are two types, whatever
        // their fields leave open: a hole decided later inside one does not
        // make them one.
        (Value::TupleTy(one, _), Value::TupleTy(other, _))
            if ctx.cx().store().telescope_len(one.telescope)
                != ctx.cx().store().telescope_len(other.telescope) =>
        {
            Ok(Answer::No)
        }
        _ => whole(ctx, asked, &held),
    }
}

/// The former a type has at its head, for the two kinds a declaration
/// names.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Former {
    /// A type with constructors.
    Type(TypeConId),
    /// A declared type.
    Declared(GlobalId),
    /// Anything else: a tuple type, a variable, an unknown.
    Other,
}

impl From<lus_core::value::Former> for Former {
    fn from(former: lus_core::value::Former) -> Former {
        match former {
            lus_core::value::Former::Global(id) => Former::Declared(id),
            lus_core::value::Former::Type(id) => Former::Type(id),
        }
    }
}

/// The former of a type whose head is forced.
fn former_of<'r>(forced: &Value<'r>) -> Former {
    match forced {
        Value::TypeCon(id, ..) => Former::Type(*id),
        Value::Rigid(Head::Global(id, ..), _) => Former::Declared(*id),
        _ => Former::Other,
    }
}

/// Whether a token whose type has the former `held` may answer a request
/// for a type of the former `asked`. It is false only where [`answers`]
/// says `No` whatever the arguments are: two named formers that differ.
/// Whoever changes which former answers which changes this with it.
fn may_answer(asked: Former, held: Former) -> bool {
    asked == Former::Other || held == Former::Other || asked == held
}

/// Which kind of type former a type has at its head, when it has one.
fn former_kind<'r>(ty: &Value<'r>) -> Option<u8> {
    match ty {
        Value::TypeCon(..) => Some(0),
        Value::Rigid(Head::Global(..), _) => Some(1),
        Value::TupleTy(..) => Some(2),
        _ => None,
    }
}

/// Two types with no former to read arguments off, compared whole.
fn whole<'r>(ctx: &mut Ctx<'_, 'r>, asked: &Value<'r>, held: &Value<'r>) -> Elab<'r, Answer> {
    if crate::call::converts_as_is(ctx, asked, held)? {
        return Ok(Answer::Yes);
    }
    let known =
        crate::equal_types::is_known(ctx, asked)? && crate::equal_types::is_known(ctx, held)?;
    Ok(match known {
        true => Answer::No,
        false => Answer::Unknown,
    })
}

/// The arguments of one former, pair by pair. `whole` is the type asked,
/// which the type of each argument is read off.
fn arguments<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    (whole, asked): (&Value<'r>, &[Value<'r>]),
    held: &[Value<'r>],
    last: bool,
    fit: &mut Fit<'r>,
) -> Elab<'r, Answer> {
    let mut found = Answer::Yes;
    for (place, (asked, held)) in asked.iter().zip(held).enumerate() {
        found = found.and(same_argument(
            ctx,
            request,
            (whole, place),
            asked,
            held,
            last,
            fit,
        )?);
        if found == Answer::No {
            break;
        }
    }
    Ok(found)
}

/// Whether a candidate answers a request for an `Access` (`lang.md` 4.6):
/// the address chooses it, and its content and its part are then compared
/// with the ones the request fixes, by conversion and by the goal `Equal` of
/// the two. A candidate at the address that holds another content or
/// another part is chosen and does not answer.
fn access_answers<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    (whole, asked): (&Value<'r>, &[Value<'r>]),
    held: &[Value<'r>],
    last: bool,
    fit: &mut Fit<'r>,
) -> Elab<'r, Answer> {
    // A range held at a count that 3.1 proves equal to the one asked is
    // the range asked (`lang.md` 3.2): the two addresses are compared at
    // one count, and the content and the part at the count asked.
    let recount = match fit.as_it_stands {
        true => None,
        false => recount(ctx, request, asked, held)?,
    };
    // The laws of addresses are stated where a cut stands, at the count
    // the cut left, which either side may hold. So the address asked is
    // read at the candidate's count first, and the candidate's at the count
    // asked then.
    let sides: Vec<Side> = match &recount {
        None => vec![Side::AsIs],
        Some(again) => again
            .asked
            .iter()
            .map(|_| Side::Asked)
            .chain(again.by_held.then_some(Side::Held))
            .collect(),
    };
    let start = fit.clone();
    let mut first = None;
    let mut found = Answer::No;
    for side in sides {
        if first.is_some() {
            *fit = start.clone();
        }
        found = address_answers(
            ctx,
            request,
            (whole, asked),
            held,
            side,
            &recount,
            last,
            fit,
        )?;
        if found == Answer::Yes {
            break;
        }
        if first.is_none() {
            first = Some((found, fit.clone()));
        }
    }
    if found != Answer::Yes {
        if let Some((answer, kept)) = first {
            found = answer;
            *fit = kept;
        }
        return Ok(found);
    }
    let held = match &recount {
        Some(again) => &again.held[..],
        None => held,
    };
    let [cell, _, content, _] = held else {
        return Ok(Answer::No);
    };
    for place in [2usize, 3] {
        let (Some(wanted), Some(has)) = (asked.get(place), held.get(place)) else {
            return Ok(Answer::No);
        };
        let wanted = ctx.force(wanted)?;
        // The address chose the candidate: what the request leaves open of
        // the content and of the part is found from it by unification.
        if !crate::equal_types::is_known(ctx, &wanted)? {
            let _ = last;
            // `.Initialized` of something open, asked of a content that is no
            // constructor: the content is brought to that form first, a move
            // of its own (`lang.md` 4.6).
            if place == 2
                && let Value::Ctor(asked, ..) = &wanted
                && Some(*asked)
                    == ctx
                        .cx()
                        .signature()
                        .builtins()
                        .ctor(Known::PreludeContentInitialized)
                && !matches!(ctx.force(has)?, Value::Ctor(..))
                && crate::equal_types::is_known(ctx, has)?
                && crate::equal_types::is_known(ctx, cell)?
            {
                let names = ctx.names();
                let shown = (ctx.show(has, &names), ctx.show(&wanted, &names));
                // A content no step brings to `.Initialized` and not known to be
                // full holds no value to read inside (`lang.md` 3.1).
                fit.trouble = Some(
                    match crate::memory::opening(ctx, cell, has, request.origin)? {
                        Some(_) => crate::memory::Trouble::Open(shown.0, shown.1),
                        None => crate::memory::Trouble::NotFull(shown.0),
                    },
                );
                return Ok(Answer::Chosen);
            }
            // A content that is asked full, whatever it holds, is not one
            // that is `.Uninitialized`, and the other way.
            if let (2, Value::Ctor(asked, ..), Value::Ctor(found, ..)) =
                (place, &wanted, ctx.force(has)?)
                && *asked != found
            {
                fit.trouble = Some(crate::memory::content_trouble(ctx, cell, &wanted, content)?);
                return Ok(Answer::Chosen);
            }
            continue;
        }
        let Some(ty) = crate::equal_types::argument_type(ctx, whole, place)? else {
            return Ok(Answer::No);
        };
        match crate::memory::same_by_proof(ctx, &wanted, has, &ty, request.origin)? {
            crate::memory::Rest4::Yes => {}
            crate::memory::Rest4::Cast(proof) => fit.casts.push((place, wanted, proof)),
            crate::memory::Rest4::Waits => return Ok(Answer::Unknown),
            crate::memory::Rest4::Differs => {
                fit.trouble = Some(match place {
                    2 => crate::memory::content_trouble(ctx, cell, &wanted, content)?,
                    _ => crate::memory::Trouble::Part,
                });
                return Ok(Answer::Chosen);
            }
        }
    }
    Ok(Answer::Yes)
}

/// How the address of a candidate is compared with the one asked.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    /// As the two are.
    AsIs,
    /// The address asked read at the candidate's count, and the candidate
    /// cast to the count asked after.
    Asked,
    /// The candidate cast to the count asked first.
    Held,
}

/// Whether the cell and the address of a candidate are the ones a request
/// for an `Access` asks, read as `side` says (`lang.md` 3.2 and 4.6).
#[allow(clippy::too_many_arguments)]
fn address_answers<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    (whole, asked): (&Value<'r>, &[Value<'r>]),
    held: &[Value<'r>],
    side: Side,
    recount: &Option<Recount<'r>>,
    last: bool,
    fit: &mut Fit<'r>,
) -> Elab<'r, Answer> {
    let (whole, asked, held) = match (side, recount) {
        (
            Side::Asked,
            Some(Recount {
                asked: Some((whole, read)),
                ..
            }),
        ) => (whole, &read[..], held),
        (Side::Held, Some(again)) => {
            fit.casts
                .push((0, again.count, crate::memory::Along::Count(again.proof)));
            (whole, asked, &again.held[..])
        }
        _ => (whole, asked, held),
    };
    let before = fit.casts.len();
    let mut found = Answer::Yes;
    for (place, (asked, held)) in asked.iter().zip(held).enumerate().take(2) {
        found = found.and(same_argument(
            ctx,
            request,
            (whole, place),
            asked,
            held,
            last,
            fit,
        )?);
        // A cell of another type is another cell: its address is not asked.
        if found == Answer::No {
            break;
        }
    }
    if let (Answer::Yes, Side::Asked, Some(again)) = (found, side, recount) {
        // The candidate is cast to the address asked, read at its own
        // count, and then to the count asked. An address that converts is
        // not written as the range the cast reads.
        if fit.casts.len() == before {
            return Ok(Answer::No);
        }
        fit.casts
            .push((0, again.count, crate::memory::Along::Count(again.proof)));
    }
    Ok(found)
}

/// A candidate at a range of an array held at another count than the one a
/// request writes, which 3.1 proves equal to it (`lang.md` 3.2).
struct Recount<'r> {
    /// The count asked.
    count: Value<'r>,
    /// The proof that the candidate's count is the count asked.
    proof: TermId,
    /// The cell, the content and the part of the candidate at the count
    /// asked, and its address there where it is a range written
    /// `at_offset`, as it is otherwise.
    held: Vec<Value<'r>>,
    /// Whether the candidate's address is a range written `at_offset`.
    by_held: bool,
    /// Where the address asked is a range written `at_offset`, the type
    /// asked and its arguments at the candidate's count.
    asked: Option<(Value<'r>, Vec<Value<'r>>)>,
}

/// The candidate at a range of an array as it is at the count a request
/// writes, where the two counts differ and 3.1 proves them equal
/// (`lang.md` 3.2). An address that is a range written `at_offset` is read
/// at the other count; one of the two is to be one. `None` where the two
/// cells convert, or the candidate is not so.
fn recount<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &[Value<'r>],
    held: &[Value<'r>],
) -> Elab<'r, Option<Recount<'r>>> {
    let ([wanted_cell, wanted_at, ..], [cell, at, content, part]) = (asked, held) else {
        return Ok(None);
    };
    let (Value::Array(wanted), Value::Array(has)) = (ctx.force(wanted_cell)?, ctx.force(cell)?)
    else {
        return Ok(None);
    };
    let ((wanted_elem, count), (elem, held_count)) = (*wanted, *has);
    if !crate::equal_types::is_known(ctx, &count)?
        || !crate::equal_types::is_known(ctx, &held_count)?
        || crate::call::converts_as_is(ctx, &count, &held_count)?
        || !crate::call::converts_as_is(ctx, &wanted_elem, &elem)?
    {
        return Ok(None);
    }
    let asked_offset = crate::moves::offset_of(ctx, wanted_at)?;
    let held_offset = crate::moves::offset_of(ctx, at)?;
    if held_offset.is_none() && asked_offset.is_none()
        || !crate::moves::starts_alike(ctx, wanted_at, at, request.origin)?
    {
        return Ok(None);
    }
    let Some(recounted) = crate::moves::content_at(ctx, &elem, content, &count, None)? else {
        return Ok(None);
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(nat), Some(access)) = (
        builtins.type_con(Known::PreludeNatural),
        builtins.global(Known::MemoryAccess),
    ) else {
        return Ok(None);
    };
    let nat = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
    let crate::memory::Rest4::Cast(crate::memory::Along::Argument(proof)) =
        crate::memory::same_by_proof(ctx, &count, &held_count, &nat, request.origin)?
    else {
        return Ok(None);
    };
    let at_count = Value::Array(ctx.cx().region().alloc((elem, count)));
    let address = match &held_offset {
        Some(offset) => crate::moves::address_at(ctx, offset, &count)?,
        None => *at,
    };
    let held = vec![at_count, address, recounted, *part];
    let asked = match asked_offset {
        Some(offset) => {
            let at_held = Value::Array(ctx.cx().region().alloc((wanted_elem, held_count)));
            let mut read = vec![
                at_held,
                crate::moves::address_at(ctx, &offset, &held_count)?,
            ];
            read.extend_from_slice(&[*content, *part]);
            let whole = crate::memory::applied(ctx, access, read.clone())?;
            Some((whole, read))
        }
        None => None,
    };
    Ok(Some(Recount {
        count,
        proof,
        held,
        by_held: held_offset.is_some(),
        asked,
    }))
}

/// Whether a candidate answers a request for an `Allocation`, a `Stake` or a
/// `Seen` (`lang.md` 4.6): every argument but the part says which token is
/// asked, and the part is then compared with the one the request fixes, by
/// conversion and by the goal `Equal` of the two. A candidate that is the
/// token asked at another part is chosen and does not answer: it is split,
/// or joined with another part.
fn parted_answers<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    (whole, asked): (&Value<'r>, &[Value<'r>]),
    held: &[Value<'r>],
    last: bool,
    fit: &mut Fit<'r>,
) -> Elab<'r, Answer> {
    let (Some((wanted, which)), Some((has, theirs))) = (asked.split_last(), held.split_last())
    else {
        return Ok(Answer::No);
    };
    let found = arguments(ctx, request, (whole, which), theirs, last, fit)?;
    if found != Answer::Yes {
        return Ok(found);
    }
    let wanted = ctx.force(wanted)?;
    if let Value::Flex(meta, _) = &wanted {
        return Ok(match last || request.own.contains(meta) {
            true => Answer::Yes,
            false => Answer::Unknown,
        });
    }
    let Some(ty) = crate::equal_types::argument_type(ctx, whole, which.len())? else {
        return Ok(Answer::No);
    };
    Ok(
        match crate::memory::same_by_proof(ctx, &wanted, has, &ty, request.origin)? {
            crate::memory::Rest4::Yes => Answer::Yes,
            crate::memory::Rest4::Cast(proof) => {
                fit.casts.push((which.len(), wanted, proof));
                Answer::Yes
            }
            crate::memory::Rest4::Waits => Answer::Unknown,
            crate::memory::Rest4::Differs => {
                fit.trouble = Some(crate::memory::Trouble::Part);
                Answer::Chosen
            }
        },
    )
}

/// Whether an argument of a request is the candidate's own.
///
/// An argument that the request leaves open, an unknown of a binder that
/// its own call leaves out, is found from the candidate, so any candidate
/// has it. An argument that the request fixes is the candidate's own when
/// the two convert. It is the one place that says two arguments are the
/// same, an address among them (`lang.md` 4.6).
///
/// An address is the same as another when the goal `Equal` of the two is
/// proved where the statement stands: the token is then cast along the
/// proof. One that is proved apart is another, and one that is neither
/// stops the search (LUS4008).
fn same_argument<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    (whole, place): (&Value<'r>, usize),
    asked: &Value<'r>,
    held: &Value<'r>,
    last: bool,
    fit: &mut Fit<'r>,
) -> Elab<'r, Answer> {
    let written = *asked;
    // A trace asked as `append(did, done)` with `did` unknown is answered by
    // the events the candidate's trace has in front of `done`, and the
    // token is cast along the proof of that (`lang.md` 4.2).
    if let Some((did, item, done)) = crate::trace::asked_did(ctx, &written)?
        && crate::equal_types::is_known(ctx, held)?
        && crate::equal_types::is_known(ctx, &done)?
    {
        let Some(found) = crate::trace::find(ctx, held, &done, &item, request.origin)? else {
            return Ok(Answer::No);
        };
        fit.solved.push((did, found.did));
        if let Some(proof) = found.proof {
            fit.casts
                .push((place, written, crate::memory::Along::Argument(proof)));
        }
        return Ok(Answer::Yes);
    }
    let asked = ctx.force(asked)?;
    if let Value::Flex(meta, _) = &asked {
        return Ok(match last || request.own.contains(meta) {
            true => Answer::Yes,
            false => Answer::Unknown,
        });
    }
    if crate::call::converts_as_is(ctx, &asked, held)? {
        return Ok(Answer::Yes);
    }
    let mut known =
        crate::equal_types::is_known(ctx, &asked)? && crate::equal_types::is_known(ctx, held)?;
    // A hole of the program that one of the two holds, the proof of an
    // argument of a call, is decided here, where the search needs it
    // (`lang.md` 3.1, "When").
    if !known && (ctx.decide_holes_in(&asked)? | ctx.decide_holes_in(held)?) {
        known =
            crate::equal_types::is_known(ctx, &asked)? && crate::equal_types::is_known(ctx, held)?;
    }
    if !known {
        // What the request leaves open under a former is found from the
        // candidate (`lang.md` 2.3). The former itself is fixed: a candidate
        // of another one is ruled out, whatever the unknowns are.
        return Ok(match other_former(ctx, &asked, held, 0)? {
            true => Answer::No,
            false => Answer::Unknown,
        });
    }
    let Some(ty) = crate::equal_types::argument_type(ctx, whole, place)? else {
        return Ok(Answer::No);
    };
    // A `Natural` or an `Integer` is the candidate's own when 3.2 and 3.1 prove the
    // two equal where the statement stands, and the token is cast along the
    // proof. Any other argument that is no address is compared by
    // conversion only (`lang.md` 4.6).
    if is_number(ctx, &ty)? {
        return Ok(
            match crate::memory::same_by_proof(ctx, &asked, held, &ty, request.origin)? {
                crate::memory::Rest4::Yes => Answer::Yes,
                crate::memory::Rest4::Cast(proof) => {
                    fit.casts.push((place, asked, proof));
                    Answer::Yes
                }
                crate::memory::Rest4::Waits if !last => Answer::Unknown,
                crate::memory::Rest4::Waits | crate::memory::Rest4::Differs => Answer::No,
            },
        );
    }
    if !crate::memory::addresses_are_values(ctx) {
        return Ok(Answer::No);
    }
    if crate::memory::pointee(ctx, &ty)?.is_none() {
        return Ok(Answer::No);
    }
    if fit.as_it_stands {
        return Ok(Answer::No);
    }
    // An address loaded from a table computes to a `match` on the index,
    // and the equations in scope speak of it as it was written: 3.2 reads
    // it so first (`lang.md` 2.15). Only a name that computes to something
    // else is written apart from what it computes to.
    let computes = match &written {
        Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
            !matches!(&asked, Value::Rigid(Head::Var(other), rest) if other == level && rest.is_empty())
        }
        _ => false,
    };
    if computes
        && let crate::memory::Same::Proved(proof) =
            crate::memory::same_address(ctx, &written, held, &ty, request.origin)?
    {
        fit.casts
            .push((place, written, crate::memory::Along::Argument(proof)));
        return Ok(Answer::Yes);
    }
    Ok(
        match crate::memory::same_address(ctx, &asked, held, &ty, request.origin)? {
            crate::memory::Same::Proved(proof) => {
                fit.casts
                    .push((place, asked, crate::memory::Along::Argument(proof)));
                Answer::Yes
            }
            crate::memory::Same::Apart | crate::memory::Same::Below => Answer::No,
            crate::memory::Same::Waits => Answer::Unknown,
            crate::memory::Same::NotKnown(doubt) => {
                fit.doubt = Some(*doubt);
                Answer::NotKnown
            }
        },
    )
}

/// Whether a type is `Natural` or `Integer` of the prelude.
fn is_number<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let builtins = *ctx.cx().signature().builtins();
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, args, ..) if args.is_empty() => {
            Some(id) == builtins.type_con(Known::PreludeNatural)
                || Some(id) == builtins.type_con(Known::PreludeInteger)
        }
        _ => false,
    })
}

/// How deep [`other_former`] reads two arguments.
const MAX_FORMERS: u32 = 16;

/// Whether two arguments are of two formers, so that nothing an unknown is
/// solved by makes them the same. A constructor, a `type` and a declared
/// former are injective, and two of them are never one (`lang.md` 2.3 and
/// 3.4): the two differ at the head, or at an argument under one head. A
/// tuple type is no `type` and no declared former. Anything else, a call
/// that does not compute among them, says nothing.
fn other_former<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    rec: u32,
) -> Elab<'r, bool> {
    if rec >= MAX_FORMERS {
        return Ok(false);
    }
    let asked = ctx.force(asked)?;
    let held = ctx.force(held)?;
    let (left, right): (Vec<Value>, Vec<Value>) = match (&asked, &held) {
        (Value::Ctor(one, left, ..), Value::Ctor(other, right, ..)) => {
            if one != other {
                return Ok(true);
            }
            if left.len() != right.len() {
                return Ok(false);
            }
            (left.to_vec(), right.to_vec())
        }
        (Value::TypeCon(one, left, ..), Value::TypeCon(other, right, ..)) => {
            if one != other {
                return Ok(true);
            }
            if left.len() != right.len() {
                return Ok(false);
            }
            (left.to_vec(), right.to_vec())
        }
        (
            Value::Rigid(Head::Global(one, ..), left),
            Value::Rigid(Head::Global(other, ..), right),
        ) => {
            if !declared_former(ctx, *one) || !declared_former(ctx, *other) {
                return Ok(false);
            }
            if one != other {
                return Ok(true);
            }
            match (left.as_slice(), right.as_slice()) {
                ([Elim::App(left)], [Elim::App(right)]) if left.len() == right.len() => {
                    (left.to_vec(), right.to_vec())
                }
                _ => return Ok(false),
            }
        }
        // A closed number is its constructors (`lang.md` 2.11).
        (Value::Ctor(id, fields, ..), Value::Nat(number))
        | (Value::Nat(number), Value::Ctor(id, fields, ..)) => {
            let builtins = ctx.cx().signature().builtins();
            let (zero, succ) = (
                builtins.ctor(Known::PreludeNaturalZero),
                builtins.ctor(Known::PreludeNaturalSuccessor),
            );
            let before = lus_core::nat::pred(number);
            return match (before, fields.as_ref()) {
                (None, _) => Ok(Some(*id) == succ),
                (Some(_), []) => Ok(Some(*id) == zero),
                (Some(before), [pred]) if Some(*id) == succ => {
                    let before = Value::Nat(ctx.cx().region().nat(before));
                    other_former(ctx, pred, &before, rec.saturating_add(1))
                }
                _ => Ok(false),
            };
        }
        (Value::TupleTy(..), Value::TypeCon(..)) | (Value::TypeCon(..), Value::TupleTy(..)) => {
            return Ok(true);
        }
        (Value::TupleTy(..) | Value::TypeCon(..), Value::Rigid(Head::Global(id, ..), _))
        | (Value::Rigid(Head::Global(id, ..), _), Value::TupleTy(..) | Value::TypeCon(..)) => {
            return Ok(declared_former(ctx, *id));
        }
        _ => return Ok(false),
    };
    for (asked, held) in left.iter().zip(&right) {
        if other_former(ctx, asked, held, rec.saturating_add(1))? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether a global with no body is a type former, and no function that
/// gives a value.
fn declared_former<'r>(ctx: &Ctx<'_, 'r>, global: GlobalId) -> bool {
    let no_body = ctx
        .cx()
        .signature()
        .global(global)
        .is_some_and(|decl| decl.lacks_body());
    no_body && crate::roles::is_former(ctx, global, 0)
}

// ---- taking and building -------------------------------------------------------

/// Gives a request the one candidate that answers it. What the request
/// leaves open is found by unification with the candidate, and the token is
/// used where the call stands (`lang.md` 4.6).
fn take<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    candidate: &Candidate<'r>,
    fit: &Fit<'r>,
) -> Elab<'r, ()> {
    for (unknown, value) in &fit.solved {
        ctx.unify(request.origin, value, unknown)?;
    }
    if !fit.casts.is_empty() {
        return take_cast(ctx, request, candidate, fit);
    }
    ctx.unify(request.origin, &candidate.ty, &request.ty)?;
    ctx.unify(request.origin, &candidate.value, &request.stands_for)?;
    // The node is written where the call stands, as the path of the token
    // in its scope, also for a request answered deeper, at the end of its
    // statement: the unknown it kept is solved with the value of the path,
    // which writes a local bound to a constructor as the constructor, and a
    // token is used by its name (`lang.md` 4.6). A token bound after the
    // call has no name there, and the unknown stands for it.
    if let Some(ix) = candidate.root.to_index(request.depth) {
        let mut node = Term::Var(ix);
        for (number, name) in candidate.steps.to_vec() {
            let base = ctx.add(node, request.origin);
            node = Term::Proj(base, number, name);
        }
        // The node of a request is made apart, so a refusal is a fault.
        if !ctx.overwrite(request.node, node, request.origin) {
            return Err(ElabError::Core(CoreError::BadId));
        }
    }
    if !request.fact {
        let fields = candidate.steps.fields();
        let at = ctx.loc(request.origin);
        note_use(ctx, candidate.root, fields, at, request_by(request));
    }
    Ok(())
}

/// The innermost local of the scope of a request whose type is `Exited`,
/// with that former.
fn exited_in_scope<'r>(
    ctx: &Ctx<'_, 'r>,
    request: &Request<'r>,
) -> Elab<'r, Option<(Lvl, TypeConId)>> {
    let Some(exited) = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::EffectsExited)
    else {
        return Ok(None);
    };
    let locals = ctx.locals().get(..request.limit).unwrap_or_default();
    for local in locals.iter().rev() {
        if !matches!(local.kind, LocalKind::Bound | LocalKind::Defined(_)) {
            continue;
        }
        if matches!(ctx.force(&local.ty)?, Value::TypeCon(id, ..) if id == exited) {
            return Ok(Some((local.level, exited)));
        }
    }
    Ok(None)
}

/// The `did` of a trace that a request on a path that stops asks, as the
/// `match` with no branch on the `Exited`: nothing was given, so nothing
/// else says what was done (`lang.md` 2.6, 4.2).
fn stopped_trace<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    stopped: (Lvl, TypeConId),
) -> Elab<'r, ()> {
    let asked = ctx.force(&request.ty)?;
    let Some((host, [trace])) = asked.call() else {
        return Ok(());
    };
    if ctx.cx().signature().builtins().global(Known::EffectsHost) != Some(host) {
        return Ok(());
    }
    let Some((did, item, _)) = crate::trace::asked_did(ctx, trace)? else {
        return Ok(());
    };
    let Some(list) = ctx.cx().signature().builtins().type_con(Known::PreludeList) else {
        return Ok(());
    };
    let ty = lus_core::make::type_con_value(ctx.cx(), list, ctx.cx().region().run(vec![item]));
    let ix = stopped.0.to_index(ctx.depth()).ok_or(CoreError::BadId)?;
    let scrutinee = ctx.add(Term::Var(ix), request.origin);
    let under = Lvl(ctx.depth().0.saturating_add(1));
    let motive =
        lus_core::quote::quote(ctx.cx_mut(), under, &ty, lus_core::quote::QuoteMode::Folded)?;
    let motive_name = ctx.no_name();
    // A proof the branch stopped on is taken apart by its type
    // (`lang.md` 1.5).
    let of = match ctx.local_at(stopped.0).map(|local| local.ty) {
        Some(ty) => ctx.of_proof(&ty)?,
        None => None,
    };
    let store = ctx.cx_mut().store_mut();
    let branches = store.add_branches(&[]);
    let id = store.add_match(lus_term::term::MatchData {
        omitted: lus_term::term::Range::empty(),
        scrutinee,
        type_con: Some(stopped.1),
        motive_name,
        motive,
        branches,
        default: None,
        place: None,
        of,
        respects: None,
    });
    let term = ctx.add(Term::Match(id), request.origin);
    let value = ctx.eval(term)?;
    ctx.unify(request.origin, &value, &did)
}

/// Answers a request with the `match` with no branch on an `Exited`, at the
/// type the request asks: the code that holds the request never runs.
fn stopped_answers<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    (stopped, exited): (Lvl, TypeConId),
) -> Elab<'r, ()> {
    let asked = &ctx.force(&request.ty)?;
    let no_branch = |ctx: &mut Ctx<'_, 'r>, depth: Lvl| -> Elab<'r, Term> {
        let ix = stopped.to_index(depth).ok_or(CoreError::BadId)?;
        let scrutinee = ctx.add(Term::Var(ix), request.origin);
        let under = Lvl(depth.0.saturating_add(1));
        let motive = lus_core::quote::quote(
            ctx.cx_mut(),
            under,
            asked,
            lus_core::quote::QuoteMode::Folded,
        )?;
        let motive_name = ctx.no_name();
        let store = ctx.cx_mut().store_mut();
        let branches = store.add_branches(&[]);
        let id = store.add_match(lus_term::term::MatchData {
            omitted: lus_term::term::Range::empty(),
            scrutinee,
            type_con: Some(exited),
            motive_name,
            motive,
            branches,
            default: None,
            place: None,
            of: None,
            respects: None,
        });
        Ok(Term::Match(id))
    };
    let here = no_branch(ctx, ctx.depth())?;
    let here = ctx.add(here, request.origin);
    let value = ctx.eval(here)?;
    ctx.unify(request.origin, &value, &request.stands_for)?;
    let node = no_branch(ctx, request.depth)?;
    if !ctx.overwrite(request.node, node, request.origin) {
        return Err(ElabError::Core(CoreError::BadId));
    }
    Ok(())
}

/// Gives a request a candidate some of whose arguments are proved the ones
/// asked, and not by conversion: the token is cast along each proof, one
/// argument at a time (`lang.md` 3.4 and 4.6).
fn take_cast<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    candidate: &Candidate<'r>,
    fit: &Fit<'r>,
) -> Elab<'r, ()> {
    let Some(ix) = candidate.root.to_index(ctx.depth()) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let mut term = ctx.add(Term::Var(ix), request.origin);
    for (number, name) in candidate.steps.to_vec() {
        term = ctx.add(Term::Proj(term, number, name), request.origin);
    }
    let mut ty = candidate.ty;
    for (place, to, proof) in &fit.casts {
        let cast = crate::moves::cast_token(ctx, request.origin, term, &ty, (*place, to), *proof)?;
        // A token whose argument is proved the one asked is cast to it by
        // `cast` of the prelude, which the run has not got (`lang.md` 4.6
        // and section 8, LUS1004).
        let Some((made, made_ty)) = cast else {
            return Err(crate::operator::unknown_builtin(
                ctx.loc(request.origin),
                "cast",
                "prelude",
                "a token whose argument is proved the one asked is cast to it by `cast` of the prelude",
            ));
        };
        term = made;
        ty = made_ty;
    }
    ctx.unify(request.origin, &ty, &request.ty)?;
    let value = ctx.eval(term)?;
    // The unknown is given the term just written, not the value read back
    // from it: a proof of a long trace shares its lists between its steps.
    if !ctx.solve_written(&request.stands_for, term)? {
        ctx.unify(request.origin, &value, &request.stands_for)?;
    }
    if ctx.depth() == request.depth
        && let Some(node) = ctx.cx().store().term(term)
    {
        // The node of a request is made apart, so a refusal is a fault.
        if !ctx.overwrite(request.node, node, request.origin) {
            return Err(ElabError::Core(CoreError::BadId));
        }
    }
    if !request.fact {
        let fields = candidate.steps.fields();
        let at = ctx.loc(request.origin);
        note_use(ctx, candidate.root, fields, at, request_by(request));
    }
    Ok(())
}

/// What building a request gave.
enum Built {
    /// The value is built, and stands for the request.
    Made,
    /// Its type leaves no one constructor to build, or a field that a call
    /// has to write.
    No,
    /// Its indices still mention an unknown.
    Waits,
    /// Its one constructor is not visible here.
    Closed(TypeConId),
}

/// Builds the value a request asks, where no candidate answers it and its
/// type leaves exactly one constructor, visible here, or is a tuple type
/// (`lang.md` 4.6). Each `tracked` field is a request in its turn, asked of
/// the candidates first, and each erased field is found as an implicit
/// binder is.
fn build<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
    pass: Pass,
) -> Elab<'r, Built> {
    // The search builds a value by its class: a field a call writes, which
    // does not run, is found here as any field that does not run is.
    let found_only = |binders: &[Binder]| {
        binders.iter().all(|binder| {
            matches!(
                binder.role,
                Role::Found | Role::Implicit | Role::Defaulted | Role::Written { .. }
            )
        })
    };
    let plan = match asked {
        Value::TupleTy(closure, class) => {
            let binders = ctx
                .cx()
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            if !found_only(&binders) {
                return Ok(Built::No);
            }
            Plan::Tuple(*closure, *class)
        }
        Value::TypeCon(type_con, args, levels) => {
            let fits = match fitting(ctx, (*type_con, *levels), args, request.origin) {
                Ok(fits) => fits,
                // An index that is still an unknown says nothing yet.
                Err(_) if pass != Pass::Last => return Ok(Built::Waits),
                Err(_) => return Ok(Built::No),
            };
            let [only] = fits.as_slice() else {
                return Ok(Built::No);
            };
            let binders = ctx
                .cx()
                .signature()
                .ctor(*only)
                .and_then(|decl| ctx.cx().store().telescope(decl.own_fields))
                .ok_or(CoreError::BadId)?
                .to_vec();
            if !found_only(&binders) {
                return Ok(Built::No);
            }
            // A value used once whose constructor is not exported comes out
            // of a function of its module, and is never built, there or
            // elsewhere (`lang.md` 4.1, 4.6).
            if !ctx.ctor_is_exported(*type_con, *only)
                && matches!(
                    crate::roles::class_here(ctx, asked)?,
                    Class4::One | Class4::Tracked
                )
            {
                return Ok(Built::No);
            }
            if !ctx.ctor_is_visible(*type_con, *only) {
                return Ok(Built::Closed(*type_con));
            }
            Plan::Ctor(*only)
        }
        _ => return Ok(Built::No),
    };
    // Each build is charged to the work of the definition (`lang.md` 4.6);
    // the depth guards the stack of the checker.
    if request.builds >= lus_term::error::MAX_DEPTH
        || ctx.cx().charge(lus_core::eval::SEARCH_STEP).is_err()
    {
        return Err(built_too_deep(ctx, request));
    }
    let was = ctx.set_builds(request.builds.saturating_add(1));
    let shown = asked_text(ctx, asked);
    ctx.start_building(format!("the `{shown}` built for `{}`", request.name));
    let mark = ctx.requests_len();
    let made: Elab<TermId> = (|ctx: &mut Ctx<'_, 'r>| {
        let term = match &plan {
            Plan::Tuple(closure, class) => {
                let matched = match_tuple(
                    ctx,
                    *class,
                    &Binders::of(closure),
                    &[],
                    request.origin,
                    (false, true),
                )?;
                let ty = ctx.quote(asked)?;
                let range = ctx.cx_mut().store_mut().add_terms(&matched.terms);
                ctx.add(Term::Tuple(ty, range), request.origin)
            }
            Plan::Ctor(ctor) => {
                crate::inductive::apply_constructor(ctx, request.origin, *ctor, &[], asked, true)?
            }
        };
        // Nothing more will be known of a field of a value the checker
        // builds: each is answered here.
        settle(ctx, mark, true)?;
        Ok(term)
    })(ctx);
    ctx.end_building();
    ctx.set_builds(was);
    let term = made?;
    let value = ctx.eval(term)?;
    ctx.unify(request.origin, &value, &request.stands_for)?;
    if ctx.depth() == request.depth
        && let Some(node) = ctx.cx().store().term(term)
    {
        // The node of a request is made apart, so a refusal is a fault.
        if !ctx.overwrite(request.node, node, request.origin) {
            return Err(ElabError::Core(CoreError::BadId));
        }
    }
    Ok(Built::Made)
}

/// What a request is built as.
enum Plan<'r> {
    /// A tuple of this type.
    Tuple(lus_core::value::Closure<'r>, Option<lus_term::ids::Class>),
    /// The one constructor that fits.
    Ctor(CtorId),
}

/// The constructors of a type that fit its indices, as rule 5 of
/// `lang.md` 1.3 counts them.
fn fitting<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (type_con, levels): (TypeConId, lus_core::value::Levels<'r>),
    args: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, Vec<CtorId>> {
    let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let arity = ctx.cx().store().telescope_len(decl.own_params) as usize;
    if args.len() < arity {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let params: Vec<Value> = args.iter().take(arity).cloned().collect();
    let indices: Vec<Value> = args.iter().skip(arity).cloned().collect();
    let mut fits = Vec::new();
    for ctor in &decl.ctors {
        let given = crate::matching::Params::of(ctx, (type_con, levels), &params);
        if crate::matching::fits(ctx, *ctor, given, &indices, origin)? {
            fits.push(*ctor);
        }
    }
    Ok(fits)
}

// ---- the errors ----------------------------------------------------------------

/// A path as a message writes it: the name of its local, or what stands for
/// one that has none, and its fields.
///
/// # Cost
///
/// One pass over the steps of the path, one lookup for the local and one for each
/// step in the cells of the local.
///
/// # Called by
///
/// [`crate::memory::forget`], `crate::moves::forget_cells`,
/// `crate::facts::stated_but`, [`crate::facts::state_pair`],
/// [`crate::tokens::open`].
pub(crate) fn path_text<'r>(ctx: &Ctx<'_, 'r>, root: Lvl, steps: &[(u32, Name)]) -> String {
    let mut text = match ctx.local_at(root) {
        // The tuple a `match` or a loop left has no name: a token in it is
        // named as its field is.
        Some(local) if local.name == crate::content::HIDDEN && !steps.is_empty() => String::new(),
        Some(local) => ctx.text_of(local.name),
        None => "_".to_string(),
    };
    for (number, name) in steps {
        if !text.is_empty() {
            text.push('.');
        }
        // What the cell of a local gives has no names of its own.
        match crate::memory::cell_field_text(ctx, root, *number) {
            Some(field) if steps.len() == 1 => text.push_str(field),
            _ => text.push_str(&ctx.text_of(*name)),
        }
    }
    text
}

/// The type a request asks, as a message writes it. An argument that is
/// still an unknown is written `_`, as a signature writes one it leaves
/// open (`lang.md` 2.3).
fn asked_text<'r>(ctx: &mut Ctx<'_, 'r>, asked: &Value<'r>) -> String {
    let names = ctx.names();
    let shown = ctx.show(asked, &names);
    let mut out = String::with_capacity(shown.len());
    let mut rest = shown.chars().peekable();
    while let Some(found) = rest.next() {
        if found != '?' || !rest.peek().is_some_and(char::is_ascii_digit) {
            out.push(found);
            continue;
        }
        // An unknown is printed `?n`, applied to the binders it stands
        // under.
        while rest.peek().is_some_and(char::is_ascii_digit) {
            rest.next();
        }
        if rest.peek() == Some(&'(') {
            let mut depth = 0u32;
            for inner in rest.by_ref() {
                match inner {
                    '(' => depth = depth.saturating_add(1),
                    ')' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                if depth == 0 {
                    break;
                }
            }
        }
        out.push('_');
    }
    out
}

/// Where a token went: "`made` went to `take` at line 4".
fn went_text<'r>(ctx: &Ctx<'_, 'r>, candidate: &Candidate<'r>, used: &TokenUse) -> String {
    let text = path_text(ctx, candidate.root, &candidate.steps.to_vec());
    let line = line_of(ctx, used.at);
    match &used.by {
        Some(by) => format!("`{text}` went to `{by}` at line {line}"),
        None => format!("`{text}` was used at line {line}"),
    }
}

/// LUS4018: no candidate answers a request, with where each token that
/// would have answered it went (`lang.md` 4.6).
fn no_token<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
    scan: &Scan<'r>,
    last: bool,
) -> ElabError<'r> {
    // Where the tokens went, a cell that ended and a count written apart are
    // asked of the decider, and most such errors are only carried by a move
    // that succeeds. Built short, the message names the request alone.
    let full = ctx.errors_in_full();
    if !full {
        ctx.built_short();
    }
    let mut went = Vec::new();
    for candidate in scan.candidates.iter().filter(|_| full) {
        let Some(used) = &candidate.used else {
            continue;
        };
        let mut fit = Fit::default();
        if let Ok(Answer::Yes | Answer::Chosen) =
            answers(ctx, request, asked, &candidate.ty, last, &mut fit)
        {
            went.push((used.by.clone(), went_text(ctx, candidate, used)));
        }
    }
    // An access that a read or a write took came back at its address: where
    // it went is the last use that kept it.
    let by_address = fit_by_address(ctx, asked);
    let kept = |by: &Option<By>| !by_address || !crate::memory::gives_back(by.as_ref());
    let went: Vec<String> = match went.iter().any(|(by, _)| kept(by)) {
        true => went
            .into_iter()
            .filter(|(by, _)| kept(by))
            .map(|(_, text)| text)
            .collect(),
        false => went.into_iter().map(|(_, text)| text).collect(),
    };
    // A statement that fails with an error built short is elaborated again
    // in full, so the type of a short one is never read.
    let ty = match full {
        true => asked_text(ctx, asked),
        false => String::new(),
    };
    let loc = ctx.loc(request.origin);
    let name = &request.name;
    // A field of a value the checker builds is named with that value.
    let asks = match &request.within {
        Some(within) => format!("`{name}` of {within}"),
        None => format!("`{name}`"),
    };
    // A cell ends before a call in tail position, and its accesses with
    // it (`lang.md` 2.10).
    let ended = match full && went.is_empty() {
        true => crate::memory::ended_at(ctx, asked).ok().flatten(),
        false => None,
    };
    // A piece at the address asked whose count 3.1 does not prove the one
    // asked is no other address (`lang.md` 3.2): the error says both.
    let recount = match (full && went.is_empty(), &ended) {
        (true, None) => scan
            .candidates
            .iter()
            .filter(|candidate| candidate.used.is_none())
            .find_map(|candidate| {
                other_count(ctx, asked, &candidate.ty, request.origin)
                    .ok()
                    .flatten()
                    .map(|counts| (candidate, counts))
            }),
        _ => None,
    };
    // The count is an argument the request type does not print, so the
    // message shows both: the one written and the one the piece has.
    let recount = recount.map(|(candidate, (wanted, found))| {
        let names = ctx.names();
        let wanted = ctx.show(&wanted, &names);
        let found = ctx.show(&found, &names);
        let path = path_text(ctx, candidate.root, &candidate.steps.to_vec());
        (path, wanted, found)
    });
    // An access at the address asked, at another type of the cell: the
    // address of a view prints as the address it views, so the message says
    // which type the access there has (`lang.md` 2.10).
    let retyped = match (full && went.is_empty(), &ended, &recount) {
        (true, None, None) => {
            let mut found = None;
            for candidate in scan.candidates.iter().filter(|one| one.used.is_none()) {
                if let Ok(Some(types)) = other_type(ctx, asked, &candidate.ty) {
                    found = Some((
                        path_text(ctx, candidate.root, &candidate.steps.to_vec()),
                        types,
                    ));
                    break;
                }
            }
            found
        }
        _ => None,
    };
    if let Some((path, (held, wanted))) = retyped {
        let message = format!(
            "no `{ty}` is in scope for {asks}: `{path}` is at that address with a cell of `{held}`, and the request asks a cell of `{wanted}`"
        );
        return ElabError::of(
            Diagnostic::new(codes::NO_ACCESS_HERE, loc, message)
                .with_data("binder", Data::str(name))
                .with_data("request", Data::str(ty)),
        );
    }
    let message = match (went.is_empty(), ended, recount) {
        (true, None, Some((path, wanted, found))) => format!(
            "no `{ty}` is in scope for {asks}: `{path}` is at that address with `{found}` cells, and the request writes `{wanted}`; 3.1 does not prove the two counts equal"
        ),
        (true, Some(local), _) => format!(
            "no `{ty}` is in scope for {asks}: the cell of `{local}` ends before a call in tail position, and its accesses with it; bind what the call gives first, `x = f(...);`, and give `x`"
        ),
        (true, None, None) => format!("no `{ty}` is in scope for {asks}"),
        (false, _, _) => format!("no `{ty}` is in scope for {asks}: {}", went.join(", ")),
    };
    let mut diagnostic = Diagnostic::new(codes::NO_ACCESS_HERE, loc, message)
        .with_data("binder", Data::str(name))
        .with_data("request", Data::str(ty));
    if !went.is_empty() {
        diagnostic = diagnostic.with_data(
            "went",
            Data::List(went.into_iter().map(Data::Str).collect()),
        );
    }
    // A token the search did not read may be the one asked: that is a
    // limit of the compiler, not an answer about the program.
    if scan.cut {
        diagnostic.code = codes::TERM_TOO_DEEP;
        diagnostic = diagnostic.with_note(
            loc,
            "the search did not read every field of a value in scope: one holds a value of \
             its own type, whose fields have no end, or its fields are deeper than the \
             checker goes: a limit of the compiler",
        );
    }
    ElabError::of(diagnostic)
}

/// The error of a request whose comparison with a token in scope went
/// past a limit of the checker: that token may be the one asked, so it
/// decides nothing, and it is LUS9002 with the error the request would be
/// and a note that names the limit (`lang.md` 4.6).
fn compared_too_deep<'r>(error: ElabError<'r>) -> ElabError<'r> {
    crate::moves::at_a_limit(
        error,
        format!(
            "comparing a token in scope with the one asked went past a limit of the \
             checker, an address of more than {} steps or a term deeper than {}, and \
             stopped: a limit of the compiler",
            crate::path::MAX_PATH,
            lus_term::error::MAX_DEPTH,
        ),
    )
}

/// The count the request writes and the count of the range a candidate
/// holds, where it is the range the request asks with another count
/// (`lang.md` 3.2). `None` for any other candidate.
fn other_count<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    let address = |ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>| -> Elab<'r, Option<Value<'r>>> {
        let forced = ctx.force(ty)?;
        Ok(lus_core::value::Former::of(&forced).and_then(|(_, args)| args.get(1).cloned()))
    };
    let (Some(wanted), Some(found)) = (address(ctx, asked)?, address(ctx, held)?) else {
        return Ok(None);
    };
    crate::moves::other_count(ctx, &wanted, &found, origin)
}

/// The types of the cell of `held` and of `asked`, two accesses at one
/// address by conversion, where those types differ: a cell of a some-type
/// and of its full type, or of the full type at two values. `None` otherwise.
fn other_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
) -> Elab<'r, Option<(String, String)>> {
    let Some(access) = ctx.cx().signature().builtins().global(Known::MemoryAccess) else {
        return Ok(None);
    };
    let (Some(wanted), Some(found)) = (
        crate::memory::arguments_of(ctx, asked, access, 4)?,
        crate::memory::arguments_of(ctx, held, access, 4)?,
    ) else {
        return Ok(None);
    };
    let (Some(wanted_at), Some(found_at)) = (wanted.get(1), found.get(1)) else {
        return Ok(None);
    };
    if !crate::call::converts_as_is(ctx, wanted_at, found_at)?
        || crate::call::converts_as_is(ctx, &wanted[0], &found[0])?
    {
        return Ok(None);
    }
    let names = ctx.names();
    Ok(Some((
        ctx.show(&found[0], &names),
        ctx.show(&wanted[0], &names),
    )))
}

/// LUS4020: several candidates answer a request (`lang.md` 4.6). The call
/// names the one it means.
fn several_answer<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    candidates: &[&Candidate<'r>],
) -> ElabError<'r> {
    let texts: Vec<String> = candidates
        .iter()
        .map(|one| path_text(ctx, one.root, &one.steps.to_vec()))
        .collect();
    let asked = request.ty;
    let ty = asked_text(ctx, &asked);
    let loc = ctx.loc(request.origin);
    let name = &request.name;
    let listed: Vec<String> = texts.iter().map(|text| format!("`{text}`")).collect();
    ElabError::of(
        Diagnostic::new(
            codes::SEVERAL_TOKENS_ANSWER,
            loc,
            format!(
                "{} are each a `{ty}`: write `{name} = ...` to say which one `{name}` takes",
                listed.join(", ")
            ),
        )
        .with_data("binder", Data::str(name))
        .with_data("request", Data::str(ty))
        .with_data(
            "candidates",
            Data::List(texts.into_iter().map(Data::Str).collect()),
        ),
    )
}

/// LUS2002: a request whose type still mentions an unknown where its
/// statement ends (`lang.md` 4.6).
fn cannot_infer<'r>(ctx: &mut Ctx<'_, 'r>, request: &Request<'r>) -> ElabError<'r> {
    let asked = request.ty;
    let ty = asked_text(ctx, &asked);
    let loc = ctx.loc(request.origin);
    let name = &request.name;
    ElabError::of(
        Diagnostic::new(
            codes::CANNOT_INFER,
            loc,
            format!("cannot infer `{name}`; write `{name} = ...`"),
        )
        .with_data("type", Data::str(ty))
        .with_data("binder", Data::str(name))
        .with_data("write", Data::str(format!("{name} = ..."))),
    )
}

/// The file of the module that declares a type, as a message names it:
/// `array_list.lus`.
///
/// # Cost
///
/// Constant time: a lookup and one format.
///
/// # Called by
///
/// [`crate::moves::field_outside`], `crate::moves::not_visible`.
pub(crate) fn module_file<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId) -> String {
    let name = ctx
        .type_info(type_con)
        .map(|info| ctx.session().name_of(info.module))
        .unwrap_or("");
    let last = name.rsplit('.').next().unwrap_or(name);
    format!("{last}.lus")
}

/// The name of a type former.
fn former_text<'r>(ctx: &Ctx<'_, 'r>, type_con: TypeConId) -> String {
    ctx.cx()
        .signature()
        .type_con(type_con)
        .map(|decl| ctx.text_of(decl.name))
        .unwrap_or_default()
}

/// LUS4022 for a request that only a build would answer, of a type whose
/// constructor is not visible here (`lang.md` 4.6).
fn built_outside<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    type_con: TypeConId,
) -> ElabError<'r> {
    let asked = request.ty;
    let ty = asked_text(ctx, &asked);
    let loc = ctx.loc(request.origin);
    let file = module_file(ctx, type_con);
    let name = &request.name;
    ElabError::of(
        Diagnostic::new(
            codes::OPENED_OUTSIDE_ITS_MODULE,
            loc,
            format!(
                "no `{ty}` is in scope for `{name}`, and only `{file}` builds one from its fields"
            ),
        )
        .with_data("binder", Data::str(name))
        .with_data("request", Data::str(ty))
        .with_data("module", Data::str(file)),
    )
}

/// What a request that no candidate answers is, when a token in scope
/// holds what it asks: the token is taken apart where its one constructor is
/// visible, and it is LUS4022 where it is not (`lang.md` 4.6). With no such
/// token it is `none`, the error of a request nothing answers.
fn inside_a_token<'r>(
    ctx: &mut Ctx<'_, 'r>,
    request: &Request<'r>,
    asked: &Value<'r>,
    scan: &Scan<'r>,
    none: ElabError<'r>,
) -> Elab<'r, ElabError<'r>> {
    for whole in scan.wholes.iter().filter(|one| one.at.used.is_none()) {
        let Value::TypeCon(_, args, levels) = ctx.force(&whole.at.ty)? else {
            continue;
        };
        // An index that is still an unknown leaves no one constructor.
        let Ok(fits) = fitting(ctx, (whole.type_con, levels), &args, request.origin) else {
            continue;
        };
        let [only] = fits.as_slice() else {
            continue;
        };
        if !holds_the_former(ctx, *only, asked, 0) {
            continue;
        }
        if ctx.ctor_is_visible(whole.type_con, *only) {
            let ElabError::Plain(otherwise) = none else {
                return Ok(none);
            };
            return Ok(ElabError::Move(Box::new(crate::moves::Move {
                kind: crate::moves::Kind::Open {
                    token: crate::moves::Token {
                        root: whole.at.root,
                        steps: whole.at.steps.to_vec(),
                    },
                    ctor: *only,
                },
                at: request.origin,
                binder: request.name.clone(),
                otherwise: *otherwise,
            })));
        }
        let ty = asked_text(ctx, asked);
        let loc = ctx.loc(request.origin);
        let text = path_text(ctx, whole.at.root, &whole.at.steps.to_vec());
        let former = former_text(ctx, whole.type_con);
        let file = module_file(ctx, whole.type_con);
        let name = &request.name;
        return Ok(ElabError::of(
            Diagnostic::new(
                codes::OPENED_OUTSIDE_ITS_MODULE,
                loc,
                format!(
                    "the `{ty}` that `{name}` asks is inside `{text}`, a `{former}`, which only `{file}` opens"
                ),
            )
            .with_data("binder", Data::str(name))
            .with_data("request", Data::str(ty))
            .with_data("content", Data::str(text))
            .with_data("module", Data::str(file)),
        ));
    }
    Ok(none)
}

/// Whether a field of a constructor has the type former a request asks, as
/// its declaration writes it, or holds a value that has one.
fn holds_the_former<'r>(ctx: &Ctx<'_, 'r>, ctor: CtorId, asked: &Value<'r>, rec: u32) -> bool {
    if rec >= lus_term::error::MAX_DEPTH {
        return false;
    }
    let Some(decl) = ctx.cx().signature().ctor(ctor) else {
        return false;
    };
    let Some(fields) = ctx.cx().store().telescope(decl.own_fields) else {
        return false;
    };
    let store = ctx.cx().store();
    fields.iter().any(|field| {
        let head = match store.term(field.ty) {
            Some(Term::App(head, _)) => store.term(head),
            other => other,
        };
        match (head, asked) {
            (Some(Term::TypeCon(one, ..)), Value::TypeCon(other, ..)) if one == *other => true,
            (Some(Term::Global(one, ..)), Value::Rigid(Head::Global(other, ..), _)) => {
                one == *other
            }
            (Some(Term::TypeCon(inner, ..)), _) => {
                ctx.cx().signature().type_con(inner).is_some_and(|decl| {
                    decl.ctors
                        .iter()
                        .any(|ctor| holds_the_former(ctx, *ctor, asked, rec.saturating_add(1)))
                })
            }
            _ => false,
        }
    })
}

/// Takes a token in scope apart with the constructor `ctor`, the one its
/// type leaves, around what `body` makes: its fields come into scope with
/// no name, and that is the one use of it, as a pattern binding is
/// (`lang.md` 4.6). `made` is the move that asks it.
///
/// # Cost
///
/// One [`at_path`], one [`path_text`], and one `crate::matching::open_token`, which
/// elaborates `body` once under the fields of the token; the cost is that of
/// `body` and of the pattern.
///
/// # Called by
///
/// `crate::moves::write_move`.
pub fn open<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &crate::moves::Move<'r>,
    token: &crate::moves::Token,
    ctor: CtorId,
    expected: &Value<'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let (term, _, ty) = at_path(ctx, token.root, &token.steps, made.at)?;
    let text = path_text(ctx, token.root, &token.steps);
    crate::matching::open_token(ctx, (term, &ty, &text), ctor, made.at, expected, body)
}

/// LUS9002: a request whose nested builds spent the work the checker gives a
/// definition (`lang.md` 4.6).
fn built_too_deep<'r>(ctx: &mut Ctx<'_, 'r>, request: &Request<'r>) -> ElabError<'r> {
    let asked = request.ty;
    let ty = asked_text(ctx, &asked);
    let loc = ctx.loc(request.origin);
    let name = &request.name;
    ElabError::of(
        Diagnostic::new(
            codes::TERM_TOO_DEEP,
            loc,
            format!(
                "`{name}`, a `{ty}`, is built in so many nested builds that they spent the work the checker gives a definition: write the constructor at the call"
            ),
        )
        .with_data("binder", Data::str(name))
        .with_data("request", Data::str(ty)),
    )
}

/// A token in scope that was not used: where it stands, and its type.
///
/// # Invariants
///
/// `steps` are the fields of the path from the local `root` inwards, as for
/// [`Unused`], and no use covers the token it names.
pub(crate) struct Unspent<'r> {
    /// The local its path starts at.
    pub root: Lvl,
    /// The fields of the path, from the local inwards.
    pub steps: Vec<(u32, Name)>,
    /// Its type.
    pub ty: Value<'r>,
}

/// Every token the body holds where the checker stands that no use covers,
/// in scope order: what the facts of `lang.md` 4.6 are stated of.
///
/// # Cost
///
/// One read of the scope for every token no use covers, as [`unused`], and a clone
/// of the candidates it keeps: linear in the tokens in scope.
///
/// # Called by
///
/// `crate::cases::held`.
pub(crate) fn unspent<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Vec<Unspent<'r>>> {
    unspent_under(ctx, None)
}

/// The same, of the tokens whose type former may be this one: the others
/// are not of it, whatever an unknown is solved to ([`may_answer`]).
///
/// # Cost
///
/// As [`unspent`], with only the tokens whose type former may be the one given.
///
/// # Called by
///
/// [`crate::moves::bytes_held`], `crate::facts::pending`,
/// `crate::facts::accesses`.
pub(crate) fn unspent_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    former: impl Into<lus_core::value::Former>,
) -> Elab<'r, Vec<Unspent<'r>>> {
    unspent_under(ctx, Some(former.into().into()))
}

fn unspent_under<'r>(ctx: &mut Ctx<'_, 'r>, former: Option<Former>) -> Elab<'r, Vec<Unspent<'r>>> {
    let scan = scan_unused(ctx, ctx.locals_len(), None, false, former)?;
    Ok(scan
        .candidates
        .into_iter()
        .filter(|candidate| candidate.used.is_none())
        .map(|candidate| Unspent {
            root: candidate.root,
            steps: candidate.steps.to_vec(),
            ty: candidate.ty,
        })
        .collect())
}

/// Every value in scope and every field of one that the search reaches,
/// used or not, whose type is of this former, in scope order: where a fact of
/// that former that the search reads stands (`lang.md` 4.6).
///
/// # Cost
///
/// One read of the scope for every value in scope and every field of one that
/// the search reaches, whose type former may be the one given, used or not:
/// linear in the values in scope and the size of the records on them. Then one
/// [`Ctx::force`] of the type of each, and a copy of the path of each that is
/// of the former. A path is copied only there: a proof over the cells of a
/// long array holds a field at each depth, and copying every path would be
/// quadratic in its length.
///
/// # Called by
///
/// `crate::facts::frozen_in_scope`, [`crate::memory::pieces`].
pub(crate) fn every_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    former: impl Into<lus_core::value::Former>,
) -> Elab<'r, Vec<Unspent<'r>>> {
    let former = former.into();
    let wanted = Wanted::Of(former.into());
    let scan = scope::read(ctx, ctx.locals_len(), None, true, wanted)?;
    let mut found = Vec::new();
    for candidate in scan.candidates {
        if former.arguments(&ctx.force(&candidate.ty)?).is_none() {
            continue;
        }
        found.push(Unspent {
            root: candidate.root,
            steps: candidate.steps.to_vec(),
            ty: candidate.ty,
        });
    }
    Ok(found)
}
