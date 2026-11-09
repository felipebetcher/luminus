//! The measure the checker finds for a recursion that is not structural
//! (`lang.md` 2.14, step 2 of "How it ends").
//!
//! The checker tries a fixed list, in order, and takes the first candidate
//! that goes down at every self call: `truncated_difference(natural(b), natural(a))` for each test
//! `a < b` in the body with a side that leaves, `natural(x)` for each `u64` state
//! or parameter, `x` for each `Natural` one and `length(x)` for each `List` one.
//!
//! **One elaboration.** The `loop` or the `function` is elaborated with an
//! unknown `?m` in place of the measure: a `Natural` of the state. Its fuel is
//! `Accessible` over `?m` at the state, and every call owes `NaturalLess(?m(new), ?m(old))`
//! as a hole like any other. The candidates are read from the syntax of the
//! body and elaborated in the scope of the head, where the state is in
//! scope, and each keeps the solution it would give `?m`.
//!
//! **The search.** At the end of the definition, before the other holes are
//! decided, each candidate is given to `?m` in turn and the decrease holes of
//! that recursion alone are decided. The first candidate under which all of
//! them hold is kept. A candidate that fails is taken back, and so is
//! everything its holes solved. When none is left, LUS5005 lists each
//! candidate with the counterexample that ruled it out. The measure is
//! erased, so which one was found changes nothing that runs.
//!
//! **Which tests count.** A test is a `<` that a binding with exits
//! (`yes(..) = a < b else { .. }`) or a `match a < b { .. }` takes apart. Its
//! two sides are the branches after `else` and the rest of the block, or the
//! branches of the `match`, and one side has to hold no call of the loop's
//! name: that is the side that leaves. `a` and `b` have to be writable at the
//! loop's head, which is where the measure stands: a literal, a name that no
//! binding of the body made before the test, or a path of one. Only the tests
//! of the body itself count: a `loop`, a `function` or a lambda inside it has
//! tests of its own.

use lus_core::check::typing::type_of;
use lus_core::value::Value;
use lus_diag::codes;
use lus_syntax::ast::{BinOp, Branch, Expr, ExprId, NodeId, PatId, Stmt, StmtId};
use lus_syntax::intern::Symbol;
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, MetaId, Origin, TermId};
use lus_term::library::Known;
use lus_term::term::Term;

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError, RuledOut};
use crate::expr::check;
use crate::holes::{FoundHole, is_nat, unsigned};
use crate::measure::{self, Built};

/// How deep the walk over the body goes. The parser stops far below this, so
/// no source reaches it; a body deeper than that gives no test from there on.
const MAX_WALK: u32 = 512;

/// One candidate measure: how a reader would write it, the term it is in the
/// scope of the loop's head, and the value the unknown of the measure takes
/// for it.
#[derive(Clone)]
pub struct Candidate<'r> {
    /// The measure as a reader would write it in `every_natural_is_accessible(n = ...)`.
    pub text: String,
    /// The measure, under the binders of the loop's head.
    pub term: TermId,
    /// The solution of the unknown that stands for the measure, written in
    /// its scope, and the same as a term there.
    solution: (Value<'r>, TermId),
}

/// The search for the measure of one recursion.
#[derive(Clone)]
pub struct Search<'r> {
    /// The unknown that stands for the measure, a function of the head's
    /// scope.
    pub meta: MetaId,
    /// Where the `loop` or the `function` is written.
    pub origin: Origin,
    /// Whether it is a `loop`: LUS5005 points at a loop, and at the first
    /// call that does not go down in a function (`lang.md` 2.14).
    pub is_loop: bool,
    /// The state or the parameters, which the structural check tried first.
    pub params: Vec<String>,
    /// The candidates, in the order of `lang.md` 2.14.
    pub candidates: Vec<Candidate<'r>>,
    /// The hole site of each decrease a call of the loop owes, in the order
    /// the calls were met.
    pub sites: Vec<usize>,
}

/// What the search reads from the loop: the name a call uses, the state in
/// declaration order, and the body.
pub struct Head {
    /// The names the body calls itself by: its label, and the name a
    /// forward declaration gave it, which stands for it inside its own cycle
    /// (`lang.md` 2.2).
    pub self_names: Vec<Symbol>,
    /// The state variables, or the parameters of a `function`, in order.
    pub states: Vec<Symbol>,
    /// The body.
    pub body: ExprId,
}

/// The measure of a recursion the checker makes a fuel for, made where the
/// state is in scope: an unknown `Natural` of the scope, its fuel, and the search
/// that will find it, registered on the context. `written` is the `loop` or
/// the `function`. The number is the place of the search, which the calls
/// give their decrease holes to.
pub fn begin<'r>(
    ctx: &mut Ctx<'_, 'r>,
    written: ExprId,
    head: &Head,
    origin: Origin,
) -> Elab<'r, (Built, u32)> {
    let loc = ctx.expr_loc(written);
    let at_hole = ctx.origin_of_expr(written);
    let is_loop = matches!(ctx.expr(written), Expr::Loop(_));
    let params = head
        .states
        .iter()
        .map(|sym| ctx.text(*sym).to_string())
        .collect();
    // An earlier attempt found an order of measures, which is the measure
    // now: its search has nothing left to choose.
    if let Some(order) = ctx.order_of(written).filter(|order| order.len() >= 2) {
        let was = ctx.set_position(Position::Erased);
        let made = ordered(ctx, head, &order, (loc, at_hole, origin));
        ctx.set_position(was);
        let (built, meta) = made?;
        let search = ctx.register_search(Search {
            meta,
            origin: at_hole,
            is_loop,
            params,
            candidates: Vec::new(),
            sites: Vec::new(),
        });
        return Ok((built, search));
    }
    let nat = measure::nat_value(ctx, loc)?;
    // A measure is erased (`lang.md` 2.14), and so is everything it is made
    // of.
    let was = ctx.set_position(Position::Erased);
    let made: Elab<(Built, MetaId, Vec<Candidate>)> = (|ctx: &mut Ctx<'_, 'r>| {
        let (term, value) = ctx.fresh_meta(&nat, at_hole)?;
        let Value::Flex(meta, _) = value else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let found = candidates(ctx, head, meta)?;
        let built = measure::one(ctx, term, loc, origin)?;
        Ok((built, meta, found))
    })(ctx);
    ctx.set_position(was);
    let (built, meta, found) = made?;
    let search = ctx.register_search(Search {
        meta,
        origin: at_hole,
        is_loop,
        params,
        candidates: found,
        sites: Vec::new(),
    });
    Ok((built, search))
}

/// The measure over an order of candidates an earlier attempt found, the
/// first counting most: the unknown of the measure, solved with the nested
/// pairs of the candidates, and its fuel (`lang.md` 2.14).
fn ordered<'r>(
    ctx: &mut Ctx<'_, 'r>,
    head: &Head,
    order: &[u32],
    (loc, at_hole, origin): (lus_diag::span::Loc, Origin, Origin),
) -> Elab<'r, (Built, MetaId)> {
    let found = candidate_terms(ctx, head)?;
    let mut values = Vec::with_capacity(order.len());
    for place in order {
        let Some((_, term)) = usize::try_from(*place).ok().and_then(|at| found.get(at)) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        values.push(ctx.eval(*term)?);
    }
    let (suffixes, value) = measure::ordered(ctx, &values, loc, origin)?;
    let Some(&(ty, _)) = suffixes.last() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let ty = ctx.eval(ty)?;
    let (term, unknown) = ctx.fresh_meta(&ty, at_hole)?;
    let Value::Flex(meta, _) = unknown else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (solved, written) = ctx.solution_here(meta, &value)?;
    ctx.cx_mut().metas_mut().solve(meta, solved, written)?;
    let built = measure::of_order(ctx, suffixes, term, loc, origin)?;
    Ok((built, meta))
}

/// Runs every search of the definition, in the order their recursions were
/// met, and leaves each unknown solved with the first candidate that goes
/// down at every call (`lang.md` 2.14). The first with none is LUS5005.
pub fn run<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    let searches = ctx.take_searches();
    for (at, search) in searches.iter().enumerate() {
        // Something else fixed the measure already, and the holes judge it
        // as they would judge a written one.
        if ctx.cx().metas().is_solved(search.meta) {
            continue;
        }
        let others = stand_ins(ctx, &searches, at)?;
        let chosen = choose(ctx, search);
        for meta in others {
            ctx.cx_mut().metas_mut().unsolve(meta)?;
        }
        chosen?;
    }
    Ok(())
}

/// Gives the measure of every other recursion that has none yet its first
/// candidate, for the time one search runs, and says which it gave one.
///
/// A measure stands in the type of its fuel, and the fuel is in scope at every
/// call nested in its recursion: a jump to an outer loop from an inner one
/// has the inner fuel in scope, and every call of the inner loop has the
/// outer one. A goal with an unknown in scope is not looked at (`lang.md`
/// 3.1, "When"), so without this each of the two would wait for the other,
/// and a decrease nobody looked at would pass for one that holds. A fuel is
/// erased and no decision reads its type, so which candidate stands in
/// changes no verdict of this search.
fn stand_ins<'r>(
    ctx: &mut Ctx<'_, 'r>,
    searches: &[Search<'r>],
    at: usize,
) -> Elab<'r, Vec<MetaId>> {
    let mut given = Vec::new();
    for (other, search) in searches.iter().enumerate() {
        if other == at || ctx.cx().metas().is_solved(search.meta) {
            continue;
        }
        let Some(first) = search.candidates.first() else {
            continue;
        };
        let (value, term) = first.solution;
        ctx.cx_mut().metas_mut().solve(search.meta, value, term)?;
        given.push(search.meta);
    }
    Ok(given)
}

/// Tries the candidates of one search in order and keeps the first under
/// which every decrease of its recursion holds. None is LUS5005.
fn choose<'r>(ctx: &mut Ctx<'_, 'r>, search: &Search<'r>) -> Elab<'r, ()> {
    let mut tried = Vec::new();
    // A decrease that a limit of the checker kept from being decided says
    // nothing of its candidate (`lang.md` 3.1): it is not ruled out, and the
    // first such one is the answer where no candidate holds.
    let mut at_a_limit = None;
    for candidate in &search.candidates {
        let (value, term) = candidate.solution;
        ctx.cx_mut().metas_mut().solve(search.meta, value, term)?;
        let Some(hole) = ctx.attempt_sites(&search.sites)? else {
            return Ok(());
        };
        ctx.cx_mut().metas_mut().unsolve(search.meta)?;
        match hole.error.as_deref() {
            Some(error) if error.code == codes::TERM_TOO_DEEP => {
                if at_a_limit.is_none() {
                    let loc = ctx.loc(hole.origin);
                    let found = crate::holes::diagnostic(loc, error).with_note(
                        loc,
                        format!(
                            "this is the decrease of `{}`, a measure the checker tried; no other candidate goes down",
                            candidate.text
                        ),
                    );
                    at_a_limit = Some(found);
                }
            }
            _ => tried.push(ruled_out(ctx, candidate, &hole)),
        }
    }
    if let Some(found) = at_a_limit {
        return Err(ElabError::of(found));
    }
    // No one candidate goes down at every call: an order of them may, where
    // each call keeps the ones before the one that goes down there. The
    // statement is elaborated again with the measure over that order.
    if let Some(order) = lexicographic(ctx, search)? {
        ctx.set_order(search.origin, order);
    }
    // A loop is what cannot be shown to end. In a function it is the first
    // call the first candidate does not go down at, or the first call at all
    // when the list is empty.
    let at = match search.is_loop {
        true => search.origin,
        false => tried
            .first()
            .map(|one| one.origin)
            .or_else(|| {
                search
                    .sites
                    .first()
                    .and_then(|site| ctx.hole_sites().get(*site))
                    .map(|site| site.origin)
            })
            .unwrap_or(search.origin),
    };
    let loc = ctx.loc(at);
    Err(crate::error::cannot_prove_that_it_ends(
        loc,
        search.is_loop,
        &search.params,
        &tried,
    ))
}

/// An order of the candidates of a search under which every decrease holds
/// lexicographically, found as GuessLex finds one (Bulwahn, Krauss and
/// Nipkow): a candidate that goes down at some of the calls left and stays
/// at the others is taken, the calls it goes down at are dropped, and so on
/// until none is left. A candidate stays at a call when its two sides there
/// are one value by conversion. Taking any such candidate never keeps an
/// order from being found, so the first one is taken. `None` when no order
/// of two or more is found.
///
/// # Cost
///
/// At most one decision of one decrease and one conversion for each
/// candidate and each call, each kept once found.
fn lexicographic<'r>(ctx: &mut Ctx<'_, 'r>, search: &Search<'r>) -> Elab<'r, Option<Vec<u32>>> {
    let calls = search.sites.len();
    let mut below: Vec<Vec<Option<bool>>> = vec![vec![None; calls]; search.candidates.len()];
    let mut same: Vec<Vec<Option<bool>>> = below.clone();
    let mut left: Vec<usize> = (0..calls).collect();
    let mut order = Vec::new();
    while !left.is_empty() {
        let mut taken = None;
        for (place, candidate) in search.candidates.iter().enumerate() {
            if order.contains(&u32::try_from(place).unwrap_or(u32::MAX)) {
                continue;
            }
            let (value, term) = candidate.solution;
            ctx.cx_mut().metas_mut().solve(search.meta, value, term)?;
            let read = column(ctx, search, &left, place, (&mut below, &mut same));
            ctx.cx_mut().metas_mut().unsolve(search.meta)?;
            if let Some(down) = read? {
                taken = Some((place, down));
                break;
            }
        }
        let Some((place, down)) = taken else {
            return Ok(None);
        };
        order.push(u32::try_from(place).unwrap_or(u32::MAX));
        left.retain(|call| !down.contains(call));
    }
    Ok((order.len() >= 2).then_some(order))
}

/// What is known of each candidate at each call: whether its argument goes
/// down there, or stays the same, `None` until asked.
type Answers = [Vec<Option<bool>>];

/// The calls of `left` the candidate at `place` goes down at, when it goes
/// down at one and stays at every other; `None` otherwise. The unknown of the
/// measure holds the candidate.
fn column<'r>(
    ctx: &mut Ctx<'_, 'r>,
    search: &Search<'r>,
    left: &[usize],
    place: usize,
    (below, same): (&mut Answers, &mut Answers),
) -> Elab<'r, Option<Vec<usize>>> {
    let mut down = Vec::new();
    for &call in left {
        let Some(&site) = search.sites.get(call) else {
            continue;
        };
        let known = below
            .get(place)
            .and_then(|row| row.get(call))
            .copied()
            .flatten();
        let goes_down = match known {
            Some(answer) => answer,
            None => {
                let answer = ctx.attempt_sites(&[site])?.is_none();
                if let Some(slot) = below.get_mut(place).and_then(|row| row.get_mut(call)) {
                    *slot = Some(answer);
                }
                answer
            }
        };
        if goes_down {
            down.push(call);
            continue;
        }
        let known = same
            .get(place)
            .and_then(|row| row.get(call))
            .copied()
            .flatten();
        let stays = match known {
            Some(answer) => answer,
            None => {
                let answer = ctx.site_sides_convert(site)?;
                if let Some(slot) = same.get_mut(place).and_then(|row| row.get_mut(call)) {
                    *slot = Some(answer);
                }
                answer
            }
        };
        if !stays {
            return Ok(None);
        }
    }
    Ok((!down.is_empty()).then_some(down))
}

/// What LUS5005 says about one candidate: the hole that failed with it.
fn ruled_out<'r>(ctx: &Ctx<'_, 'r>, candidate: &Candidate<'r>, hole: &FoundHole) -> RuledOut {
    let data = hole
        .error
        .as_ref()
        .map(|error| error.data.clone())
        .unwrap_or_default();
    let counterexample = data
        .iter()
        .find(|(key, _)| *key == "counterexample")
        .map(|(_, value)| value.clone());
    let goal = data
        .iter()
        .find(|(key, _)| *key == "goal")
        .and_then(|(_, value)| match value {
            lus_diag::diagnostic::Data::Str(text) => Some(text.clone()),
            _ => None,
        })
        .unwrap_or_else(|| hole.goal.clone());
    RuledOut {
        measure: candidate.text.clone(),
        at: ctx.loc(hole.origin),
        origin: hole.origin,
        goal,
        counterexample,
        reason: hole
            .error
            .as_ref()
            .map(|error| error.message.clone())
            .unwrap_or_default(),
    }
}

// ---- the candidates ----------------------------------------------------------

/// The candidates of `lang.md` 2.14 for a recursion, in order, each
/// elaborated in the scope of its head. A candidate that is not a `Natural` there, or
/// that reads as one already taken, is left out.
pub fn candidates<'r>(
    ctx: &mut Ctx<'_, 'r>,
    head: &Head,
    meta: MetaId,
) -> Elab<'r, Vec<Candidate<'r>>> {
    let mut made: Vec<Candidate> = Vec::new();
    for (text, term) in candidate_terms(ctx, head)? {
        let value = ctx.eval(term)?;
        let solution = ctx.solution_here(meta, &value)?;
        made.push(Candidate {
            text,
            term,
            solution,
        });
    }
    Ok(made)
}

/// The candidates of [`candidates`], each as a reader would write it and as
/// a term where the head stands, in the same order: an order an earlier
/// attempt found names them by their places.
fn candidate_terms<'r>(ctx: &mut Ctx<'_, 'r>, head: &Head) -> Elab<'r, Vec<(String, TermId)>> {
    let mut terms: Vec<TermId> = Vec::new();
    for (lower, upper) in tests(ctx, head) {
        if let Some(term) = width(ctx, lower, upper) {
            terms.push(term);
        }
    }
    let states = states(ctx, head)?;
    for kind in [Kind::U64, Kind::Nat, Kind::List] {
        for (found, term) in &states {
            if *found == kind {
                terms.push(*term);
            }
        }
    }
    let mut made: Vec<(String, TermId)> = Vec::new();
    for term in terms {
        if !is_a_nat(ctx, term)? {
            continue;
        }
        let names = ctx.names();
        let text = ctx.print(term, &names);
        if made.iter().any(|(taken, _)| *taken == text) {
            continue;
        }
        made.push((text, term));
    }
    Ok(made)
}

/// The kind of a state variable that gives a candidate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// A `u64`: its candidate is `natural(x)`.
    U64,
    /// A `Natural`: its candidate is `x`.
    Nat,
    /// A `List`: its candidate is `length(x)`.
    List,
}

/// The state variables that give a candidate, in declaration order, each with
/// its kind and its candidate.
fn states<'r>(ctx: &mut Ctx<'_, 'r>, head: &Head) -> Elab<'r, Vec<(Kind, TermId)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (list, length) = (
        builtins.type_con(Known::PreludeList),
        builtins.global(Known::PreludeLength),
    );
    let mut found = Vec::new();
    for sym in &head.states {
        let Some(at) = ctx.lookup_local(*sym) else {
            continue;
        };
        let Some(local) = ctx.local(at).cloned() else {
            continue;
        };
        if !local.kind.binds() {
            continue;
        }
        let Some(ix) = local.level.to_index(ctx.depth()) else {
            continue;
        };
        let origin = Origin::CHECKER;
        let var = ctx.add(Term::Var(ix), origin);
        if let Some(keys) = unsigned(ctx.cx(), &local.ty)? {
            if let Some(nat) = builtins.global(Known::FixedIntegersNatural) {
                found.push((Kind::U64, number(ctx, nat, &keys, var)));
            }
            continue;
        }
        if is_nat(ctx.cx_mut(), &builtins, &local.ty)? {
            found.push((Kind::Nat, var));
            continue;
        }
        let (Some(list), Some(length)) = (list, length) else {
            continue;
        };
        // `length` takes the type of the items first, which the core writes
        // as it writes every implicit argument (`lang.md` 2.3).
        if let Value::TypeCon(id, args, ..) = ctx.force(&local.ty)?
            && id == list
            && let [item] = &args[..]
        {
            let item = ctx.quote(item)?;
            found.push((Kind::List, call(ctx, length, &[item, var])));
        }
    }
    Ok(found)
}

/// `truncated_difference(natural(b), natural(a))` for a test `a < b`, with `a` and `b` elaborated as
/// values of one unsigned type where the loop's head stands: the type of the
/// side that is no literal, as the operator takes it (`lang.md` 2.12). Two
/// sides of any other type give no candidate.
fn width<'r>(ctx: &mut Ctx<'_, 'r>, lower: ExprId, upper: ExprId) -> Option<TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let nat = builtins.global(Known::FixedIntegersNatural)?;
    let sub = builtins.global(Known::PreludeTruncatedDifference)?;
    let literal = |ctx: &Ctx<'_, 'r>, expr: ExprId| {
        matches!(ctx.expr(expr), Expr::Number(_) | Expr::Negative(_))
    };
    let typed = match literal(ctx, lower) {
        true => upper,
        false => lower,
    };
    let (_, ty) = crate::expr::infer(ctx, typed).ok()?;
    let keys = unsigned(ctx.cx(), &ty).ok()??;
    let lower = check(ctx, lower, &ty).ok()?;
    let upper = check(ctx, upper, &ty).ok()?;
    let lower = number(ctx, nat, &keys, lower);
    let upper = number(ctx, nat, &keys, upper);
    Some(call(ctx, sub, &[upper, lower]))
}

/// `natural(x)`, with what `natural` takes before the integer.
fn number<'r>(ctx: &mut Ctx<'_, 'r>, nat: GlobalId, keys: &[CtorId], x: TermId) -> TermId {
    let mut args: Vec<TermId> = keys
        .iter()
        .map(|ctor| lus_core::make::add_ctor(ctx.cx_mut(), *ctor, Origin::CHECKER))
        .collect();
    args.push(x);
    call(ctx, nat, &args)
}

/// A global applied to its arguments.
fn call<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId, args: &[TermId]) -> TermId {
    let origin = Origin::CHECKER;
    let head = lus_core::make::add_global(ctx.cx_mut(), global, origin);
    let range = ctx.cx_mut().store_mut().add_terms(args);
    ctx.add(Term::App(head, range), origin)
}

/// Whether a candidate is a `Natural` in the scope it was built in, which is what
/// a measure has to be (`lang.md` 2.14). One the core cannot type is none.
fn is_a_nat<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, bool> {
    let builtins = *ctx.cx().signature().builtins();
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    let Ok(ty) = type_of(cx, levels, &mut locals, term) else {
        return Ok(false);
    };
    Ok(is_nat(ctx.cx_mut(), &builtins, &ty)?)
}

// ---- the tests of the body ---------------------------------------------------

/// Every test `a < b` of the body with a side that leaves and both sides
/// writable at the loop's head, in the order of the body, as the two
/// expressions `a` and `b`.
pub fn tests<'r>(ctx: &Ctx<'_, 'r>, head: &Head) -> Vec<(ExprId, ExprId)> {
    let mut walk = Walk {
        ctx,
        self_names: &head.self_names,
        bound: Vec::new(),
        found: Vec::new(),
    };
    walk.expr(head.body, 0);
    walk.found
}

/// The walk over a body that finds its tests.
struct Walk<'c, 's, 'r> {
    ctx: &'c Ctx<'s, 'r>,
    /// The names of the loop, whose calls are the back edges.
    self_names: &'c [Symbol],
    /// The names the body bound so far, where the walk stands.
    bound: Vec<Symbol>,
    /// The tests found so far.
    found: Vec<(ExprId, ExprId)>,
}

impl<'r> Walk<'_, '_, 'r> {
    fn expr(&mut self, expr: ExprId, depth: u32) {
        if depth >= MAX_WALK {
            return;
        }
        let next = depth.saturating_add(1);
        match self.ctx.expr(expr) {
            Expr::Block { stmts, tail } => {
                let mark = self.bound.len();
                let list = self.ctx.stmt_list(stmts);
                for (at, stmt) in list.iter().enumerate() {
                    let rest = list.get(at.saturating_add(1)..).unwrap_or_default();
                    self.stmt(*stmt, rest, tail, next);
                }
                if let Some(tail) = tail {
                    self.expr(tail, next);
                }
                self.bound.truncate(mark);
            }
            Expr::Match {
                scrutinee,
                branches,
            } => {
                self.expr(scrutinee, next);
                let branches = self.branches(branches);
                if let Some((lower, upper)) = self.less(scrutinee) {
                    let leaves = branches
                        .iter()
                        .any(|branch| !self.calls_in(NodeId::Expr(branch.body)));
                    self.note(lower, upper, leaves);
                }
                self.walk_branches(&branches, next);
            }
            Expr::Call { head, args } => {
                self.expr(head, next);
                for arg in self.ctx.args(args) {
                    self.expr(arg.value, next);
                }
            }
            Expr::Tuple(elems) => {
                for arg in self.ctx.args(elems) {
                    self.expr(arg.value, next);
                }
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(lhs, next);
                self.expr(rhs, next);
            }
            Expr::Async(inner) | Expr::Await(inner) => self.expr(inner, next),
            Expr::Path { base, .. } => self.expr(base, next),
            // A lambda, a function or a loop inside the body has tests of its
            // own, and none of them is a test of this loop.
            Expr::Lambda { .. }
            | Expr::Function(_)
            | Expr::Loop(_)
            | Expr::TypeDef(_)
            | Expr::TupleType(_)
            | Expr::Error
            | Expr::Type
            | Expr::Hole
            | Expr::Name(_)
            | Expr::Number(_)
            | Expr::Str(_)
            // The forms of classes, keys, addresses and arrays hold no test
            // the search reads.
            | Expr::SelfFn
            | Expr::SelfType
            | Expr::Ctor(_)
            | Expr::Marked { .. }
            | Expr::Const(_)
            | Expr::Deref(_)
            | Expr::AddressOf(_)
            | Expr::Negative(_)
            | Expr::Given
            | Expr::Index { .. }
            | Expr::List(_)
            | Expr::Repeat { .. }
            | Expr::Machine { .. }
            | Expr::Core(_)
            | Expr::InFrame(_) => {}
        }
    }

    /// One statement of a block, with the statements after it and the value
    /// the block ends with, which are the rest of the block.
    fn stmt(&mut self, stmt: StmtId, rest: &[StmtId], tail: Option<ExprId>, depth: u32) {
        let next = depth.saturating_add(1);
        match self.ctx.stmt(stmt) {
            Stmt::Let {
                pat, value, exits, ..
            } => {
                self.expr(value, next);
                if let Some(range) = exits {
                    let branches = self.branches(range);
                    if let Some((lower, upper)) = self.less(value) {
                        // The two sides of a binding with exits: the
                        // branches after `else`, and the rest of the block.
                        let after_else = branches
                            .iter()
                            .all(|branch| !self.calls_in(NodeId::Expr(branch.body)));
                        let after_binding =
                            rest.iter().all(|stmt| !self.calls_in(NodeId::Stmt(*stmt)))
                                && !tail.is_some_and(|tail| self.calls_in(NodeId::Expr(tail)));
                        self.note(lower, upper, after_else || after_binding);
                    }
                    self.walk_branches(&branches, next);
                }
                self.bind(pat);
            }
            Stmt::Def { name, value, .. } => {
                if let Some(value) = value {
                    self.expr(value, next);
                }
                self.bound.push(name.sym);
            }
            Stmt::Expr(expr) => self.expr(expr, next),
            // A name written here no longer reads what it read at the loop's
            // head (`lang.md` 2.7).
            Stmt::Write { target, value } => {
                self.expr(value, next);
                if let Expr::Name(name) = self.ctx.expr(target) {
                    self.bound.push(name.sym);
                }
            }
            Stmt::Error | Stmt::Extern { .. } => {}
        }
    }

    fn branches(&self, range: lus_syntax::ast::Range<Branch>) -> Vec<Branch> {
        self.ctx
            .ast()
            .map_or(Vec::new(), |ast| ast.branches(range).to_vec())
    }

    /// Each branch with the names its pattern binds in scope.
    fn walk_branches(&mut self, branches: &[Branch], depth: u32) {
        for branch in branches {
            let mark = self.bound.len();
            self.bind(branch.pat);
            self.expr(branch.body, depth);
            self.bound.truncate(mark);
        }
    }

    /// Puts in scope every name a pattern binds. A bare name may be a
    /// constructor, and counting it bound only keeps a test out.
    fn bind(&mut self, pat: PatId) {
        if let Some(ast) = self.ctx.ast() {
            self.bound
                .extend(ast.pattern_names(pat).iter().map(|name| name.sym));
        }
    }

    /// The two sides of `a < b`, the lower first, when the expression is
    /// one: `b > a` is the same test.
    fn less(&self, expr: ExprId) -> Option<(ExprId, ExprId)> {
        match self.ctx.expr(expr) {
            Expr::Binary {
                op: BinOp::Lt,
                lhs,
                rhs,
            } => Some((lhs, rhs)),
            Expr::Binary {
                op: BinOp::Gt,
                lhs,
                rhs,
            } => Some((rhs, lhs)),
            _ => None,
        }
    }

    /// Keeps a test when a side leaves and both of its sides can be written
    /// where the loop's head stands.
    fn note(&mut self, lower: ExprId, upper: ExprId, leaves: bool) {
        if leaves && self.writable(lower, 0) && self.writable(upper, 0) {
            self.found.push((lower, upper));
        }
    }

    /// A literal, a name no binding of the body made before here, or a path of
    /// one: what reads the same at the loop's head as where it is written.
    fn writable(&self, expr: ExprId, depth: u32) -> bool {
        if depth >= MAX_WALK {
            return false;
        }
        match self.ctx.expr(expr) {
            Expr::Number(_) => true,
            Expr::Name(name) => !self.bound.contains(&name.sym),
            Expr::Path { base, .. } => self.writable(base, depth.saturating_add(1)),
            _ => false,
        }
    }

    /// Whether a node holds a call of this loop or function. Inside a loop
    /// written in it, `self` names that loop, and only the name of this one
    /// calls it; a lambda or a function written in it calls neither
    /// (`lang.md` 2.14).
    fn calls_in(&self, node: NodeId) -> bool {
        let Some(ast) = self.ctx.ast() else {
            return false;
        };
        let mut todo = vec![(node, false)];
        let mut kids = Vec::new();
        while let Some((node, inner)) = todo.pop() {
            if let NodeId::Expr(expr) = node {
                match *ast.expr(expr) {
                    Expr::Lambda { .. } | Expr::Function(_) => continue,
                    Expr::Loop(_) => {
                        ast.children_into(node, &mut kids);
                        todo.extend(kids.drain(..).map(|one| (one, true)));
                        continue;
                    }
                    Expr::Call { head, .. }
                        if match *ast.expr(head) {
                            Expr::Name(name) => self.self_names.contains(&name.sym),
                            Expr::SelfFn => !inner,
                            _ => false,
                        } =>
                    {
                        return true;
                    }
                    _ => {}
                }
            }
            ast.children_into(node, &mut kids);
            todo.extend(kids.drain(..).map(|one| (one, inner)));
        }
        false
    }
}
