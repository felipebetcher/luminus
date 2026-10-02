//! The measure the checker finds for a recursion that is not structural
//! (`lang.md` 2.14, step 2 of "How it ends").
//!
//! The checker tries a fixed list, in order, and takes the first candidate
//! that goes down at every self call: `sub(nat(b), nat(a))` for each test
//! `a < b` in the body with a side that leaves, `nat(x)` for each `u64` state
//! or parameter, `x` for each `Nat` one and `length(x)` for each `List` one.
//!
//! **One elaboration.** The `loop` or the `function` is elaborated with an
//! unknown `?m` in place of the measure: a `Nat` of the state. Its fuel is
//! `Acc` over `?m` at the state, and every call owes `Lt(?m(new), ?m(old))`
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
use lus_core::error::CoreError;
use lus_core::ids::{CtorId, GlobalId, MetaId, Origin, TermId, TypeConId};
use lus_core::term::Term;
use lus_core::value::Value;
use lus_syntax::ast::{BinOp, Branch, Expr, ExprId, Pat, PatId, Stmt, StmtId};
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, Position};
use crate::error::{Elab, ElabError, RuledOut};
use crate::expr::check;
use crate::holes::{FoundHole, is_nat, unsigned};
use crate::items::ItemRef;
use crate::measure::{self, Built};

/// How deep the walk over the body goes. The parser stops far below this, so
/// no source reaches it; a body deeper than that gives no test from there on.
const MAX_WALK: u32 = 512;

/// One candidate measure: how a reader would write it, the term it is in the
/// scope of the loop's head, and the value the unknown of the measure takes
/// for it.
#[derive(Clone)]
pub struct Candidate {
    /// The measure as a reader would write it in `wf_nat(n = ...)`.
    pub text: String,
    /// The measure, under the binders of the loop's head.
    pub term: TermId,
    /// The solution of the unknown that stands for the measure.
    solution: Value,
}

/// The search for the measure of one recursion.
#[derive(Clone)]
pub struct Search {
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
    pub candidates: Vec<Candidate>,
    /// The hole site of each decrease a call of the loop owes, in the order
    /// the calls were met.
    pub sites: Vec<usize>,
}

/// What the search reads from the loop: the name a call uses, the state in
/// declaration order, and the body.
pub struct Head {
    /// The name the body calls itself by, when it has one.
    pub self_name: Option<Symbol>,
    /// The state variables, or the parameters of a `function`, in order.
    pub states: Vec<Symbol>,
    /// The body.
    pub body: ExprId,
}

/// The measure of a recursion the checker makes a fuel for, made where the
/// state is in scope: an unknown `Nat` of the scope, its fuel, and the search
/// that will find it, registered on the context. `written` is the `loop` or
/// the `function`. The number is the place of the search, which the calls
/// give their decrease holes to.
pub fn begin(ctx: &mut Ctx, written: ExprId, head: &Head, origin: Origin) -> Elab<(Built, u32)> {
    let loc = ctx.expr_loc(written);
    let at_hole = ctx.origin_of_expr(written);
    let is_loop = matches!(ctx.expr(written), Expr::Loop(_));
    let params = head
        .states
        .iter()
        .map(|sym| ctx.text(*sym).to_string())
        .collect();
    let nat = measure::nat_value(ctx, loc)?;
    // A measure is erased (`lang.md` 2.14), and so is everything it is made
    // of.
    let was = ctx.set_position(Position::Erased);
    let made: Elab<(Built, MetaId, Vec<Candidate>)> = (|ctx: &mut Ctx| {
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

/// Runs every search of the definition, in the order their recursions were
/// met, and leaves each unknown solved with the first candidate that goes
/// down at every call (`lang.md` 2.14). The first with none is LUS5005.
pub fn run(ctx: &mut Ctx) -> Elab<()> {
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
fn stand_ins(ctx: &mut Ctx, searches: &[Search], at: usize) -> Elab<Vec<MetaId>> {
    let mut given = Vec::new();
    for (other, search) in searches.iter().enumerate() {
        if other == at || ctx.cx().metas().is_solved(search.meta) {
            continue;
        }
        let Some(first) = search.candidates.first() else {
            continue;
        };
        ctx.cx_mut()
            .metas_mut()
            .solve(search.meta, first.solution.clone())?;
        given.push(search.meta);
    }
    Ok(given)
}

/// Tries the candidates of one search in order and keeps the first under
/// which every decrease of its recursion holds. None is LUS5005.
fn choose(ctx: &mut Ctx, search: &Search) -> Elab<()> {
    let mut tried = Vec::new();
    for candidate in &search.candidates {
        ctx.cx_mut()
            .metas_mut()
            .solve(search.meta, candidate.solution.clone())?;
        let Some(hole) = ctx.attempt_sites(&search.sites)? else {
            return Ok(());
        };
        ctx.cx_mut().metas_mut().unsolve(search.meta)?;
        tried.push(ruled_out(ctx, candidate, &hole));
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

/// What LUS5005 says about one candidate: the hole that failed with it.
fn ruled_out(ctx: &Ctx, candidate: &Candidate, hole: &FoundHole) -> RuledOut {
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
/// elaborated in the scope of its head. A candidate that is not a `Nat` there, or
/// that reads as one already taken, is left out.
pub fn candidates(ctx: &mut Ctx, head: &Head, meta: MetaId) -> Elab<Vec<Candidate>> {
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
    let mut made: Vec<Candidate> = Vec::new();
    for term in terms {
        if !is_a_nat(ctx, term)? {
            continue;
        }
        let names = ctx.names();
        let text = ctx.print(term, &names);
        if made.iter().any(|candidate| candidate.text == text) {
            continue;
        }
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

/// The kind of a state variable that gives a candidate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// A `u64`: its candidate is `nat(x)`.
    U64,
    /// A `Nat`: its candidate is `x`.
    Nat,
    /// A `List`: its candidate is `length(x)`.
    List,
}

/// The state variables that give a candidate, in declaration order, each with
/// its kind and its candidate.
fn states(ctx: &mut Ctx, head: &Head) -> Elab<Vec<(Kind, TermId)>> {
    let builtins = *ctx.cx().signature().builtins();
    let list = prelude_type(ctx, "List");
    let length = prelude_global(ctx, "length");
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
            if let Some(nat) = builtins.nat_of_u64 {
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
        if let Value::TypeCon(id, args) = ctx.force(&local.ty)?
            && id == list
            && let [item] = &args[..]
        {
            let item = ctx.quote(item)?;
            found.push((Kind::List, call(ctx, length, &[item, var])));
        }
    }
    Ok(found)
}

/// `sub(nat(b), nat(a))` for a test `a < b`, with `a` and `b` elaborated as
/// values of one unsigned type where the loop's head stands: the type of the
/// side that is no literal, as the operator takes it (`lang.md` 2.12). Two
/// sides of any other type give no candidate.
fn width(ctx: &mut Ctx, lower: ExprId, upper: ExprId) -> Option<TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let nat = builtins.nat_of_u64?;
    let sub = builtins.sub?;
    let literal =
        |ctx: &Ctx, expr: ExprId| matches!(ctx.expr(expr), Expr::Number(_) | Expr::Negative(_));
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

/// `nat(x)`, with what `nat` takes before the integer.
fn number(ctx: &mut Ctx, nat: GlobalId, keys: &[CtorId], x: TermId) -> TermId {
    let mut args: Vec<TermId> = keys
        .iter()
        .map(|ctor| ctx.add(Term::Ctor(*ctor), Origin::CHECKER))
        .collect();
    args.push(x);
    call(ctx, nat, &args)
}

/// A global applied to its arguments.
fn call(ctx: &mut Ctx, global: GlobalId, args: &[TermId]) -> TermId {
    let origin = Origin::CHECKER;
    let head = ctx.add(Term::Global(global), origin);
    let range = ctx.cx_mut().store_mut().add_terms(args);
    ctx.add(Term::App(head, range), origin)
}

/// Whether a candidate is a `Nat` in the scope it was built in, which is what
/// a measure has to be (`lang.md` 2.14). One the core cannot type is none.
fn is_a_nat(ctx: &mut Ctx, term: TermId) -> Elab<bool> {
    let builtins = *ctx.cx().signature().builtins();
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    let Ok(ty) = type_of(cx, levels, &mut locals, term) else {
        return Ok(false);
    };
    Ok(is_nat(ctx.cx_mut(), &builtins, &ty)?)
}

/// An item of the prelude by its name. `List` and `length` are the prelude's
/// whatever the program calls its own names (`lang.md` 2.14).
fn prelude_item(ctx: &Ctx, name: &str) -> Option<ItemRef> {
    let session = ctx.session();
    let module = session
        .module_by_name("std.prelude")
        .or_else(|| session.module_by_name("prelude"))?;
    let index = session
        .items(module)
        .iter()
        .position(|item| ctx.text(item.name.sym) == name)?;
    Some(ItemRef {
        module,
        index: u32::try_from(index).ok()?,
    })
}

/// The type the prelude names so.
fn prelude_type(ctx: &Ctx, name: &str) -> Option<TypeConId> {
    ctx.type_of_item(prelude_item(ctx, name)?)
}

/// The global the prelude names so.
fn prelude_global(ctx: &Ctx, name: &str) -> Option<GlobalId> {
    ctx.global_of_item(prelude_item(ctx, name)?)
}

// ---- the tests of the body ---------------------------------------------------

/// Every test `a < b` of the body with a side that leaves and both sides
/// writable at the loop's head, in the order of the body, as the two
/// expressions `a` and `b`.
pub fn tests(ctx: &Ctx, head: &Head) -> Vec<(ExprId, ExprId)> {
    let mut walk = Walk {
        ctx,
        self_name: head.self_name,
        bound: Vec::new(),
        found: Vec::new(),
    };
    walk.expr(head.body, 0);
    walk.found
}

/// The walk over a body that finds its tests.
struct Walk<'c, 's> {
    ctx: &'c Ctx<'s>,
    /// The name of the loop, whose calls are the back edges.
    self_name: Option<Symbol>,
    /// The names the body bound so far, where the walk stands.
    bound: Vec<Symbol>,
    /// The tests found so far.
    found: Vec<(ExprId, ExprId)>,
}

impl Walk<'_, '_> {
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
                        .any(|branch| !self.calls_in_expr(branch.body, 0));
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
            // The forms of classes, lends, keys and arrays hold no test the
            // search reads.
            | Expr::SelfFn
            | Expr::SelfType
            | Expr::Ctor(_)
            | Expr::Marked { .. }
            | Expr::Ref(_)
            | Expr::Mut { .. }
            | Expr::Const(_)
            | Expr::RefType(_)
            | Expr::MutType { .. }
            | Expr::ConstType(_)
            | Expr::Deref(_)
            | Expr::AddressOf(_)
            | Expr::Negative(_)
            | Expr::Given
            | Expr::Index { .. }
            | Expr::List(_)
            | Expr::Repeat { .. } => {}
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
                            .all(|branch| !self.calls_in_expr(branch.body, 0));
                        let after_binding = rest.iter().all(|stmt| !self.calls_in_stmt(*stmt, 0))
                            && !tail.is_some_and(|tail| self.calls_in_expr(tail, 0));
                        self.note(lower, upper, after_else || after_binding);
                    }
                    self.walk_branches(&branches, next);
                }
                self.bind(pat, 0);
            }
            Stmt::Def { name, value, .. } => {
                if let Some(value) = value {
                    self.expr(value, next);
                }
                self.bound.push(name.sym);
            }
            Stmt::Expr(expr) => self.expr(expr, next),
            Stmt::Write { value, .. } => self.expr(value, next),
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
            self.bind(branch.pat, 0);
            self.expr(branch.body, depth);
            self.bound.truncate(mark);
        }
    }

    /// Puts in scope every name a pattern binds. A bare name may be a
    /// constructor, and counting it bound only keeps a test out.
    fn bind(&mut self, pat: PatId, depth: u32) {
        if depth >= MAX_WALK {
            return;
        }
        let next = depth.saturating_add(1);
        match self.ctx.pat(pat) {
            Pat::Name(name) => self.bound.push(name.sym),
            Pat::As { pat, name } => {
                self.bound.push(name.sym);
                self.bind(pat, next);
            }
            Pat::Ctor { fields, .. } | Pat::Tuple(fields) => {
                let fields = self
                    .ctx
                    .ast()
                    .map_or(Vec::new(), |ast| ast.field_pats(fields).to_vec());
                for field in fields {
                    self.bind(field.pat, next);
                }
            }
            Pat::Error | Pat::Wildcard => {}
        }
    }

    /// The two sides of `a < b`, when the expression is one.
    fn less(&self, expr: ExprId) -> Option<(ExprId, ExprId)> {
        match self.ctx.expr(expr) {
            Expr::Binary {
                op: BinOp::Lt,
                lhs,
                rhs,
            } => Some((lhs, rhs)),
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

    /// Whether an expression holds a call of the loop's name anywhere. A body
    /// deeper than the walk goes counts as one, which only keeps a test out.
    fn calls_in_expr(&self, expr: ExprId, depth: u32) -> bool {
        if depth >= MAX_WALK {
            return true;
        }
        let next = depth.saturating_add(1);
        let ctx = self.ctx;
        match ctx.expr(expr) {
            Expr::Call { head, args } => {
                // A `self` of a function or a loop inside counts too, which
                // only keeps a test out.
                if matches!(ctx.expr(head), Expr::Name(name) if Some(name.sym) == self.self_name)
                    || matches!(ctx.expr(head), Expr::SelfFn)
                {
                    return true;
                }
                self.calls_in_expr(head, next)
                    || ctx
                        .args(args)
                        .iter()
                        .any(|arg| self.calls_in_expr(arg.value, next))
            }
            Expr::Tuple(elems) => ctx
                .args(elems)
                .iter()
                .any(|arg| self.calls_in_expr(arg.value, next)),
            Expr::Binary { lhs, rhs, .. } => {
                self.calls_in_expr(lhs, next) || self.calls_in_expr(rhs, next)
            }
            Expr::Path { base, .. } => self.calls_in_expr(base, next),
            Expr::Block { stmts, tail } => {
                ctx.stmt_list(stmts)
                    .iter()
                    .any(|stmt| self.calls_in_stmt(*stmt, next))
                    || tail.is_some_and(|tail| self.calls_in_expr(tail, next))
            }
            Expr::Lambda { body, .. } => self.calls_in_expr(body, next),
            Expr::Match {
                scrutinee,
                branches,
            } => {
                self.calls_in_expr(scrutinee, next)
                    || self
                        .branches(branches)
                        .iter()
                        .any(|branch| self.calls_in_expr(branch.body, next))
            }
            Expr::Loop(id) => {
                let Some(data) = ctx.ast().and_then(|ast| ast.loop_data(id)).copied() else {
                    return false;
                };
                let states = ctx
                    .ast()
                    .map_or(Vec::new(), |ast| ast.loop_states(data.states).to_vec());
                states
                    .iter()
                    .filter_map(|state| state.start)
                    .any(|start| self.calls_in_expr(start, next))
                    || self.calls_in_expr(data.body, next)
            }
            Expr::Function(id) => ctx
                .function(id)
                .and_then(|data| data.body)
                .is_some_and(|body| self.calls_in_expr(body, next)),
            Expr::Marked { inner, .. }
            | Expr::Ref(inner)
            | Expr::Const(inner)
            | Expr::RefType(inner)
            | Expr::ConstType(inner)
            | Expr::Deref(inner)
            | Expr::AddressOf(inner) => self.calls_in_expr(inner, next),
            Expr::Mut { inner, .. } | Expr::MutType { inner, .. } => {
                self.calls_in_expr(inner, next)
            }
            Expr::Index { base, index } => {
                self.calls_in_expr(base, next) || self.calls_in_expr(index, next)
            }
            Expr::List(elems) => ctx
                .ast()
                .map_or(Vec::new(), |ast| ast.expr_list(elems).to_vec())
                .iter()
                .any(|elem| self.calls_in_expr(*elem, next)),
            Expr::Repeat { value, count } => {
                self.calls_in_expr(value, next) || self.calls_in_expr(count, next)
            }
            Expr::TypeDef(_)
            | Expr::TupleType(_)
            | Expr::Error
            | Expr::Type
            | Expr::SelfFn
            | Expr::SelfType
            | Expr::Hole
            | Expr::Name(_)
            | Expr::Ctor(_)
            | Expr::Number(_)
            | Expr::Negative(_)
            | Expr::Given
            | Expr::Str(_) => false,
        }
    }

    fn calls_in_stmt(&self, stmt: StmtId, depth: u32) -> bool {
        let next = depth.saturating_add(1);
        match self.ctx.stmt(stmt) {
            Stmt::Let { value, exits, .. } => {
                self.calls_in_expr(value, next)
                    || exits.is_some_and(|range| {
                        self.branches(range)
                            .iter()
                            .any(|branch| self.calls_in_expr(branch.body, next))
                    })
            }
            Stmt::Def { value, .. } => value.is_some_and(|value| self.calls_in_expr(value, next)),
            Stmt::Expr(expr) => self.calls_in_expr(expr, next),
            Stmt::Write { target, value } => {
                self.calls_in_expr(target, next) || self.calls_in_expr(value, next)
            }
            Stmt::Error | Stmt::Extern { .. } => false,
        }
    }
}
