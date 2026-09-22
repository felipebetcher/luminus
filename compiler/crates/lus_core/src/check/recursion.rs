//! Recursion (`lang.md` 2.8): a recursive call passes a piece of a
//! parameter, a self name is never a value, and the name of a `loop` is
//! called in tail position only.
//!
//! The pass reads terms and evaluates nothing. [`check_globals`] takes one
//! cycle of forward declarations and [`check_term`] a term that no global
//! holds. Every `Fix` inside is a pass of its own, and the walk of the
//! definition around it still looks for the outer name in its body.
//!
//! What an error shows, by key: `call` is the call, `occurrence` the term
//! where the name stands instead of being called, `name` the self name, and
//! `argument` the argument that is not a piece. LUS5002 points at what runs
//! after a call that is not in tail position as a related place.

use super::{CheckCode, CheckError, Datum};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::Cx;
use crate::ids::{FixId, GlobalId, Ix, Lvl, Name, Origin, TermId};
use crate::term::{BranchData, FixKind, Term, Unfold};

/// How many ways of giving one parameter to each function of a cycle the pass
/// tries before it gives up. One function never comes near it; a long cycle of
/// functions of many parameters could, and the pass stops instead of running
/// for ever.
const MAX_CHOICES: u32 = 100_000;

/// Checks one cycle of definitions: every call inside the cycle is structural,
/// and no name of the cycle is used as a value. Every `Fix` in the bodies is
/// checked too, each as a pass of its own.
pub fn check_globals(cx: &Cx, cycle: &[GlobalId]) -> Result<Vec<CheckError>, CoreError> {
    let group = globals_group(cx, cycle)?;
    let mut errors = Vec::new();
    let fixes = check_group(cx, &group, true, &mut errors)?;
    for fix in fixes {
        check_fix(cx, fix, &mut errors)?;
    }
    Ok(errors)
}

/// Checks a term that no global holds: every `Fix` in it is a pass of its own.
/// A term has no self name, so nothing else is looked at here.
pub fn check_term(cx: &Cx, term: TermId) -> Result<Vec<CheckError>, CoreError> {
    let group = Group {
        globals: Vec::new(),
        kind: FixKind::Function,
        opaque: false,
        members: vec![Member {
            // No name of this member is ever read: it has none to be called by.
            name: Name(0),
            arity: 0,
            root: term,
            scope: 0,
            self_level: None,
            params: Vec::new(),
        }],
    };
    let mut errors = Vec::new();
    let fixes = check_group(cx, &group, true, &mut errors)?;
    for fix in fixes {
        check_fix(cx, fix, &mut errors)?;
    }
    Ok(errors)
}

// ---- the group being checked ------------------------------------------------

/// One function of the group: a global of the cycle, or the `Fix` itself.
struct Member {
    /// Its name, for an error.
    name: Name,
    /// How many arguments a full call of it carries.
    arity: u32,
    /// The term the walk starts at.
    root: TermId,
    /// How many binders are in scope there.
    scope: u32,
    /// The level of the self name, when the name is a variable and not a
    /// global.
    self_level: Option<Lvl>,
    /// The level of each parameter that may be the one that decreases, in
    /// order. Argument `i` of a call stands at `params[i]`.
    params: Vec<Lvl>,
}

/// What one run of the pass is about: a cycle of globals, or one `Fix`.
struct Group {
    /// The globals of the cycle, in the order of `members`. Empty for a `Fix`.
    globals: Vec<GlobalId>,
    /// Which statement made the `Fix`. A cycle of globals counts as a
    /// `Function`: its errors are LUS5001 (`lang.md` 2.8).
    kind: FixKind,
    /// True for an `unbounded` loop, which owes no structural recursion.
    opaque: bool,
    /// The functions of the group, in the order the caller gave them.
    members: Vec<Member>,
}

/// The group of one cycle of forward declarations. A global with no body
/// (an `extern`, an `axiom`, a declaration whose definition has not come) is
/// no member of it.
fn globals_group(cx: &Cx, cycle: &[GlobalId]) -> Result<Group, CoreError> {
    let mut globals = Vec::new();
    let mut members = Vec::new();
    for &id in cycle {
        let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
        let (name, ty) = (decl.name, decl.ty);
        let Some(body) = decl.body else {
            continue;
        };
        let arity = arity_of(cx, ty);
        let params = parameters(cx, body, arity)?;
        globals.push(id);
        members.push(Member {
            name,
            arity,
            root: body,
            scope: 0,
            self_level: None,
            params,
        });
    }
    Ok(Group {
        globals,
        kind: FixKind::Function,
        opaque: false,
        members,
    })
}

/// How many arguments a call of a global carries: the binders of the function
/// type it was declared with.
fn arity_of(cx: &Cx, ty: TermId) -> u32 {
    match cx.store().term(ty) {
        Some(Term::Pi(telescope, _)) => cx.store().telescope_len(telescope),
        _ => 0,
    }
}

/// The parameters of a global: the binders of the lambdas and local functions
/// its body opens with, up to the arity of its type. They are what a call of
/// it passes its arguments to.
fn parameters(cx: &Cx, body: TermId, arity: u32) -> Result<Vec<Lvl>, CoreError> {
    let mut levels: Vec<Lvl> = Vec::new();
    let mut term = body;
    let mut depth = 0u32;
    for _ in 0..MAX_DEPTH {
        if levels.len() as u64 >= u64::from(arity) {
            break;
        }
        // A `Fix` puts its own name in scope after its binders (`lang.md` 2.5),
        // and
        // that name is no parameter.
        let (binders, itself, inner) = match cx.store().term(term).ok_or(CoreError::BadId)? {
            Term::Lam(telescope, inner) => (cx.store().telescope_len(telescope), 0, inner),
            Term::Fix(id) => {
                let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                (cx.store().telescope_len(data.telescope), 1, data.body)
            }
            _ => break,
        };
        for step in 0..binders {
            levels.push(Lvl(depth.saturating_add(step)));
        }
        depth = depth.saturating_add(binders).saturating_add(itself);
        term = inner;
    }
    levels.truncate(arity as usize);
    Ok(levels)
}

/// The group of one `Fix`.
fn fix_group(cx: &Cx, id: FixId) -> Result<Group, CoreError> {
    let data = cx.store().fix_data(id).ok_or(CoreError::BadId)?;
    let arity = cx.store().telescope_len(data.telescope);
    let member = Member {
        name: data.name,
        arity,
        root: data.body,
        // The body stands under the binders and then the function itself.
        scope: arity.saturating_add(1),
        self_level: Some(Lvl(arity)),
        params: (0..arity).map(Lvl).collect(),
    };
    Ok(Group {
        globals: Vec::new(),
        kind: data.kind,
        opaque: data.unfold == Unfold::Opaque,
        members: vec![member],
    })
}

/// Checks one `Fix`. The `Fix`es inside it were gathered already by the walk
/// of the definition around it, so this one gathers nothing.
fn check_fix(cx: &Cx, id: FixId, errors: &mut Vec<CheckError>) -> Result<(), CoreError> {
    let group = fix_group(cx, id)?;
    let _ = check_group(cx, &group, false, errors)?;
    Ok(())
}

/// Walks the body of every member, then asks whether one parameter for each
/// makes every call structural. Gives the `Fix`es the walk met when it
/// gathers them.
fn check_group(
    cx: &Cx,
    group: &Group,
    gather: bool,
    errors: &mut Vec<CheckError>,
) -> Result<Vec<FixId>, CoreError> {
    let mut fixes = Vec::new();
    let mut calls = Vec::new();
    for at in 0..group.members.len() {
        let mut walk = Walk::new(cx, group, at, true, gather, None)?;
        walk.run()?;
        errors.append(&mut walk.errors);
        fixes.append(&mut walk.fixes);
        calls.push(walk.calls);
    }
    // An `unbounded` loop is the one recursion the core takes on trust
    // (`lang.md` 2.14), so no parameter has to decrease in it.
    if !group.opaque
        && let Some(error) = structural(cx, group, &calls)?
    {
        errors.push(error);
    }
    Ok(fixes)
}

// ---- the choice of the parameter that decreases ------------------------------

/// One call of a name of the group.
#[derive(Clone)]
struct Call {
    /// Which member of the group is called.
    callee: usize,
    /// The call itself.
    term: TermId,
    /// Where it stands.
    origin: Origin,
    /// Each argument, and whether it is a piece of the parameter being tried.
    args: Vec<(TermId, bool)>,
}

/// Whether the argument at `position` is a piece.
fn passes(call: &Call, position: usize) -> bool {
    call.args.get(position).is_some_and(|&(_, piece)| piece)
}

/// The error when no parameter of the group works, and nothing when one does.
/// `found` holds the calls of each member as the first walk met them, which is
/// what says whether the group recurses at all.
fn structural(
    cx: &Cx,
    group: &Group,
    found: &[Vec<Call>],
) -> Result<Option<CheckError>, CoreError> {
    if found.iter().all(|calls| calls.is_empty()) {
        return Ok(None);
    }
    if group.members.len() as u64 >= u64::from(MAX_DEPTH) {
        return Err(CoreError::TooDeep);
    }
    // For each member, the calls it makes under each parameter it could
    // recurse on. A member with no parameter has one choice that never passes.
    let mut tables: Vec<Vec<Vec<Call>>> = Vec::new();
    for (at, member) in group.members.iter().enumerate() {
        let mut under = Vec::new();
        if member.params.is_empty() {
            under.push(found.get(at).cloned().unwrap_or_default());
        }
        for &level in &member.params {
            let mut walk = Walk::new(cx, group, at, false, false, Some(level))?;
            walk.run()?;
            under.push(walk.calls);
        }
        tables.push(under);
    }
    let mut choice = Vec::new();
    let mut budget = MAX_CHOICES;
    if search(&tables, &mut choice, 0, &mut budget) {
        return Ok(None);
    }
    // The last choice the order would have tried: the last parameter of every
    // member (`lang.md` 2.8).
    let last: Vec<usize> = tables
        .iter()
        .map(|under| under.len().saturating_sub(1))
        .collect();
    Ok(first_failure(group, &tables, &last))
}

/// True when a parameter for each member from `at` on makes every call pass.
/// The choices are tried in order, the parameters of the first member first,
/// and a choice is dropped as soon as two members that have one disagree.
fn search(tables: &[Vec<Vec<Call>>], choice: &mut Vec<usize>, at: usize, budget: &mut u32) -> bool {
    let Some(under) = tables.get(at) else {
        return true;
    };
    for taken in 0..under.len() {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        choice.truncate(at);
        choice.push(taken);
        if fits(tables, choice, at) && search(tables, choice, at.saturating_add(1), budget) {
            return true;
        }
    }
    choice.truncate(at);
    false
}

/// Every call between the members chosen so far passes, `at` being the one
/// just chosen.
fn fits(tables: &[Vec<Vec<Call>>], choice: &[usize], at: usize) -> bool {
    let taken = |member: usize| choice.get(member).copied();
    for (from, under) in tables.iter().enumerate().take(at.saturating_add(1)) {
        let Some(at_from) = taken(from) else {
            return false;
        };
        let Some(calls) = under.get(at_from) else {
            return false;
        };
        for call in calls {
            let Some(at_callee) = taken(call.callee) else {
                // The callee is not chosen yet: its calls are looked at when
                // it is.
                continue;
            };
            if !passes(call, at_callee) {
                return false;
            }
        }
    }
    true
}

/// The first call that fails under `choice`, as LUS5001. Nothing when that
/// choice happens to work, which only the budget of `search` leaves open.
fn first_failure(group: &Group, tables: &[Vec<Vec<Call>>], choice: &[usize]) -> Option<CheckError> {
    for (from, under) in tables.iter().enumerate() {
        let calls = choice.get(from).and_then(|&taken| under.get(taken))?;
        for call in calls {
            let position = choice.get(call.callee).copied().unwrap_or(0);
            if passes(call, position) {
                continue;
            }
            let mut error = CheckError::new(call.origin, CheckCode::NotStructural)
                .with("call", Datum::Term(call.term));
            if let Some(member) = group.members.get(call.callee) {
                error = error.with("name", Datum::Name(member.name));
            }
            if let Some(&(argument, _)) = call.args.get(position) {
                error = error.with("argument", Datum::Term(argument));
            }
            return Some(error.note("add `decreases` to the function, or write a `loop`"));
        }
    }
    None
}

// ---- the walk ----------------------------------------------------------------

/// What a term is worth for the parameter being tried (`lang.md` 2.8).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rank {
    /// Neither the parameter nor a piece of it.
    Plain,
    /// The parameter itself, or a path on it.
    Same,
    /// A piece of it: what a pattern bound while taking the parameter or a
    /// piece of it apart, or such a piece applied.
    Piece,
}

/// Where a term stands in a `loop`: in tail position, or after the term whose
/// origin this carries.
#[derive(Clone, Copy)]
enum Tail {
    /// The value of the term is the value of the body.
    Yes,
    /// Something runs once the term is done: the term at this origin.
    No(Origin),
}

/// One walk over the body of one member.
struct Walk<'a> {
    cx: &'a Cx,
    group: &'a Group,
    /// Which member's body is walked.
    at: usize,
    /// The term to start at.
    root: TermId,
    /// How many binders are in scope there.
    scope: u32,
    /// The level of the self name inside the body, when it is a variable.
    self_level: Option<Lvl>,
    /// True in the pass that reports what it finds. The passes that try a
    /// parameter would say the same thing again.
    report: bool,
    /// True in the pass that gathers the `Fix`es of the definition.
    gather: bool,
    /// The parameter being tried, when one is.
    parameter: Option<Lvl>,
    /// The rank of every variable in scope, the outermost first.
    ranks: Vec<Rank>,
    /// What the walk found, in the order it found it.
    errors: Vec<CheckError>,
    calls: Vec<Call>,
    fixes: Vec<FixId>,
}

impl<'a> Walk<'a> {
    /// A walk over the body of member `at`.
    fn new(
        cx: &'a Cx,
        group: &'a Group,
        at: usize,
        report: bool,
        gather: bool,
        parameter: Option<Lvl>,
    ) -> Result<Walk<'a>, CoreError> {
        let member = group.members.get(at).ok_or(CoreError::BadId)?;
        Ok(Walk {
            cx,
            group,
            at,
            root: member.root,
            scope: member.scope,
            self_level: member.self_level,
            report,
            gather,
            parameter,
            ranks: Vec::new(),
            errors: Vec::new(),
            calls: Vec::new(),
            fixes: Vec::new(),
        })
    }

    /// Walks the whole body, which is the first tail position of a loop
    /// (`lang.md` 2.14).
    fn run(&mut self) -> Result<(), CoreError> {
        self.ranks.clear();
        for level in 0..self.scope {
            self.push_binder(Lvl(level));
        }
        self.term(self.root, Tail::Yes, 0)
    }

    // ---- the scope ---------------------------------------------------------

    /// How many binders are in scope.
    fn depth(&self) -> Lvl {
        Lvl(u32::try_from(self.ranks.len()).unwrap_or(u32::MAX))
    }

    /// Brings in a binder that is a parameter of the function when the pass
    /// is trying that one.
    fn push_binder(&mut self, level: Lvl) {
        let rank = if self.parameter == Some(level) {
            Rank::Same
        } else {
            Rank::Plain
        };
        self.ranks.push(rank);
    }

    /// Brings in a binder of a known rank: what a `Let` binds, or a field a
    /// branch binds.
    fn push(&mut self, rank: Rank) {
        self.ranks.push(rank);
    }

    /// The rank of a variable. One that points past the scope is a variable of
    /// the definition around this one, which is no piece of anything here.
    fn rank(&self, ix: Ix) -> Rank {
        let Some(level) = Lvl::of_index(self.depth(), ix) else {
            return Rank::Plain;
        };
        self.ranks
            .get(level.0 as usize)
            .copied()
            .unwrap_or(Rank::Plain)
    }

    // ---- what is a piece ---------------------------------------------------

    /// What a term is worth: the parameter, a piece of it, or neither.
    fn classify(&self, id: TermId, depth: u32) -> Result<Rank, CoreError> {
        if depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = depth.saturating_add(1);
        let rank = match self.cx.store().term(id).ok_or(CoreError::BadId)? {
            Term::Var(ix) => self.rank(ix),
            // A field of the parameter, or of a piece of it, is a piece.
            Term::Proj(base, _, _) => match self.classify(base, next)? {
                Rank::Plain => Rank::Plain,
                _ => Rank::Piece,
            },
            // A piece of function type applied is a piece (`lang.md` 2.8); the
            // parameter itself applied is not.
            Term::App(fun, _) => match self.classify(fun, next)? {
                Rank::Piece => Rank::Piece,
                _ => Rank::Plain,
            },
            _ => Rank::Plain,
        };
        Ok(rank)
    }

    // ---- the self name -----------------------------------------------------

    /// Which member a term is the name of, when it is one.
    fn callee(&self, id: TermId) -> Result<Option<usize>, CoreError> {
        let which = match self.cx.store().term(id).ok_or(CoreError::BadId)? {
            Term::Var(ix) => self.var_self(ix),
            Term::Global(global) => self.group.globals.iter().position(|&other| other == global),
            _ => None,
        };
        Ok(which)
    }

    /// The member a variable is the name of: the `Fix` whose body this is.
    fn var_self(&self, ix: Ix) -> Option<usize> {
        let level = Lvl::of_index(self.depth(), ix)?;
        if self.self_level == Some(level) {
            Some(self.at)
        } else {
            None
        }
    }

    /// The code an error of this group carries: LUS5002 for a loop, LUS5001
    /// for a function and a global (`lang.md` 2.8).
    fn code(&self) -> CheckCode {
        match self.group.kind {
            FixKind::Loop => CheckCode::NotInTailPosition,
            FixKind::Function => CheckCode::NotStructural,
        }
    }

    /// The note that says the name is no value here.
    fn not_a_value_note(&self) -> &'static str {
        match self.group.kind {
            FixKind::Loop => "the name of a loop is not a value inside it",
            FixKind::Function => "the name of a function is not a value inside it",
        }
    }

    /// The name of a member, for an error.
    fn name_of(&self, member: usize) -> Option<Name> {
        self.group.members.get(member).map(|one| one.name)
    }

    /// An occurrence of the self name that is not the head of a call.
    fn not_a_value(&mut self, origin: Origin, member: usize, id: TermId) {
        if !self.report {
            return;
        }
        let mut error = CheckError::new(origin, self.code()).with("occurrence", Datum::Term(id));
        if let Some(name) = self.name_of(member) {
            error = error.with("name", Datum::Name(name));
        }
        let note = self.not_a_value_note();
        self.errors.push(error.note(note));
    }

    /// A call of the self name that does not carry every argument, which
    /// leaves the name a value too.
    fn short_call(&mut self, origin: Origin, member: usize, id: TermId) {
        if !self.report {
            return;
        }
        let mut error = CheckError::new(origin, self.code()).with("call", Datum::Term(id));
        if let Some(name) = self.name_of(member) {
            error = error.with("name", Datum::Name(name));
        }
        let note = self.not_a_value_note();
        self.errors.push(error.note(note));
    }

    /// A call of a loop that is not in tail position, with what runs after it.
    fn late_call(&mut self, origin: Origin, member: usize, id: TermId, after: Origin) {
        if !self.report {
            return;
        }
        let mut error =
            CheckError::new(origin, CheckCode::NotInTailPosition).with("call", Datum::Term(id));
        if let Some(name) = self.name_of(member) {
            error = error.with("name", Datum::Name(name));
        }
        self.errors.push(error.at(after, "what runs after it"));
    }

    // ---- the terms ---------------------------------------------------------

    fn term(&mut self, id: TermId, tail: Tail, depth: u32) -> Result<(), CoreError> {
        if depth >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let term = self.cx.store().term(id).ok_or(CoreError::BadId)?;
        let origin = self.cx.store().origin(id).unwrap_or_default();
        let next = depth.saturating_add(1);
        // Every position but the tail positions listed in `lang.md` 2.14 has the term itself
        // running once what stands there is done.
        let after = Tail::No(origin);
        match term {
            Term::Var(ix) => {
                if let Some(member) = self.var_self(ix) {
                    self.not_a_value(origin, member, id);
                }
            }
            Term::Global(global) => {
                if let Some(member) = self.group.globals.iter().position(|&o| o == global) {
                    self.not_a_value(origin, member, id);
                }
            }
            Term::App(fun, args) => self.app(id, origin, fun, args, tail, next)?,
            Term::Let(let_id) => {
                let data = self.cx.store().let_data(let_id).ok_or(CoreError::BadId)?;
                self.term(data.ty, after, next)?;
                self.term(data.value, after, next)?;
                // A binding is transparent, so what the value is worth the
                // name is worth (`lang.md` 2.8).
                let rank = self.classify(data.value, next)?;
                self.push(rank);
                self.term(data.body, tail, next)?;
                self.ranks.pop();
            }
            Term::Match(match_id) => self.match_on(match_id, after, tail, next)?,
            Term::Lam(telescope, body) => {
                let mark = self.ranks.len();
                self.telescope(telescope, next)?;
                // The body of a lambda is never in tail position.
                self.term(body, after, next)?;
                self.ranks.truncate(mark);
            }
            Term::Pi(telescope, result) => {
                let mark = self.ranks.len();
                self.telescope(telescope, next)?;
                self.term(result, after, next)?;
                self.ranks.truncate(mark);
            }
            Term::TupleTy(telescope, _) => {
                let mark = self.ranks.len();
                self.telescope(telescope, next)?;
                self.ranks.truncate(mark);
            }
            Term::Fix(fix_id) => {
                if self.gather {
                    self.fixes.push(fix_id);
                }
                let data = self.cx.store().fix_data(fix_id).ok_or(CoreError::BadId)?;
                let mark = self.ranks.len();
                self.telescope(data.telescope, next)?;
                self.term(data.result, after, next)?;
                // The body stands under the binders and then the function.
                self.push(Rank::Plain);
                // The body of an inner function is never in tail position.
                self.term(data.body, after, next)?;
                self.ranks.truncate(mark);
            }
            Term::Tuple(ty, fields) => {
                self.term(ty, after, next)?;
                for field in self.cx.store().terms(fields).to_vec() {
                    self.term(field, after, next)?;
                }
            }
            Term::Proj(base, _, _) => self.term(base, after, next)?,
            // A decided hole holds a goal and no call, so there is no
            // recursion to find in it.
            Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(_)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Str(_)
            | Term::Decided(_) => {}
        }
        Ok(())
    }

    /// The types of a telescope, each under the binders before it. The binders
    /// stay in scope: the caller truncates.
    fn telescope(&mut self, id: crate::ids::TelescopeId, depth: u32) -> Result<(), CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(id)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for binder in binders {
            let origin = self.cx.store().origin(binder.ty).unwrap_or_default();
            self.term(binder.ty, Tail::No(origin), depth)?;
            let level = self.depth();
            self.push_binder(level);
        }
        Ok(())
    }

    /// A call. The head is the only place a self name may stand.
    fn app(
        &mut self,
        id: TermId,
        origin: Origin,
        fun: TermId,
        args: crate::term::Range<TermId>,
        tail: Tail,
        depth: u32,
    ) -> Result<(), CoreError> {
        let args = self.cx.store().terms(args).to_vec();
        match self.callee(fun)? {
            Some(member) => {
                let arity = self.group.members.get(member).map_or(0, |one| one.arity);
                if args.len() as u64 != u64::from(arity) {
                    self.short_call(origin, member, id);
                } else {
                    if self.group.kind == FixKind::Loop
                        && let Tail::No(after) = tail
                    {
                        self.late_call(origin, member, id, after);
                    }
                    let mut recorded = Vec::with_capacity(args.len());
                    for &arg in &args {
                        let rank = self.classify(arg, depth)?;
                        recorded.push((arg, rank == Rank::Piece));
                    }
                    self.calls.push(Call {
                        callee: member,
                        term: id,
                        origin,
                        args: recorded,
                    });
                }
            }
            None => self.term(fun, Tail::No(origin), depth)?,
        }
        // An argument is never in tail position, and a self name in one is an
        // occurrence that is no call.
        for arg in args {
            self.term(arg, Tail::No(origin), depth)?;
        }
        Ok(())
    }

    /// A `match`. Its branches are in tail position when it is.
    fn match_on(
        &mut self,
        id: crate::ids::MatchId,
        after: Tail,
        tail: Tail,
        depth: u32,
    ) -> Result<(), CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        self.term(data.scrutinee, after, depth)?;
        let mark = self.ranks.len();
        // The motive stands under one binder: the scrutinee.
        self.push(Rank::Plain);
        self.term(data.motive, after, depth)?;
        self.ranks.truncate(mark);
        // Taking the parameter, or a piece of it, apart gives pieces
        // (`lang.md` 2.6 and 2.8).
        let field = match self.classify(data.scrutinee, depth)? {
            Rank::Plain => Rank::Plain,
            _ => Rank::Piece,
        };
        for branch in self.cx.store().branches(data.branches).to_vec() {
            let fields = self.branch_fields(&branch)?;
            for _ in 0..fields {
                self.push(field);
            }
            self.term(branch.body, tail, depth)?;
            self.ranks.truncate(mark);
        }
        // The catch-all binds nothing: the elaborator wrote its name as a
        // `Let` of the scrutinee inside the body (`lang.md` 2.6).
        if let Some(default) = data.default {
            self.term(default, tail, depth)?;
        }
        Ok(())
    }

    /// How many binders a branch brings in: the fields of its constructor, or
    /// for a tuple the names it carries, one for each field (`lang.md` 2.13).
    fn branch_fields(&self, branch: &BranchData) -> Result<u32, CoreError> {
        match branch.ctor {
            Some(ctor) => {
                let decl = self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                Ok(self.cx.store().telescope_len(decl.fields))
            }
            None => {
                Ok(u32::try_from(self.cx.store().names(branch.names).len()).unwrap_or(u32::MAX))
            }
        }
    }
}
