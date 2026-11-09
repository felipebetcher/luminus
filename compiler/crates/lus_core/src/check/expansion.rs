//! Instances that grow along a cycle of forward declarations (`lang.md`
//! 2.15, LUS6004).
//!
//! A definition is compiled once per value of its instance binders: its
//! keys, its `Type` binders and its binders of a family of types. Outside a
//! cycle of forward declarations a call goes to an earlier definition, so
//! the instances reached from `main` are finite. Inside one, this pass reads
//! every call of the cycle and gives each instance argument one of three
//! forms. The very instance binder of the caller is a copy, an edge from it.
//! An argument that mentions no instance binder is closed, and adds no edge.
//! Any other argument grows from each instance binder it mentions, a growing
//! edge from each. A growing edge whose target reaches its source again
//! through the edges is refused: each turn would ask for a new instance.
//!
//! Why that is enough: with no such edge, the components of the graph are
//! ordered by the growing edges. Inside a component values only move, and a
//! growing edge applies a fixed term to the finitely many values of earlier
//! components, so each binder takes finitely many values. The argument never
//! looks inside the term, so it holds for numbers as for types.
//!
//! The function the checker makes of a body whose measure it infers is the
//! definition itself: its first binders are the definition's, and a call of
//! its name is a call of the cycle. It is compiled once per instance of the
//! definition, as the body is, so such a call also passes each instance
//! binder on at its own place.
//!
//! A variable bound inside a body counts by what it holds: a `let` by its
//! value, and what a `match` binds by its scrutinee, of which it is a piece.
//! Any other binder, of a lambda, a local function or a function type, holds
//! nothing chosen at compile time: only a definition chooses (LUS2018), and
//! an argument stuck on such a binder is laid out at no value of it, or is
//! LUS2029 for a key.

use crate::components::components;
use crate::eval::{Cx, eval_at};
use crate::value::{Env, Value};
use lus_term::children::children;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{FixId, GlobalId, Lvl, Name, Origin, TermId};
use lus_term::term::{PiClass, Term};

use super::chosen::chosen;
use super::{CheckCode, CheckError, Datum};

/// LUS6004 at each call of the cycle `cycle` that gives an instance binder an
/// argument that grows from a binder it reaches again (`lang.md` 2.15).
///
/// # Cost
///
/// For each member, one evaluation of the type of each binder of its
/// declared type, to tell which are instance binders. Then one walk of each
/// body, which at each call of the cycle reads the instance arguments, and
/// for a variable bound inside the body the term it was bound to, each once
/// per argument. Then one pass of [`components`] over the binders and the
/// edges, and for each refused call a search back along the edges of its
/// component: linear in the edges for each.
///
/// # Mirrors
///
/// `lus_kernel::expansion::check_expansion` checks this again: no instance
/// binder grows back into itself along the calls of a cycle (`lang.md`
/// 2.15).
///
/// # Called by
///
/// [`super::recursion::check_globals`].
pub fn check_cycle(cx: &Cx<'_>, cycle: &[GlobalId]) -> Result<Vec<CheckError>, CoreError> {
    let mut graph = Graph {
        cx,
        cycle,
        nodes: Vec::new(),
        places: Vec::new(),
        edges: Vec::new(),
        moved: Vec::new(),
        scope: Vec::new(),
        made: None,
    };
    for &id in cycle {
        let places = graph.instance_binders(id)?;
        graph.places.push(places);
    }
    for (member, &id) in cycle.iter().enumerate() {
        let Some(body) = cx.signature().global(id).ok_or(CoreError::BadId)?.body() else {
            continue;
        };
        if !graph.compiled(member) {
            continue;
        }
        graph.scope.clear();
        graph.made = None;
        graph.top(member, body)?;
    }
    Ok(graph.refused())
}

/// What a variable of the scope of the walk is to the rule.
#[derive(Clone, Copy, Debug)]
enum Entry {
    /// Nothing chosen at compile time.
    Plain,
    /// The instance binder of that number.
    Binder(u32),
    /// The name of the function the checker made of the body of that member.
    Member(usize),
    /// A `let`, by its value, which stands under the entries before it.
    Let(TermId),
    /// A piece of a scrutinee, which stands under that many entries.
    Piece(TermId, usize),
}

/// One instance binder of the cycle.
#[derive(Clone, Copy, Debug)]
struct Node {
    member: usize,
    name: Name,
}

/// One edge: the argument of `to` at a call is `from` itself, or grows from
/// it.
#[derive(Clone, Copy, Debug)]
struct Edge {
    from: u32,
    to: u32,
    grows: bool,
    call: TermId,
}

/// The form of an instance argument.
enum Form {
    /// The very instance binder of the caller.
    Copy(u32),
    /// The instance binders it mentions, none when it is closed.
    Grows(Vec<u32>),
}

/// The graph of the instance binders of a cycle, and the walk that fills it.
struct Graph<'a, 'r> {
    cx: &'a Cx<'r>,
    cycle: &'a [GlobalId],
    nodes: Vec<Node>,
    /// For each member, for each binder of its declared type, its node when
    /// it is an instance binder. Empty for a member that is compiled nowhere.
    places: Vec<Vec<Option<u32>>>,
    edges: Vec<Edge>,
    /// The calls of the function the checker made that give an instance
    /// binder another value than its own, with that binder.
    moved: Vec<(u32, TermId)>,
    /// The variables in scope, the first bound first.
    scope: Vec<Entry>,
    /// The function the checker made of the body being walked, and how many
    /// binders of the definition it takes on.
    made: Option<(FixId, usize, usize)>,
}

impl<'r> Graph<'_, 'r> {
    /// Whether the member is compiled at all: a `ghost function`, a tracked
    /// function and a function the checker runs choose nothing (`lang.md`
    /// 2.15).
    fn compiled(&self, member: usize) -> bool {
        self.places
            .get(member)
            .is_some_and(|places| places.iter().any(Option::is_some))
    }

    /// The node of each binder of the declared type of `id` that is an
    /// instance binder, a new node for each.
    fn instance_binders(&mut self, id: GlobalId) -> Result<Vec<Option<u32>>, CoreError> {
        let cx = self.cx;
        let member = self.places.len();
        let ty = cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
        let Some(Term::Pi(telescope, _, PiClass::Computed)) = cx.store().term(ty) else {
            return Ok(Vec::new());
        };
        if cx.signature().runs_in_checker(id) {
            return Ok(Vec::new());
        }
        let binders = cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut env = Env::empty();
        let mut out = Vec::with_capacity(binders.len());
        for (at, binder) in binders.iter().enumerate() {
            let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
            let ty = eval_at(cx, &env, binder.ty, 0)?;
            out.push(match chosen(cx, binder, &ty, level, 0)? {
                Some(_) => {
                    let node = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
                    self.nodes.push(Node {
                        member,
                        name: binder.name,
                    });
                    Some(node)
                }
                None => None,
            });
            env = env.push(cx.region(), Value::var(level));
        }
        Ok(out)
    }

    /// The entry of the binder `at` of the definition `member`.
    fn binder(&self, member: usize, at: usize) -> Entry {
        match self.places.get(member).and_then(|places| places.get(at)) {
            Some(Some(node)) => Entry::Binder(*node),
            _ => Entry::Plain,
        }
    }

    /// The body of a member: the function it is, whose binders are the
    /// definition's, and inside it, when the checker inferred its measure,
    /// the function it made, given each instance binder of the definition at
    /// its place.
    fn top(&mut self, member: usize, body: TermId) -> Result<(), CoreError> {
        let store = self.cx.store();
        match store.term(body).ok_or(CoreError::BadId)? {
            Term::Lam(telescope, inner) => {
                let width = store.telescope_len(telescope) as usize;
                if let Some(Term::App(head, args)) = store.term(inner)
                    && let Some(Term::Fix(fix)) = store.term(head)
                {
                    // Each instance binder of the definition is given at its
                    // own place.
                    let args = store.terms(args);
                    let places = self.places.get(member).map_or(&[][..], Vec::as_slice);
                    let given = places.iter().enumerate().all(|(at, node)| {
                        node.is_none()
                            || (at < width
                                && matches!(args.get(at).and_then(|arg| store.term(*arg)),
                                    Some(Term::Var(ix)) if ix.0 as usize + at + 1 == width))
                    });
                    if given {
                        self.made = Some((fix, width, member));
                    }
                }
                self.under(member, body, 0)
            }
            Term::Fix(fix) => {
                let width = store.fix_data(fix).ok_or(CoreError::BadId)?.telescope;
                let width = store.telescope_len(width) as usize;
                self.made = Some((fix, width, member));
                self.walk(body, 0)
            }
            _ => self.walk(body, 0),
        }
    }

    /// The function a body is: its children, each with the binders of the
    /// definition it stands under.
    fn under(&mut self, member: usize, term: TermId, rec: u32) -> Result<(), CoreError> {
        let cx = self.cx;
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        let base = self.scope.len();
        for child in children(cx.store(), cx.signature(), node)?.iter() {
            self.scope.truncate(base);
            for at in 0..child.binders as usize {
                let entry = self.binder(member, at);
                self.scope.push(entry);
            }
            self.walk(child.term, rec)?;
        }
        self.scope.truncate(base);
        Ok(())
    }

    fn walk(&mut self, term: TermId, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let cx = self.cx;
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        if let Term::App(head, args) = node
            && let Some((callee, made)) = self.callee(head)?
        {
            self.call(callee, made, term, cx.store().terms(args))?;
        }
        let base = self.scope.len();
        let made = match (node, self.made) {
            (Term::Fix(fix), Some((made, width, owner))) if fix == made => Some((width, owner)),
            _ => None,
        };
        let fix_width = match node {
            Term::Fix(fix) => {
                let data = cx.store().fix_data(fix).ok_or(CoreError::BadId)?;
                cx.store().telescope_len(data.telescope) as usize
            }
            _ => 0,
        };
        for child in children(cx.store(), cx.signature(), node)?.iter() {
            self.scope.truncate(base);
            for at in 0..child.binders as usize {
                let entry = match node {
                    Term::Let(id) => {
                        Entry::Let(cx.store().let_data(id).ok_or(CoreError::BadId)?.value)
                    }
                    Term::Match(id) => Entry::Piece(
                        cx.store().match_data(id).ok_or(CoreError::BadId)?.scrutinee,
                        base,
                    ),
                    Term::Fix(_) => match made {
                        Some((_, owner)) if at == fix_width => Entry::Member(owner),
                        Some((width, owner)) if at < width => self.binder(owner, at),
                        _ => Entry::Plain,
                    },
                    _ => Entry::Plain,
                };
                self.scope.push(entry);
            }
            self.walk(child.term, rec.saturating_add(1))?;
        }
        self.scope.truncate(base);
        Ok(())
    }

    /// The entry a variable stands for, with where it stands in the scope.
    fn entry(&self, ix: u32, local: u32, len: usize) -> Option<(usize, Entry)> {
        let outer = ix.checked_sub(local)? as usize;
        let at = len.checked_sub(outer)?.checked_sub(1)?;
        Some((at, *self.scope.get(at)?))
    }

    /// The member a call of `head` calls, when it is one of the cycle: by its
    /// name, or by the name of the function the checker made of its body,
    /// which the second says.
    fn callee(&self, head: TermId) -> Result<Option<(usize, bool)>, CoreError> {
        Ok(match self.cx.store().term(head).ok_or(CoreError::BadId)? {
            Term::Global(id, _) => self
                .cycle
                .iter()
                .position(|member| *member == id)
                .map(|member| (member, false)),
            Term::Var(ix) => match self.entry(ix.0, 0, self.scope.len()) {
                Some((_, Entry::Member(member))) => Some((member, true)),
                _ => None,
            },
            _ => None,
        })
    }

    /// The edges of one call of the member `callee`. A call of the function
    /// the checker made of its body passes each instance binder on at its
    /// own place: that function is compiled once per instance of the
    /// definition, as the body is (`lang.md` 2.15).
    fn call(
        &mut self,
        callee: usize,
        made: bool,
        call: TermId,
        args: &[TermId],
    ) -> Result<(), CoreError> {
        let Some(places) = self.places.get(callee).cloned() else {
            return Ok(());
        };
        for (arg, place) in args.iter().zip(places) {
            let Some(to) = place else {
                continue;
            };
            let form = self.form(*arg)?;
            if made && !matches!(form, Form::Copy(from) if from == to) {
                self.moved.push((to, call));
                continue;
            }
            match form {
                Form::Copy(from) => self.edges.push(Edge {
                    from,
                    to,
                    grows: false,
                    call,
                }),
                Form::Grows(from) => self.edges.extend(from.into_iter().map(|from| Edge {
                    from,
                    to,
                    grows: true,
                    call,
                })),
            }
        }
        Ok(())
    }

    /// What an instance argument is, where the walk stands.
    fn form(&self, arg: TermId) -> Result<Form, CoreError> {
        let len = self.scope.len();
        if let Some(node) = self.copy_of(arg, len, 0)? {
            return Ok(Form::Copy(node));
        }
        let mut seen = vec![false; len];
        let mut out = Vec::new();
        self.mentions(arg, 0, len, &mut seen, &mut out, 0)?;
        out.sort_unstable();
        out.dedup();
        Ok(Form::Grows(out))
    }

    /// The instance binder `term` is, through `let`s and through the value
    /// form of a `constant`, standing under the first `len` entries of the
    /// scope: `constant n` of a key `n` is `n` (`lang.md` 2.15).
    fn copy_of(&self, term: TermId, len: usize, rec: u32) -> Result<Option<u32>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let ix = match self.cx.store().term(term) {
            Some(Term::Var(ix)) => ix,
            Some(Term::Const(_, value)) => return self.copy_of(value, len, rec.saturating_add(1)),
            _ => return Ok(None),
        };
        match self.entry(ix.0, 0, len) {
            Some((_, Entry::Binder(node))) => Ok(Some(node)),
            Some((at, Entry::Let(value))) => self.copy_of(value, at, rec.saturating_add(1)),
            _ => Ok(None),
        }
    }

    /// Every instance binder `term` mentions, under `local` binders of its
    /// own and the first `len` entries of the scope. `seen` marks the entries
    /// already read through, so a value shared by many is read once.
    fn mentions(
        &self,
        term: TermId,
        local: u32,
        len: usize,
        seen: &mut [bool],
        out: &mut Vec<u32>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let cx = self.cx;
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        let next = rec.saturating_add(1);
        if let Term::Var(ix) = node {
            let Some((at, entry)) = self.entry(ix.0, local, len) else {
                return Ok(());
            };
            match entry {
                Entry::Binder(node) => out.push(node),
                Entry::Let(value) if !seen.get(at).copied().unwrap_or(true) => {
                    if let Some(slot) = seen.get_mut(at) {
                        *slot = true;
                    }
                    self.mentions(value, 0, at, seen, out, next)?;
                }
                Entry::Piece(scrutinee, under) if !seen.get(at).copied().unwrap_or(true) => {
                    if let Some(slot) = seen.get_mut(at) {
                        *slot = true;
                    }
                    self.mentions(scrutinee, 0, under, seen, out, next)?;
                }
                _ => {}
            }
            return Ok(());
        }
        for child in children(cx.store(), cx.signature(), node)?.iter() {
            let local = local.saturating_add(child.binders);
            self.mentions(child.term, local, len, seen, out, next)?;
        }
        Ok(())
    }

    /// LUS6004 at each call with a growing edge inside a component, once per
    /// call, with the calls that bring the binder back.
    fn refused(&self) -> Vec<CheckError> {
        let count = self.nodes.len();
        let mut targets = vec![Vec::new(); count];
        for edge in &self.edges {
            if let Some(list) = targets.get_mut(edge.from as usize) {
                list.push(edge.to as usize);
            }
        }
        let mut component = vec![usize::MAX; count];
        for (number, members) in components(count, &targets).iter().enumerate() {
            for node in members {
                if let Some(slot) = component.get_mut(*node) {
                    *slot = number;
                }
            }
        }
        let mut errors: Vec<CheckError> = Vec::new();
        let mut calls: Vec<TermId> = Vec::new();
        for &(node, call) in &self.moved {
            if calls.contains(&call) {
                continue;
            }
            calls.push(call);
            let origin = self.cx.store().origin(call).unwrap_or(Origin::CHECKER);
            if let Some(node) = self.nodes.get(node as usize)
                && let Some(&callee) = self.cycle.get(node.member)
            {
                errors.push(
                    CheckError::new(origin, CheckCode::GrowsAlongACycle)
                        .with("binder", Datum::Name(node.name))
                        .with("callee", Datum::Global(callee))
                        .with("kept", Datum::Text("unchanged")),
                );
            }
        }
        for edge in &self.edges {
            let same = component.get(edge.from as usize) == component.get(edge.to as usize);
            if !edge.grows || !same || calls.contains(&edge.call) {
                continue;
            }
            calls.push(edge.call);
            errors.extend(self.error(edge, &targets));
        }
        errors
    }

    /// The error of a growing edge on a cycle: the call, the binder it
    /// gives, the binder it grows from, and the calls that give the first
    /// back to the second.
    fn error(&self, edge: &Edge, targets: &[Vec<usize>]) -> Option<CheckError> {
        let origin = |term: TermId| self.cx.store().origin(term).unwrap_or(Origin::CHECKER);
        let to = self.nodes.get(edge.to as usize)?;
        let from = self.nodes.get(edge.from as usize)?;
        let mut error = CheckError::new(origin(edge.call), CheckCode::GrowsAlongACycle)
            .with("binder", Datum::Name(to.name))
            .with("callee", Datum::Global(*self.cycle.get(to.member)?))
            .with("from", Datum::Name(from.name))
            .with("caller", Datum::Global(*self.cycle.get(from.member)?));
        for call in self.path_back(edge.to, edge.from, targets) {
            if call != edge.call {
                error = error.at(origin(call), "the calls of the cycle give it back here");
            }
        }
        Some(error)
    }

    /// The calls along a shortest path of edges from `start` to `goal`, read
    /// as values flow: an edge leads from the binder an argument is made of
    /// to the binder it is given.
    fn path_back(&self, start: u32, goal: u32, targets: &[Vec<usize>]) -> Vec<TermId> {
        let count = self.nodes.len();
        let mut came: Vec<Option<usize>> = vec![None; count];
        let mut queue = std::collections::VecDeque::from([start as usize]);
        while let Some(at) = queue.pop_front() {
            if at == goal as usize {
                break;
            }
            for &to in targets.get(at).map_or(&[][..], Vec::as_slice) {
                if to != start as usize && came.get(to).is_some_and(Option::is_none) {
                    if let Some(slot) = came.get_mut(to) {
                        *slot = Some(at);
                    }
                    queue.push_back(to);
                }
            }
        }
        let mut calls = Vec::new();
        let mut at = goal as usize;
        for _ in 0..count {
            let Some(Some(back)) = came.get(at).copied() else {
                break;
            };
            let call = self
                .edges
                .iter()
                .find(|edge| edge.from as usize == back && edge.to as usize == at);
            calls.extend(call.map(|edge| edge.call));
            at = back;
        }
        calls.reverse();
        calls
    }
}
