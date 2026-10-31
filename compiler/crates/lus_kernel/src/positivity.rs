//! Positivity (`lang.md` 2.4): a type former occurs in the fields of its
//! constructors only strictly positively, and each parameter the table of
//! positive parameters marks is passed only in positive positions. A
//! parameter the table does not mark is never used as if it were.
//!
//! The walk reads a field's type as a term while its shape shows at the head
//! (a variable, a type former applied, a function type, a tuple type), and
//! evaluates it only at a head that has to be unfolded, a definition such as
//! `Not`. The types of the cycle of the former are checked together: each of
//! them is a "self" in the fields of every other.

use lus_core::store::Terms;
use std::collections::{BTreeMap, BTreeSet};

use lus_core::check::CheckInfo;
use lus_core::ids::{CtorId, GlobalId, Ix, Lvl, Origin, TermId, TypeConId};
use lus_core::library::Known;
use lus_core::signature::Signature;
use lus_core::term::{Binder, Term};

use crate::ending::{Edge, FormerTerm, Place, branch_fields, former_terms, parts, parts_into};
use crate::eval::{Depth, binders, eval, open, whnf};
use crate::fx::FxSet;
use crate::level::strong_components;
use crate::value::Few;
use crate::value::{Closure, Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal, Why};

/// Checks the type former `id` and its entry in the table of positive
/// parameters, refusing with `Why::Positivity` at the field that breaks the
/// rule: a field in which a type of the cycle of `id` is not strictly
/// positive, or in which a parameter the table marks positive is not.
///
/// # Cost
///
/// One [`cycle_of`] for `id`, which reads every term that the fields of `id`
/// mention and the bodies of the globals they mention, each term once, and
/// numbers them in a graph for [`crate::level::strong_components`]. Then, for each
/// field of each constructor, one [`Walker`] for the cycle and one for each
/// parameter the table marks positive, so a field costs `1 + marked` walks. Each
/// walk builds an environment of the parameters and the fields before the field
/// (so a constructor of `f` fields builds `O(f^2)` variables in all), reads the
/// field's type as a term and evaluates only at a head that must unfold, with
/// [`crate::eval::whnf`]. [`Walker::occurs`] reads every part of a type again at
/// each [`Walker::positive`] step: it asks whether anything occurs in the type
/// before it takes it apart, so a type nested `d` deep is read `O(d)` times. The
/// walker's table of which globals reach the cycle is new for each walk, so a
/// global's body is walked again for each field and target.
///
/// # Mirrors
///
/// [`lus_core::check::positivity::check`], strict positivity of `lang.md` 2.4.
///
/// # Called by
///
/// [`crate::check_rest`], [`crate::check_former`].
pub fn check_positivity<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    id: TypeConId,
) -> Result<(), Refusal> {
    let (store, signature) = (kernel.store, kernel.signature);
    let malformed = kernel.refuse(Origin::CHECKER, Why::Malformed);
    let decl = signature.type_con(id).ok_or(malformed)?;
    let selves = cycle_of(store, signature, id).ok_or(malformed)?;
    let params = store.telescope_len(decl.params);
    let marked: Vec<u32> = (0..params)
        .filter(|param| positive_param(kernel.info, id, *param))
        .collect();
    for ctor in &decl.ctors {
        let fields = signature.ctor(*ctor).ok_or(malformed)?.fields;
        let binders = store.telescope(fields).ok_or(malformed)?;
        for (field, binder) in binders.iter().enumerate() {
            let field = u32::try_from(field).unwrap_or(u32::MAX);
            let refused = kernel.refuse_at(binder.ty, Why::Positivity { ctor: *ctor, field });
            // The field's type stands under the parameters and the fields
            // before it, each a variable of its own.
            let bound = params.saturating_add(field);
            let mut targets = vec![Target::Selves(&selves)];
            targets.extend(marked.iter().map(|param| Target::Param(Lvl(*param))));
            for target in targets {
                let mut walker = Walker {
                    kernel: &mut *kernel,
                    target,
                    reach: BTreeMap::new(),
                    next: bound,
                    depth: Depth::default(),
                    skip_params: false,
                };
                let env = walker.fresh_env(bound);
                if !walker.positive(Item::Term(env, binder.ty))? {
                    return Err(refused);
                }
            }
        }
    }
    Ok(())
}

/// The entry of the table of positive parameters for parameter `param` of
/// `id`, false when the table has none.
fn positive_param(info: &CheckInfo, id: TypeConId, param: u32) -> bool {
    info.positive_params
        .get(id.index() as usize)
        .and_then(|row| row.get(param as usize))
        .copied()
        .unwrap_or(false)
}

// ---- the cycle of a type former ----------------------------------------------

/// A type former or a global, as a node of the graph of what mentions what.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Node {
    Type(TypeConId),
    Global(GlobalId),
}

/// The type formers and globals a term mentions, each once, in the order they
/// are met.
fn mentions<S: Terms>(
    store: &S,
    signature: &Signature,
    term: TermId,
    out: &mut Vec<Node>,
) -> Option<()> {
    let mut seen: FxSet<TermId> = FxSet::default();
    let mut stack = vec![term];
    let mut parts = Vec::new();
    while let Some(at) = stack.pop() {
        if !seen.insert(at) {
            continue;
        }
        let node = store.term(at)?;
        match node {
            Term::TypeCon(id) => out.push(Node::Type(id)),
            Term::Global(id) => out.push(Node::Global(id)),
            _ => {}
        }
        parts_into(store, signature, node, &mut parts)?;
        stack.extend(parts.iter().rev().map(|part| part.term));
    }
    Some(())
}

/// What a node mentions: the fields of the constructors of a type former, the
/// body of a global.
fn successors<S: Terms>(store: &S, signature: &Signature, node: Node) -> Option<Vec<Node>> {
    let mut out = Vec::new();
    match node {
        Node::Type(id) => {
            for found in former_terms(store, signature, id)? {
                match found {
                    FormerTerm::Term {
                        place: Place::Fields,
                        term,
                        default: false,
                        ..
                    } => mentions(store, signature, term, &mut out)?,
                    FormerTerm::NoTelescope(Place::Fields) | FormerTerm::NoCtor => return None,
                    _ => {}
                }
            }
        }
        Node::Global(id) => {
            if let Some(body) = signature.global(id)?.body {
                mentions(store, signature, body, &mut out)?;
            }
        }
    }
    Some(out)
}

/// The type formers of the cycle of `id`, `id` included: those whose fields
/// mention `id` and whose own are mentioned by the fields of `id`, directly
/// or through the bodies of globals. `lang.md` 2.4: every type of a cycle of
/// forward declarations is a self in the others.
fn cycle_of<S: Terms>(store: &S, signature: &Signature, id: TypeConId) -> Option<Vec<TypeConId>> {
    let mut number: BTreeMap<Node, u32> = BTreeMap::new();
    let mut nodes = vec![Node::Type(id)];
    let mut edges: Vec<Vec<u32>> = Vec::new();
    number.insert(Node::Type(id), 0);
    let mut at = 0usize;
    while let Some(node) = nodes.get(at).copied() {
        let mut out = Vec::new();
        for next in successors(store, signature, node)? {
            let known = number.get(&next).copied();
            let index = match known {
                Some(index) => index,
                None => {
                    let index = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
                    number.insert(next, index);
                    nodes.push(next);
                    index
                }
            };
            out.push(index);
        }
        edges.push(out);
        at += 1;
    }
    let component = strong_components(&edges);
    let mine = component.first().copied();
    let selves: BTreeSet<TypeConId> = nodes
        .iter()
        .zip(&component)
        .filter(|(_, theirs)| Some(**theirs) == mine)
        .filter_map(|(node, _)| match node {
            Node::Type(id) => Some(*id),
            Node::Global(_) => None,
        })
        .collect();
    Some(selves.into_iter().collect())
}

// ---- the walk ---------------------------------------------------------------

/// What the walk asks to be positive.
#[derive(Clone, Copy, Debug)]
enum Target<'s> {
    /// The type formers of the cycle being defined.
    Selves(&'s [TypeConId]),
    /// The variable of one parameter, for its entry in the table.
    Param(Lvl),
}

/// A type the walk reads: a term under an environment while its head shows,
/// or a value once it had to be evaluated.
#[derive(Clone, Debug)]
enum Item {
    Term(Env, TermId),
    Value(Value),
}

/// The walk of the rules of strict positivity over one field's type.
struct Walker<'k, 'a, S: Terms> {
    kernel: &'k mut Kernel<'a, S>,
    target: Target<'k>,
    /// Whether a global's body reaches a type of the cycle, by global.
    reach: BTreeMap<GlobalId, bool>,
    /// The level the next fresh variable gets.
    next: u32,
    depth: Depth,
    /// Whether the walk skips the parameters of a constructor: inside an
    /// argument of a declared former whose binder is not a `Type`, where
    /// they repeat the type the argument has (`lang.md` 2.4).
    skip_params: bool,
}

impl<S: Terms> Walker<'_, '_, S> {
    fn store(&self) -> &S {
        self.kernel.store
    }

    fn malformed(&self, term: TermId) -> Refusal {
        self.kernel.refuse_at(term, Why::Malformed)
    }

    /// A variable no other one is.
    fn fresh(&mut self) -> Value {
        let value = Value::new(ValueKind::Var(Lvl(self.next), Few::new()));
        self.next = self.next.saturating_add(1);
        value
    }

    /// The environment of `count` variables at the levels `0..count`.
    fn fresh_env(&self, count: u32) -> Env {
        (0..count).fold(Env::new(), |env, level| {
            env.push(Value::new(ValueKind::Var(Lvl(level), Few::new())))
        })
    }

    fn enter(&mut self, term: Option<TermId>) -> Result<(), Refusal> {
        if !self.depth.enter() {
            let origin = term
                .and_then(|term| self.store().origin(term))
                .unwrap_or(Origin::CHECKER);
            return Err(self.kernel.refuse(origin, Why::Limit));
        }
        Ok(())
    }

    fn leave(&mut self) {
        self.depth.leave();
    }

    // ---- occurrences ----------------------------------------------------

    fn occurs(&mut self, item: &Item) -> Result<bool, Refusal> {
        match item {
            Item::Term(env, term) => self.occurs_term(env, 0, *term),
            Item::Value(value) => self.occurs_value(value),
        }
    }

    /// True when what the walk asks about occurs in `term`, under `env` and
    /// `local` binders of the term's own. It reads the term as written, so a
    /// mention that evaluation would drop still counts.
    fn occurs_term(&mut self, env: &Env, local: u32, term: TermId) -> Result<bool, Refusal> {
        self.enter(Some(term))?;
        let found = self.occurs_term_inner(env, local, term);
        self.leave();
        found
    }

    fn occurs_term_inner(&mut self, env: &Env, local: u32, term: TermId) -> Result<bool, Refusal> {
        let node = self
            .store()
            .term(term)
            .ok_or_else(|| self.malformed(term))?;
        match node {
            Term::Var(ix) => match ix.0.checked_sub(local) {
                None => Ok(false),
                Some(outer) => match env.get(Ix(outer)).cloned() {
                    Some(value) => self.occurs_value(&value),
                    None => Ok(false),
                },
            },
            Term::TypeCon(id) => Ok(self.is_self(id)),
            Term::Global(id) => self.reaches(id),
            Term::App(head, args) if self.skip_params => {
                let store = self.kernel.store;
                let head_node = store.term(head).ok_or_else(|| self.malformed(head))?;
                let skip = match head_node {
                    Term::Ctor(ctor) => self.ctor_params(ctor)?,
                    _ => 0,
                };
                if skip == 0 && self.occurs_term(env, local, head)? {
                    return Ok(true);
                }
                for arg in store.terms(args).iter().skip(skip) {
                    if self.occurs_term(env, local, *arg)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Term::Match(id) => {
                // A `match` is read without its motive, which is a type
                // about the result and not a part of it.
                let data = self
                    .store()
                    .match_data(id)
                    .ok_or_else(|| self.malformed(term))?;
                if self.occurs_term(env, local, data.scrutinee)? {
                    return Ok(true);
                }
                // A `match` on an address reads the cell through its address
                // and its access (`lang.md` 2.6).
                if let Some(place) = data.place
                    && (self.occurs_term(env, local, place.at)?
                        || self.occurs_term(env, local, place.access)?)
                {
                    return Ok(true);
                }
                let store = self.kernel.store;
                for branch in store.branches(data.branches) {
                    let count = branch_fields(store, self.kernel.signature, branch)
                        .ok_or_else(|| self.malformed(term))?;
                    // The body stands after the hypotheses too, which are
                    // read as the motive is: not at all (`lang.md` 2.6).
                    let count = count.saturating_add(store.telescope_len(branch.hypotheses));
                    if self.occurs_term(env, local.saturating_add(count), branch.body)? {
                        return Ok(true);
                    }
                }
                match data.default {
                    Some(default) => self.occurs_term(env, local, default),
                    None => Ok(false),
                }
            }
            _ => {
                let parts = parts(self.kernel.store, self.kernel.signature, node)
                    .ok_or_else(|| self.malformed(term))?;
                for part in parts {
                    let found = if part.edge == Edge::Closed {
                        self.occurs_term(&Env::new(), part.under, part.term)?
                    } else {
                        self.occurs_term(env, local.saturating_add(part.under), part.term)?
                    };
                    if found {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }

    /// True when what the walk asks about occurs in a value.
    fn occurs_value(&mut self, value: &Value) -> Result<bool, Refusal> {
        self.enter(None)?;
        let found = self.occurs_value_inner(value);
        self.leave();
        found
    }

    fn occurs_value_inner(&mut self, value: &Value) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        match value.kind() {
            ValueKind::Var(level, spine) => {
                let is_target = matches!(self.target, Target::Param(param) if param == *level);
                Ok(is_target || self.occurs_spine(spine)?)
            }
            ValueKind::Global(id, spine) => Ok(self.reaches(*id)? || self.occurs_spine(spine)?),
            ValueKind::Sort(..)
            | ValueKind::Nat(_)
            | ValueKind::Integer(..)
            | ValueKind::Str(_)
            | ValueKind::Bytes(_)
            | ValueKind::FrozenStr(_)
            | ValueKind::ConstantAt(_)
            | ValueKind::FrozenConstant(_) => Ok(false),
            ValueKind::Pi(telescope, closure, _) | ValueKind::Lam(telescope, closure) => {
                let binders = binders(self.kernel, telescope, Origin::CHECKER)?;
                if self.occurs_telescope(&telescope.env, &binders)? {
                    return Ok(true);
                }
                match closure {
                    Closure::Term { env, term } => self.occurs_term(env, count(&binders), *term),
                    Closure::Value { .. } => {
                        let body = self.open_fresh(closure, binders.len())?;
                        self.occurs_value(&body)
                    }
                }
            }
            ValueKind::TupleTy(telescope, _) => {
                let binders = binders(self.kernel, telescope, Origin::CHECKER)?;
                self.occurs_telescope(&telescope.env, &binders)
            }
            ValueKind::Tuple(fields) => self.occurs_values(fields),
            ValueKind::TypeCon(id, args) => Ok(self.is_self(*id) || self.occurs_values(args)?),
            ValueKind::Ctor(id, args) => {
                let skip = if self.skip_params {
                    self.ctor_params(*id)?
                } else {
                    0
                };
                self.occurs_values(args.get(skip..).unwrap_or_default())
            }
            ValueKind::Fix(id, env, spine) => {
                let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
                let data = store.fix_data(*id).ok_or(malformed)?;
                let count = store.telescope_len(data.telescope);
                let binders = store.telescope(data.telescope).ok_or(malformed)?;
                Ok(self.occurs_telescope(env, binders)?
                    || self.occurs_term(env, count, data.result)?
                    || self.occurs_term(env, count.saturating_add(1), data.body)?
                    || self.occurs_spine(spine)?)
            }
            ValueKind::Decided(id, spine) => {
                let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
                let goal = store.decided(*id).ok_or(malformed)?.goal;
                Ok(self.occurs_term(&Env::new(), 0, goal)? || self.occurs_spine(spine)?)
            }
            ValueKind::Array(..)
            | ValueKind::Frame(_)
            | ValueKind::FieldAt(..)
            | ValueKind::ArmAt(..)
            | ValueKind::ValueAt(..)
            | ValueKind::FrozenValue(..) => self.occurs_values(&value.memory_parts()),
        }
    }

    fn occurs_values(&mut self, values: &[Value]) -> Result<bool, Refusal> {
        for value in values {
            if self.occurs_value(value)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The binders of a telescope, each type under the ones before it.
    fn occurs_telescope(&mut self, env: &Env, binders: &[Binder]) -> Result<bool, Refusal> {
        for (at, binder) in binders.iter().enumerate() {
            let local = u32::try_from(at).unwrap_or(u32::MAX);
            if self.occurs_term(env, local, binder.ty)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The eliminations of a spine; a stuck `match` is read in its branches,
    /// not in its motive.
    fn occurs_spine(&mut self, spine: &[Elim]) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        for elim in spine {
            let found = match elim {
                Elim::App(args) => self.occurs_values(args)?,
                Elim::Proj(_) => false,
                Elim::Match(id, env) => {
                    let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
                    let data = store.match_data(*id).ok_or(malformed)?;
                    let mut found = false;
                    for branch in store.branches(data.branches) {
                        let count =
                            branch_fields(store, self.kernel.signature, branch).ok_or(malformed)?;
                        let count = count.saturating_add(store.telescope_len(branch.hypotheses));
                        if self.occurs_term(env, count, branch.body)? {
                            found = true;
                            break;
                        }
                    }
                    if let (false, Some(default)) = (found, data.default) {
                        found = self.occurs_term(env, 0, default)?;
                    }
                    found
                }
            };
            if found {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// How many parameters of its type a constructor takes before its
    /// fields.
    fn ctor_params(&self, id: CtorId) -> Result<usize, Refusal> {
        let signature = self.kernel.signature;
        let owner = signature
            .ctor(id)
            .and_then(|decl| signature.type_con(decl.type_con))
            .ok_or_else(|| self.kernel.refuse(Origin::CHECKER, Why::Malformed))?;
        Ok(self.store().telescope_len(owner.params) as usize)
    }

    fn is_self(&self, id: TypeConId) -> bool {
        matches!(self.target, Target::Selves(selves) if selves.contains(&id))
    }

    /// True when the body of the global `id` mentions a type of the cycle,
    /// directly or through the bodies of the globals it mentions. A global's
    /// body is closed, so it never holds the variable of a parameter.
    fn reaches(&mut self, id: GlobalId) -> Result<bool, Refusal> {
        let Target::Selves(selves) = self.target else {
            return Ok(false);
        };
        if let Some(known) = self.reach.get(&id) {
            return Ok(*known);
        }
        let (store, signature) = (self.kernel.store, self.kernel.signature);
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        let mut visited: BTreeSet<GlobalId> = BTreeSet::new();
        let mut stack = vec![id];
        while let Some(at) = stack.pop() {
            if !visited.insert(at) || self.reach.get(&at) == Some(&false) {
                continue;
            }
            if self.reach.get(&at) == Some(&true) {
                self.reach.insert(id, true);
                return Ok(true);
            }
            let mut out = Vec::new();
            if let Some(body) = signature.global(at).ok_or(malformed)?.body {
                mentions(store, signature, body, &mut out).ok_or(malformed)?;
            }
            for node in out {
                match node {
                    Node::Type(found) if selves.contains(&found) => {
                        self.reach.insert(id, true);
                        return Ok(true);
                    }
                    Node::Type(_) => {}
                    Node::Global(next) => stack.push(next),
                }
            }
        }
        // Everything the walk visited reaches only what `id` reaches.
        for at in visited {
            self.reach.insert(at, false);
        }
        Ok(false)
    }

    // ---- the rules --------------------------------------------------------

    /// True when what the walk asks about is strictly positive in `item`
    /// (`lang.md` 2.4).
    fn positive(&mut self, item: Item) -> Result<bool, Refusal> {
        if !self.occurs(&item)? {
            return Ok(true);
        }
        let term = match &item {
            Item::Term(_, term) => Some(*term),
            Item::Value(_) => None,
        };
        self.enter(term)?;
        let answer = match item {
            Item::Term(env, term) => self.positive_term(env, term),
            Item::Value(value) => self.positive_value(value),
        };
        self.leave();
        answer
    }

    fn positive_term(&mut self, env: Env, term: TermId) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let node = store.term(term).ok_or_else(|| self.malformed(term))?;
        match node {
            Term::Var(ix) => {
                let value = env.get(ix).cloned().ok_or_else(|| self.malformed(term))?;
                self.positive_value(value)
            }
            Term::TypeCon(id) => self.former(id, Vec::new()),
            Term::Pi(binders, body, _) => {
                let binders = store
                    .telescope(binders)
                    .ok_or_else(|| self.malformed(term))?;
                let closure = Closure::Term {
                    env: env.clone(),
                    term: body,
                };
                self.function(&env, binders, &closure)
            }
            Term::TupleTy(binders, _) => {
                let binders = store
                    .telescope(binders)
                    .ok_or_else(|| self.malformed(term))?;
                self.tuple(&env, binders)
            }
            Term::Array(elem, len) => {
                self.array(Item::Term(env.clone(), elem), Item::Term(env, len))
            }
            Term::App(head, args) => {
                let items: Vec<Item> = store
                    .terms(args)
                    .iter()
                    .map(|arg| Item::Term(env.clone(), *arg))
                    .collect();
                match store.term(head).ok_or_else(|| self.malformed(head))? {
                    Term::TypeCon(id) => self.former(id, items),
                    Term::Global(id)
                        if signature.global(id).is_some_and(|decl| decl.body.is_none()) =>
                    {
                        self.declared(id, items)
                    }
                    Term::Var(ix) => {
                        let value = env.get(ix).cloned().ok_or_else(|| self.malformed(head))?;
                        match value.kind() {
                            ValueKind::Var(level, spine) if spine.is_empty() => {
                                self.head_variable(*level, items)
                            }
                            _ => self.evaluated(&env, term),
                        }
                    }
                    _ => self.evaluated(&env, term),
                }
            }
            _ => self.evaluated(&env, term),
        }
    }

    /// A type whose head has to be computed: evaluated, then read as a value.
    fn evaluated(&mut self, env: &Env, term: TermId) -> Result<bool, Refusal> {
        let value = eval(self.kernel, env, term)?;
        self.positive_value(value)
    }

    fn positive_value(&mut self, value: Value) -> Result<bool, Refusal> {
        let signature = self.kernel.signature;
        let unfolds = match value.kind() {
            ValueKind::Global(id, _) => signature
                .global(*id)
                .is_some_and(|decl| decl.body.is_some()),
            ValueKind::Fix(..) => true,
            _ => false,
        };
        let value = if unfolds {
            whnf(self.kernel, &value)?
        } else {
            value
        };
        if !self.occurs_value(&value)? {
            return Ok(true);
        }
        match value.kind() {
            ValueKind::TypeCon(id, args) => {
                let items = args.iter().cloned().map(Item::Value).collect();
                self.former(*id, items)
            }
            ValueKind::Pi(telescope, closure, _) => {
                let binders = binders(self.kernel, telescope, Origin::CHECKER)?;
                self.function(&telescope.env, &binders, closure)
            }
            ValueKind::TupleTy(telescope, _) => {
                let binders = binders(self.kernel, telescope, Origin::CHECKER)?;
                self.tuple(&telescope.env, &binders)
            }
            ValueKind::Array(elem, len) => {
                self.array(Item::Value(elem.clone()), Item::Value(len.clone()))
            }
            ValueKind::Var(level, spine) => match applied(spine) {
                Some(args) => self.head_variable(*level, args),
                None => Ok(false),
            },
            ValueKind::Global(id, spine)
                if signature
                    .global(*id)
                    .is_some_and(|decl| decl.body.is_none()) =>
            {
                match applied(spine) {
                    Some(args) => self.declared(*id, args),
                    None => Ok(false),
                }
            }
            // Anything else, a stuck `match` or an opaque definition among
            // them: the walk cannot see where the occurrence stands.
            _ => Ok(false),
        }
    }

    /// A variable applied: positive only when it is the parameter asked
    /// about and nothing of the target is in its arguments.
    fn head_variable(&mut self, level: Lvl, args: Vec<Item>) -> Result<bool, Refusal> {
        match self.target {
            Target::Param(param) if param == level => self.none_occur(&args),
            _ => Ok(false),
        }
    }

    /// A type former applied. A type of the cycle takes no occurrence in its
    /// arguments; another one takes a positive one in each parameter its
    /// table entry marks, and none in its other parameters and its indices.
    fn former(&mut self, id: TypeConId, args: Vec<Item>) -> Result<bool, Refusal> {
        if self.is_self(id) {
            return self.none_occur(&args);
        }
        let store = self.kernel.store;
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        let params =
            store.telescope_len(self.kernel.signature.type_con(id).ok_or(malformed)?.params);
        for (at, arg) in args.into_iter().enumerate() {
            let at = u32::try_from(at).unwrap_or(u32::MAX);
            let fine = if at < params && positive_param(self.kernel.info, id, at) {
                self.positive(arg)?
            } else {
                !self.occurs(&arg)?
            };
            if !fine {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A declared former applied, an `extern` or an `axiom` with no body: it
    /// is taken to be positive in its parameters of type `Type` (`lang.md`
    /// 2.4), and takes no occurrence in the others, where the parameters of
    /// a constructor are not read: typing fixes them from the arguments
    /// before.
    fn declared(&mut self, id: GlobalId, args: Vec<Item>) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        let ty = self.kernel.signature.global(id).ok_or(malformed)?.ty;
        let binders = match store.term(ty).ok_or(malformed)? {
            Term::Pi(binders, _, _) => store.telescope(binders).ok_or(malformed)?,
            _ => &[],
        };
        // The `Give` of a `Trade` and the type a judgment speaks of are read as
        // no value of the type (`lang.md` 2.4).
        let builtins = self.kernel.signature.builtins();
        let contrary = [
            Known::TradeTrade,
            Known::PreludeSplits,
            Known::PreludeObjective,
            Known::PreludeCapturable,
            Known::PreludeNoMask,
        ]
        .into_iter()
        .any(|known| builtins.global(known) == Some(id));
        for (at, arg) in args.into_iter().enumerate() {
            let of_type = binders
                .get(at)
                .is_some_and(|binder| matches!(store.term(binder.ty), Some(Term::Sort(..))));
            let positive = !(contrary && at == 0);
            let fine = if of_type && !positive {
                !self.occurs(&arg)?
            } else if of_type {
                self.positive(arg)?
            } else {
                let outer = std::mem::replace(&mut self.skip_params, true);
                let found = self.occurs(&arg);
                self.skip_params = outer;
                !found?
            };
            if !fine {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A function type: no occurrence to the left of an arrow, and a
    /// positive result. The result is read under one fresh variable for each
    /// binder, as a term when the closure is one and as a value when the
    /// closure holds its body already evaluated.
    fn function(&mut self, env: &Env, binders: &[Binder], body: &Closure) -> Result<bool, Refusal> {
        let mut env = env.clone();
        let mut args = Vec::with_capacity(binders.len());
        for binder in binders {
            if self.occurs_term(&env, 0, binder.ty)? {
                return Ok(false);
            }
            let fresh = self.fresh();
            env = env.push(fresh.clone());
            args.push(fresh);
        }
        let body = match body {
            Closure::Term { env, term } => Item::Term(env.extend(&args), *term),
            Closure::Value { .. } => Item::Value(open(self.kernel, body, &args, Origin::CHECKER)?),
        };
        self.positive(body)
    }

    /// A closure opened under `count` fresh variables.
    fn open_fresh(&mut self, closure: &Closure, count: usize) -> Result<Value, Refusal> {
        let args: Vec<Value> = (0..count).map(|_| self.fresh()).collect();
        open(self.kernel, closure, &args, Origin::CHECKER)
    }

    /// A tuple type: every field positive.
    fn tuple(&mut self, env: &Env, binders: &[Binder]) -> Result<bool, Refusal> {
        let mut env = env.clone();
        for binder in binders {
            if !self.positive(Item::Term(env.clone(), binder.ty))? {
                return Ok(false);
            }
            let fresh = self.fresh();
            env = env.push(fresh);
        }
        Ok(true)
    }

    /// `Array(T, n)`, a former of cells in a row: positive in `T`, and no
    /// occurrence in the count (`lang.md` 2.10).
    fn array(&mut self, elem: Item, len: Item) -> Result<bool, Refusal> {
        Ok(!self.occurs(&len)? && self.positive(elem)?)
    }

    fn none_occur(&mut self, items: &[Item]) -> Result<bool, Refusal> {
        for item in items {
            if self.occurs(item)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// How many binders a list holds, as a number of variables.
fn count(binders: &[Binder]) -> u32 {
    u32::try_from(binders.len()).unwrap_or(u32::MAX)
}

/// The arguments of a spine that is one call, or of an empty spine. Any other
/// spine is not a former applied.
fn applied(spine: &[Elim]) -> Option<Vec<Item>> {
    match spine {
        [] => Some(Vec::new()),
        [Elim::App(args)] => Some(args.iter().cloned().map(Item::Value).collect()),
        _ => None,
    }
}
