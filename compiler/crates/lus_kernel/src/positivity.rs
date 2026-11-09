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
//!
//! A `match` stuck on its scrutinee stands for one of its branches. A self
//! may stand in the branches when no self chooses the branch: none occurs in
//! the scrutinee, in the type of a variable or of a global it reads, in a
//! constructor in it, in the type of the `match` or in the hypotheses of the
//! branches, and the `match` is not on an address. Each branch is then held
//! to the same rules, and a `match` that one of its own branches reaches
//! again is refused. For the types of the variables the walk keeps the type
//! of each one it brings into scope. A call of a definition that calls
//! itself is read by the checker's table of the parameters it uses
//! positively, which [`check_polarity`] checks as a post-fixpoint.

use lus_term::store::Terms;
use std::collections::{BTreeMap, BTreeSet};

use lus_term::check::CheckInfo;
use lus_term::ids::{CtorId, GlobalId, Ix, Lvl, MatchId, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::Signature;
use lus_term::term::{Binder, Term};

use crate::ending::{Edge, FormerTerm, Place, branch_fields, former_terms, parts};
use crate::eval::{Depth, binders, eval, open, unfold_once};
use crate::fx::FxSet;
use crate::level::strong_components;
use crate::value::{Closure, Elim, Env, Value, ValueKind};
use crate::value::{Few, few};
use crate::{Kernel, Refusal, Why, tables};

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
/// global's body is walked again for each field and target. A stuck `match`
/// that holds an occurrence reads the type of every variable the walk has
/// brought into scope, then its scrutinee, its motive and the hypotheses of
/// its branches.
///
/// # Mirrors
///
/// `lus_core::check::positivity::check`, strict positivity of `lang.md` 2.4.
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
    let decl = signature.type_con(id).ok_or_else(|| malformed.clone())?;
    let selves = cycle_of(store, signature, id).ok_or_else(|| malformed.clone())?;
    let params = store.telescope_len(decl.own_params);
    let marked: Vec<u32> = (0..params)
        .filter(|param| positive_param(kernel.info, id, *param))
        .collect();
    let mut tables = Tables::default();
    // Whether a global reaches a type of the cycle does not hang on the
    // field asked about, so every field reads one table.
    let mut reach = BTreeMap::new();
    let mut reach_typed = BTreeMap::new();
    for ctor in &decl.ctors {
        let fields = signature
            .ctor(*ctor)
            .ok_or_else(|| malformed.clone())?
            .own_fields;
        let binders = store.telescope(fields).ok_or_else(|| malformed.clone())?;
        for (field, binder) in binders.iter().enumerate() {
            let field = u32::try_from(field).unwrap_or(u32::MAX);
            let refused = kernel.refuse_at(binder.ty, Why::Positivity { ctor: *ctor, field });
            // The field's type stands under the parameters and the fields
            // before it, each a variable of its own.
            let bound = params.saturating_add(field);
            let mut targets = vec![Target::Selves(&selves)];
            targets.extend(marked.iter().map(|param| Target::Param(Lvl(*param))));
            // The type of each variable in scope: the parameters, then the
            // fields before this one, each under the variables before it.
            let param_binders = store
                .telescope(decl.own_params)
                .ok_or_else(|| malformed.clone())?;
            let before = param_binders
                .iter()
                .chain(binders.iter().take(field as usize));
            let mut scope = BTreeMap::new();
            for (level, binder) in (0u32..).zip(before) {
                scope.insert(level, InScope::Typed(fresh_env(level), binder.ty));
            }
            for target in targets {
                let mut walker = Walker {
                    kernel: &mut *kernel,
                    target,
                    reach: std::mem::take(&mut reach),
                    reach_typed: std::mem::take(&mut reach_typed),
                    next: bound,
                    depth: Depth::default(),
                    skip_params: false,
                    scope: scope.clone(),
                    walking: Vec::new(),
                    opening: Vec::new(),
                    strict: None,
                    inside: Vec::new(),
                    tables: std::mem::take(&mut tables),
                };
                let env = fresh_env(bound);
                let answer = walker.positive(Item::Term(env, binder.ty));
                tables = std::mem::take(&mut walker.tables);
                reach = std::mem::take(&mut walker.reach);
                reach_typed = std::mem::take(&mut walker.reach_typed);
                if !answer? {
                    return Err(refused);
                }
            }
        }
    }
    Ok(())
}

/// The entry of the table of positive parameters for parameter `param` of
/// `id`, false when the table has none.
///
/// The table is the checker's, so the read is noted as one of the checker's
/// answers about the former.
fn positive_param(info: &CheckInfo, id: TypeConId, param: u32) -> bool {
    lus_term::read_set::note(|| lus_term::read_set::Read::TypeCon(id));
    info.positive_params
        .get(id.index() as usize)
        .and_then(|row| row.get(param as usize))
        .copied()
        .unwrap_or(false)
}

/// A definition the walk has opened: a global with a body, or a local
/// function, whatever values it was made with.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Opened {
    Global(GlobalId),
    Fix(lus_term::ids::FixId),
}

/// A definition that calls itself, which rule 9 reads at a call met in its
/// own body: a global, or a local function with the values it was made with
/// (`lang.md` 2.4).
#[derive(Clone, Debug)]
enum Callee {
    Global(GlobalId),
    Fix(lus_term::ids::FixId, Env),
}

impl Callee {
    /// The definition, as the walk keeps the ones it opened.
    fn opened(&self) -> Opened {
        match self {
            Callee::Global(id) => Opened::Global(*id),
            Callee::Fix(id, _) => Opened::Fix(*id),
        }
    }
}

/// The checker's table of the parameters the local function `id` uses
/// positively, one flag for each of its `arity` parameters, no where it says
/// nothing.
fn fix_polarity_entry(info: &CheckInfo, id: lus_term::ids::FixId, arity: usize) -> Vec<bool> {
    let given = info
        .fix_certificates
        .get(id.index() as usize)
        .map(|given| given.polarity.as_slice())
        .unwrap_or_default();
    (0..arity)
        .map(|place| given.get(place).copied().unwrap_or(false))
        .collect()
}

/// The checker's table of the parameters the global `id` uses positively,
/// one flag for each of its `arity` parameters, no where it says nothing.
///
/// The table is the checker's, so the read is noted as one of the checker's
/// answers about the global.
fn polarity_entry(info: &CheckInfo, id: GlobalId, arity: usize) -> Vec<bool> {
    crate::note_info(id);
    let given = info
        .certificates
        .get(id.index() as usize)
        .map(|given| given.polarity.as_slice())
        .unwrap_or_default();
    (0..arity)
        .map(|place| given.get(place).copied().unwrap_or(false))
        .collect()
}

/// Checks the checker's table of the parameters the global `id` uses
/// positively, a greatest table ([`tables::check_greatest`]): the body of
/// `id`, applied to a variable for each parameter, holds each parameter the
/// table marks only where a type may stand, with every call of a global
/// that calls itself read by its table, this one's included (`lang.md`
/// 2.4). A global the table says nothing of passes.
///
/// # Cost
///
/// One walk of the body for each parameter the table marks.
///
/// # Mirrors
///
/// `lus_core::check::positivity::fill_polarity`, which fills the table.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_polarity<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    let given_len = kernel
        .info
        .certificates
        .get(id.index() as usize)
        .map_or(0, |given| given.polarity.len());
    if given_len == 0 {
        return Ok(());
    }
    let arity = {
        let store = kernel.store;
        let malformed = kernel.refuse(Origin::CHECKER, Why::Malformed);
        let ty = kernel
            .signature
            .global(id)
            .ok_or_else(|| malformed.clone())?
            .ty;
        match store.term(ty).ok_or(malformed)? {
            Term::Pi(binders, _, _) => store.telescope_len(binders) as usize,
            _ => 0,
        }
    };
    let table = polarity_entry(kernel.info, id, arity);
    if given_len > arity {
        return Err(kernel.refuse(Origin::CHECKER, Why::Malformed));
    }
    let origin = kernel
        .signature
        .global(id)
        .and_then(|decl| decl.body())
        .and_then(|body| kernel.store.origin(body))
        .unwrap_or(Origin::CHECKER);
    let mut walker = Walker {
        kernel: &mut *kernel,
        target: Target::Selves(&[]),
        reach: BTreeMap::new(),
        reach_typed: BTreeMap::new(),
        next: 0,
        depth: Depth::default(),
        skip_params: false,
        scope: BTreeMap::new(),
        walking: Vec::new(),
        opening: Vec::new(),
        strict: None,
        inside: Vec::new(),
        tables: Tables::default(),
    };
    let failed = tables::check_greatest(&table, |place| {
        let level = Lvl(u32::try_from(place).unwrap_or(u32::MAX));
        walker.probe(&Callee::Global(id), Target::Param(level))
    })?;
    match failed {
        None => Ok(()),
        Some(place) => Err(Refusal {
            origin,
            global: id,
            why: Why::Polarity(u32::try_from(place).unwrap_or(u32::MAX)),
            error: None,
        }),
    }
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
    let mut parts: Vec<TermId> = Vec::new();
    while let Some(at) = stack.pop() {
        if !seen.insert(at) {
            continue;
        }
        let node = store.term(at)?;
        match node {
            Term::TypeCon(id, ..) => out.push(Node::Type(id)),
            Term::Global(id, ..) => out.push(Node::Global(id)),
            // A decided hole is read by its goal, as conversion reads it
            // (`lang.md` 2.6, 3.1).
            Term::Decided(id) => parts.push(store.decided(id)?.goal),
            _ => {}
        }
        // The walker of the checker's groups (`lus_elab::passes::types_of`),
        // so that the two read one relation.
        lus_term::children::each_child(store, signature, node, &mut |child| {
            parts.push(child.term);
        })
        .ok()?;
        stack.extend(parts.drain(..).rev());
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
            if let Some(body) = signature.global(id)?.body() {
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

/// What the walk knows of the type of a variable in scope.
#[derive(Clone, Debug)]
enum InScope {
    /// A parameter, a field before the one walked, or a binder of a function
    /// type or a tuple type the walk opened: its type, a term under the
    /// variables before it.
    Typed(Env, TermId),
    /// A field or a hypothesis of a branch of a stuck `match` whose
    /// scrutinee holds no self: its type is made of the scrutinee's, which
    /// holds none either.
    Clean,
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
    /// Whether a global's type or body reaches a type of the cycle, through
    /// the types and bodies of the globals they mention, by global.
    reach_typed: BTreeMap<GlobalId, bool>,
    /// The level the next fresh variable gets.
    next: u32,
    depth: Depth,
    /// Whether the walk skips the parameters of a constructor: inside an
    /// argument of a declared former whose binder is not a `Type`, where
    /// they repeat the type the argument has (`lang.md` 2.4).
    skip_params: bool,
    /// The type of each variable the walk brought into scope, by level.
    /// Levels are never given twice, so an entry stays true.
    scope: BTreeMap<u32, InScope>,
    /// The stuck `match`es whose branches the walk stands in.
    walking: Vec<MatchId>,
    /// The definitions the walk is reading as what they compute, inside an
    /// argument of a declared former that is no `Type`.
    opening: Vec<GlobalId>,
    /// Set while the walk reads what may not hold a self because it chooses
    /// a branch of a stuck `match`: the variables whose type holds what the
    /// walk asks about. A constructor of a self, and a global whose type or
    /// body reaches one, occur there too.
    strict: Option<BTreeSet<u32>>,
    /// The globals whose bodies the walk stands in, each unfolded at a call
    /// it read. A call of one of them is read by the parameters the global
    /// uses positively, and not unfolded again (`lang.md` 2.4).
    inside: Vec<Opened>,
    /// What the walk found of the globals that call themselves, shared by
    /// the walks of one type former.
    tables: Tables,
}

/// What the walks of one type former found of each global that calls itself
/// (`lang.md` 2.4).
#[derive(Default)]
struct Tables {
    /// The local functions whose table of the checker the walks read, each
    /// checked once (`compiler.md` 3.4).
    checked: BTreeSet<lus_term::ids::FixId>,
    /// Whether the body of each global, read with its parameters as
    /// variables, holds a self only where it may stand.
    bodies: BTreeMap<Opened, bool>,
    /// How many tables and bodies are being found: what is found while one
    /// is rests on what it assumes, and is kept only when none is.
    busy: u32,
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

    /// The definition a head names, where an argument of a declared former
    /// that is no `Type` opens it: it has a body that reaches the cycle, and
    /// is not being opened already.
    fn opens(&mut self, head: TermId) -> Result<Option<GlobalId>, Refusal> {
        let Some(Term::Global(id, ..)) = self.store().term(head) else {
            return Ok(None);
        };
        Ok(self.opens_global(id)?.then_some(id))
    }

    /// [`Walker::opens`] of a global.
    fn opens_global(&mut self, id: GlobalId) -> Result<bool, Refusal> {
        Ok(self.skip_params
            && self.strict.is_none()
            && !self.opening.contains(&id)
            && self
                .kernel
                .signature
                .global(id)
                .is_some_and(|decl| decl.body().is_some())
            && self.reaches(id)?)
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
        // In an argument of a declared former that is no `Type`, a definition
        // applied whose body reaches the cycle is read as what it computes: a
        // `match` it stops at is read in its branches, and the parameters of a
        // constructor are not read (`lang.md` 2.4). The binders the walk stands
        // under are fresh variables there.
        if let Term::App(head, _) = node
            && self.opens(head)?.is_some()
        {
            let mut full = env.clone();
            for _ in 0..local {
                let fresh = self.fresh();
                full = full.push(fresh);
            }
            let value = eval(self.kernel, &full, term)?;
            return self.occurs_value_inner(&value);
        }
        match node {
            Term::Var(ix) => match ix.0.checked_sub(local) {
                None => Ok(false),
                Some(outer) => match env.get(Ix(outer)).cloned() {
                    Some(value) => self.occurs_value(&value),
                    None => Ok(false),
                },
            },
            Term::TypeCon(id, ..) => Ok(self.is_self(id)),
            Term::Global(id, ..) => self.reaches(id),
            Term::Ctor(id, ..) if self.strict.is_some() => self.ctor_of_self(id),
            Term::App(head, args) if self.skip_params => {
                let store = self.kernel.store;
                let head_node = store.term(head).ok_or_else(|| self.malformed(head))?;
                let skip = match head_node {
                    Term::Ctor(ctor, ..) => self.ctor_params(ctor)?,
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
                let tainted = self
                    .strict
                    .as_ref()
                    .is_some_and(|tainted| tainted.contains(&level.0));
                Ok(is_target || tainted || self.occurs_spine(spine)?)
            }
            ValueKind::Global(id, spine, ..) if !spine.is_empty() && self.opens_global(*id)? => {
                let (opened, _) = self.unfolded(value.clone())?;
                if matches!(opened.kind(), ValueKind::Global(same, ..) if *same == *id) {
                    return Ok(true);
                }
                self.opening.push(*id);
                let found = self.occurs_value_inner(&opened);
                self.opening.pop();
                found
            }
            ValueKind::Global(id, spine, ..) => Ok(self.reaches(*id)? || self.occurs_spine(spine)?),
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
            ValueKind::TypeCon(id, args, ..) => Ok(self.is_self(*id) || self.occurs_values(args)?),
            ValueKind::Ctor(id, ..) if self.strict.is_some() && self.ctor_of_self(*id)? => Ok(true),
            ValueKind::Ctor(id, args, ..) => {
                let skip = if self.skip_params {
                    self.ctor_params(*id)?
                } else {
                    0
                };
                self.occurs_values(args.get(skip..).unwrap_or_default())
            }
            ValueKind::Fix(id, env, spine) => {
                let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
                let data = store.fix_data(*id).ok_or_else(|| malformed.clone())?;
                let count = store.telescope_len(data.telescope);
                let binders = store
                    .telescope(data.telescope)
                    .ok_or_else(|| malformed.clone())?;
                Ok(self.occurs_telescope(env, binders)?
                    || self.occurs_term(env, count, data.result)?
                    || self.occurs_term(env, count.saturating_add(1), data.body)?
                    || self.occurs_spine(spine)?)
            }
            ValueKind::Decided(id, spine, at) => {
                let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
                let goal = store.decided(*id).ok_or_else(|| malformed.clone())?.goal;
                Ok(self.occurs_term(at, 0, goal)? || self.occurs_spine(spine)?)
            }
            ValueKind::Array(..)
            | ValueKind::Frame(_)
            | ValueKind::FieldAt(..)
            | ValueKind::ArmAt(..)
            | ValueKind::ValueAt(..)
            | ValueKind::FrozenValue(..) => self.occurs_values(&value.memory_parts()),
            ValueKind::Cast(cast) => {
                Ok(self.occurs_values(&value.memory_parts())? || self.occurs_spine(&cast.spine)?)
            }
            ValueKind::Proof(proof) => {
                Ok(self.occurs_values(&proof.env.values())? || self.occurs_spine(&proof.spine)?)
            }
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
                    let data = store.match_data(*id).ok_or_else(|| malformed.clone())?;
                    let mut found = false;
                    for branch in store.branches(data.branches) {
                        let count = branch_fields(store, self.kernel.signature, branch)
                            .ok_or_else(|| malformed.clone())?;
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
        Ok(self.store().telescope_len(owner.own_params) as usize)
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
        if self.strict.is_some() {
            return self.reaches_typed(selves, id);
        }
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
            if let Some(body) = signature
                .global(at)
                .ok_or_else(|| malformed.clone())?
                .body()
            {
                mentions(store, signature, body, &mut out).ok_or_else(|| malformed.clone())?;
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

    /// True when the type or the body of the global `id` mentions a type of
    /// the cycle, directly or through the types and bodies of the globals
    /// they mention: what a global read where no self may stand must not do.
    fn reaches_typed(&mut self, selves: &[TypeConId], id: GlobalId) -> Result<bool, Refusal> {
        if let Some(known) = self.reach_typed.get(&id) {
            return Ok(*known);
        }
        let (store, signature) = (self.kernel.store, self.kernel.signature);
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        let mut visited: BTreeSet<GlobalId> = BTreeSet::new();
        let mut stack = vec![id];
        let mut found = false;
        while let Some(at) = stack.pop() {
            if !visited.insert(at) || self.reach_typed.get(&at) == Some(&false) {
                continue;
            }
            if self.reach_typed.get(&at) == Some(&true) {
                found = true;
                break;
            }
            let decl = signature.global(at).ok_or_else(|| malformed.clone())?;
            let mut out = Vec::new();
            mentions(store, signature, decl.ty, &mut out).ok_or_else(|| malformed.clone())?;
            if let Some(body) = decl.body() {
                mentions(store, signature, body, &mut out).ok_or_else(|| malformed.clone())?;
            }
            for node in out {
                match node {
                    Node::Type(seen) if selves.contains(&seen) => found = true,
                    Node::Type(_) => {}
                    Node::Global(next) => stack.push(next),
                }
            }
            if found {
                break;
            }
        }
        if found {
            self.reach_typed.insert(id, true);
        } else {
            // Everything the walk visited reaches only what `id` reaches.
            for at in visited {
                self.reach_typed.insert(at, false);
            }
        }
        Ok(found)
    }

    /// True when the constructor `id` makes a value of a type of the cycle.
    fn ctor_of_self(&self, id: CtorId) -> Result<bool, Refusal> {
        let decl = self
            .kernel
            .signature
            .ctor(id)
            .ok_or_else(|| self.kernel.refuse(Origin::CHECKER, Why::Malformed))?;
        Ok(self.is_self(decl.type_con))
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
            Term::TypeCon(id, ..) => self.former(id, Vec::new()),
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
                    Term::TypeCon(id, ..) => self.former(id, items),
                    Term::Global(id, ..)
                        if signature.global(id).is_some_and(|decl| decl.lacks_body()) =>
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
        let (value, opened) = self.unfolded(value)?;
        // A call of a definition whose body the walk stands in, a global or
        // a local function, is read by what it uses positively (`lang.md`
        // 2.4).
        let callee = match value.kind() {
            ValueKind::Global(id, spine, ..) => Some((Callee::Global(*id), spine)),
            ValueKind::Fix(id, env, spine) => Some((Callee::Fix(*id, env.clone()), spine)),
            _ => None,
        };
        if let Some((callee, spine)) = callee
            && (opened.contains(&callee.opened()) || self.inside.contains(&callee.opened()))
        {
            return self.through_itself(callee, spine);
        }
        let before = self.inside.len();
        self.inside.extend(opened);
        let answer = self.positive_head(value);
        self.inside.truncate(before);
        answer
    }

    /// The head of a value computed as `whnf` computes it, with the globals
    /// whose calls it unfolded, in order. A call of a global the walk stands
    /// in already, or one unfolded on the way, is not unfolded: it is given
    /// back as it stands. Only a call of a global with a body or of a `Fix`
    /// is computed at all, as the rules read every other head as it is.
    fn unfolded(&mut self, value: Value) -> Result<(Value, Vec<Opened>), Refusal> {
        let signature = self.kernel.signature;
        let unfolds = match value.kind() {
            ValueKind::Global(id, ..) => signature.global(*id).is_some_and(|decl| decl.has_body()),
            ValueKind::Fix(..) => true,
            _ => false,
        };
        let mut opened = Vec::new();
        if !unfolds {
            return Ok((value, opened));
        }
        let mut value = value;
        loop {
            let what = match value.kind() {
                ValueKind::Global(id, ..)
                    if signature.global(*id).is_some_and(|decl| decl.has_body()) =>
                {
                    Some(Opened::Global(*id))
                }
                ValueKind::Fix(id, ..) => Some(Opened::Fix(*id)),
                _ => None,
            };
            if let Some(what) = what {
                if opened.contains(&what) || self.inside.contains(&what) {
                    return Ok((value, opened));
                }
                opened.push(what);
            }
            self.enter(None)?;
            let step = unfold_once(self.kernel, &value);
            self.leave();
            match step? {
                Some(next) => value = next,
                None => return Ok((value, opened)),
            }
        }
    }

    /// A call of a definition whose body the walk stands in, as `Tuple(m, T)`
    /// in the body of `Tuple`: an argument for a parameter the definition
    /// uses positively is positive, and every other one holds no self, read
    /// as a scrutinee is. A definition whose body reaches a self has that
    /// body read once more with its parameters as variables, so that every
    /// branch a call may take is read (`lang.md` 2.4).
    fn through_itself(&mut self, callee: Callee, spine: &[Elim]) -> Result<bool, Refusal> {
        let arity = self.arity_of(&callee)?;
        let args = match applied(spine) {
            Some(args) if Some(args.len()) == arity => args,
            // A call applied to fewer or more arguments than the definition
            // takes: the walk cannot see where an occurrence stands.
            _ => return Ok(!self.occurs_spine(spine)?),
        };
        let table = self.polarity_of(&callee)?;
        for (place, arg) in args.into_iter().enumerate() {
            let fine = if table.get(place).copied().unwrap_or(false) {
                self.positive(arg)?
            } else {
                let tainted = self.tainted()?;
                !self.strictly(tainted, |walker| walker.occurs(&arg))?
            };
            if !fine {
                return Ok(false);
            }
        }
        if let Target::Selves(_) = self.target {
            let reaches = match &callee {
                Callee::Global(id) => self.reaches(*id)?,
                // What a local function reaches is read off the values it
                // was made with.
                Callee::Fix(..) => true,
            };
            if reaches {
                return self.body_of(callee);
            }
        }
        Ok(true)
    }

    /// The number of parameters of a definition: of the function type of a
    /// global, `None` for a global of any other type, or of the telescope of
    /// a local function.
    fn arity_of(&self, callee: &Callee) -> Result<Option<usize>, Refusal> {
        let store = self.kernel.store;
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        match callee {
            Callee::Global(id) => {
                let ty = self
                    .kernel
                    .signature
                    .global(*id)
                    .ok_or_else(|| malformed.clone())?
                    .ty;
                Ok(match store.term(ty).ok_or_else(|| malformed.clone())? {
                    Term::Pi(binders, _, _) => Some(store.telescope_len(binders) as usize),
                    _ => None,
                })
            }
            Callee::Fix(id, _) => {
                let data = store.fix_data(*id).ok_or_else(|| malformed.clone())?;
                Ok(Some(store.telescope_len(data.telescope) as usize))
            }
        }
    }

    /// Which parameters a definition that calls itself uses positively, as
    /// the checker's table has it. A table it does not have says no of every
    /// parameter, which only refuses more (`lang.md` 2.4). The table of a
    /// global is checked by [`check_polarity`]; that of a local function is
    /// checked here, the first time a walk reads it, as a post-fixpoint
    /// ([`tables::check_greatest`]): its body, made with a variable for each
    /// value it was made with, holds each marked parameter only where a
    /// type may stand. Those values hold no parameter, so the table holds at
    /// whatever values the function is made with.
    fn polarity_of(&mut self, callee: &Callee) -> Result<Vec<bool>, Refusal> {
        let arity = self.arity_of(callee)?.unwrap_or(0);
        let Callee::Fix(id, made_in) = callee else {
            let Callee::Global(id) = callee else {
                return Ok(Vec::new());
            };
            return Ok(polarity_entry(self.kernel.info, *id, arity));
        };
        let table = fix_polarity_entry(self.kernel.info, *id, arity);
        if self.tables.checked.insert(*id) {
            let captured = made_in.len();
            let fresh = Callee::Fix(*id, fresh_env(captured));
            // The probe is a walk of its own, whose variables start at the
            // values the function was made with.
            let outer = std::mem::replace(&mut self.next, captured);
            let failed = tables::check_greatest(&table, |place| {
                let level = Lvl(captured.saturating_add(u32::try_from(place).unwrap_or(u32::MAX)));
                self.probe(&fresh, Target::Param(level))
            });
            self.next = outer;
            let failed = failed?;
            if let Some(place) = failed {
                return Err(self.kernel.refuse(
                    Origin::CHECKER,
                    Why::Polarity(u32::try_from(place).unwrap_or(u32::MAX)),
                ));
            }
        }
        Ok(table)
    }

    /// Whether the body of a definition that calls itself, read with its
    /// parameters as variables, holds a self only where one may stand. While
    /// it is read, a call of itself in it is taken to be. A local function's
    /// body is read with the values it was made with, so what is found of it
    /// is kept only while it is read.
    fn body_of(&mut self, callee: Callee) -> Result<bool, Refusal> {
        let id = callee.opened();
        if let Some(found) = self.tables.bodies.get(&id) {
            return Ok(*found);
        }
        self.tables.bodies.insert(id, true);
        self.tables.busy = self.tables.busy.saturating_add(1);
        let found = self.probe(&callee, self.target)?;
        self.tables.busy = self.tables.busy.saturating_sub(1);
        let local = matches!(callee, Callee::Fix(..));
        if (self.tables.busy == 0 && !local) || !found {
            self.tables.bodies.insert(id, found);
        } else {
            self.tables.bodies.remove(&id);
        }
        Ok(found)
    }

    /// The walk of a call of a definition on a variable for each parameter,
    /// each in scope with the type of its binder, asking `target`. A local
    /// function is made with the values its callee carries; its parameters
    /// stand after them. The walk has a scope, a stack and a depth of its
    /// own, and the tables of this one.
    fn probe(&mut self, callee: &Callee, target: Target<'_>) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        let (binders, made_in) = match callee {
            Callee::Global(id) => {
                let ty = self
                    .kernel
                    .signature
                    .global(*id)
                    .ok_or_else(|| malformed.clone())?
                    .ty;
                match store.term(ty).ok_or_else(|| malformed.clone())? {
                    Term::Pi(binders, _, _) => (
                        store.telescope(binders).ok_or_else(|| malformed.clone())?,
                        None,
                    ),
                    _ => return Ok(false),
                }
            }
            Callee::Fix(id, env) => {
                let data = store.fix_data(*id).ok_or_else(|| malformed.clone())?;
                (
                    store
                        .telescope(data.telescope)
                        .ok_or_else(|| malformed.clone())?,
                    Some(env.clone()),
                )
            }
        };
        // The parameters stand above every variable the values a local
        // function was made with may name: those of the walk that made it.
        let base = match &made_in {
            Some(env) => env.len().max(self.next),
            None => 0,
        };
        let mut scope = BTreeMap::new();
        let mut args = Vec::with_capacity(binders.len());
        for (level, binder) in (base..).zip(binders) {
            // The type of a binder stands under the values the definition was
            // made with and the binders before it.
            let under = match &made_in {
                Some(env) => env.extend(&args),
                None => fresh_env(level),
            };
            scope.insert(level, InScope::Typed(under, binder.ty));
            args.push(Value::new(ValueKind::Var(Lvl(level), Few::new())));
        }
        let next = base.saturating_add(u32::try_from(args.len()).unwrap_or(u32::MAX));
        let call = match (callee, made_in) {
            (Callee::Fix(id, _), Some(env)) => {
                Value::new(ValueKind::Fix(*id, env, few![Elim::App(args.into())]))
            }
            (Callee::Global(id), _) => {
                Value::new(ValueKind::Global(*id, few![Elim::App(args.into())], None))
            }
            _ => return Err(malformed),
        };
        let mut walker = Walker {
            kernel: &mut *self.kernel,
            target,
            reach: BTreeMap::new(),
            reach_typed: BTreeMap::new(),
            next,
            depth: Depth::default(),
            skip_params: false,
            scope,
            walking: Vec::new(),
            opening: Vec::new(),
            strict: None,
            inside: Vec::new(),
            tables: std::mem::take(&mut self.tables),
        };
        let answer = walker.positive(Item::Value(call));
        self.tables = std::mem::take(&mut walker.tables);
        answer
    }

    /// [`Walker::positive_value`] of a value whose head is computed.
    fn positive_head(&mut self, value: Value) -> Result<bool, Refusal> {
        let signature = self.kernel.signature;
        if !self.occurs_value(&value)? {
            return Ok(true);
        }
        if let Some((scrutinee, id, env)) = split_match(&value) {
            return self.stuck_match(scrutinee, id, &env);
        }
        match value.kind() {
            ValueKind::TypeCon(id, args, ..) => {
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
            ValueKind::Global(id, spine, ..)
                if signature.global(*id).is_some_and(|decl| decl.lacks_body()) =>
            {
                match applied(spine) {
                    Some(args) => self.declared(*id, args),
                    None => Ok(false),
                }
            }
            // Anything else, an opaque definition or a `match` called among
            // them: the walk cannot see where the occurrence stands.
            _ => Ok(false),
        }
    }

    /// A `match` stuck on `scrutinee` (`lang.md` 2.4): no self may choose
    /// the branch, and each branch is positive. Under the motive's binder
    /// stands the scrutinee, and under a branch body its fields and then its
    /// hypotheses (`lang.md` 2.6), each a fresh variable here.
    fn stuck_match(&mut self, scrutinee: Value, id: MatchId, env: &Env) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        let data = store.match_data(id).ok_or_else(|| malformed.clone())?;
        // A `match` on an address reads its tag from the cell, not from a
        // value of a type.
        if data.place.is_some() || data.type_con.is_some_and(|former| self.is_self(former)) {
            return Ok(false);
        }
        let tainted = self.tainted()?;
        let chosen = self.strictly(tainted.clone(), |walker| {
            Ok(walker.occurs_value(&scrutinee)?
                || walker.occurs_term(&env.push(scrutinee.clone()), 0, data.motive)?)
        })?;
        if chosen || self.walking.contains(&id) {
            return Ok(false);
        }
        self.walking.push(id);
        let answer = self.branches(&data, env, &tainted);
        self.walking.pop();
        answer
    }

    /// The branches and the catch-all of a stuck `match` whose scrutinee and
    /// motive hold no self: the hypotheses of each branch hold none, and its
    /// body is positive.
    fn branches(
        &mut self,
        data: &lus_term::term::MatchData,
        env: &Env,
        tainted: &BTreeSet<u32>,
    ) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        for branch in store.branches(data.branches) {
            let fields = branch_fields(store, self.kernel.signature, branch)
                .ok_or_else(|| malformed.clone())?;
            let mut inner = env.clone();
            for _ in 0..fields {
                inner = inner.push(self.fresh_clean());
            }
            let hypotheses = store
                .telescope(branch.hypotheses)
                .ok_or_else(|| malformed.clone())?;
            for hypothesis in hypotheses {
                let held = self.strictly(tainted.clone(), |walker| {
                    walker.occurs_term(&inner, 0, hypothesis.ty)
                })?;
                if held {
                    return Ok(false);
                }
                inner = inner.push(self.fresh_clean());
            }
            if !self.positive(Item::Term(inner, branch.body))? {
                return Ok(false);
            }
        }
        match data.default {
            Some(default) => self.positive(Item::Term(env.clone(), default)),
            None => Ok(true),
        }
    }

    /// The variables in scope whose type holds what the walk asks about.
    fn tainted(&mut self) -> Result<BTreeSet<u32>, Refusal> {
        let typed: Vec<(u32, Env, TermId)> = self
            .scope
            .iter()
            .filter_map(|(level, known)| match known {
                InScope::Typed(env, ty) => Some((*level, env.clone(), *ty)),
                InScope::Clean => None,
            })
            .collect();
        let mut tainted = BTreeSet::new();
        for (level, env, ty) in typed {
            if self.occurs_term(&env, 0, ty)? {
                tainted.insert(level);
            }
        }
        Ok(tainted)
    }

    /// Runs `read` with the walk strict: a variable of `tainted`, a
    /// constructor of a self and a global whose type or body reaches a self
    /// count as occurrences.
    fn strictly(
        &mut self,
        tainted: BTreeSet<u32>,
        read: impl FnOnce(&mut Self) -> Result<bool, Refusal>,
    ) -> Result<bool, Refusal> {
        let outer = self.strict.replace(tainted);
        let skip = std::mem::replace(&mut self.skip_params, false);
        let found = read(self);
        self.strict = outer;
        self.skip_params = skip;
        found
    }

    /// A fresh variable of the type `ty` under `env`: a binder of a function
    /// type or of a tuple type the walk opened.
    fn fresh_typed(&mut self, env: &Env, ty: TermId) -> Value {
        let level = self.next;
        self.scope.insert(level, InScope::Typed(env.clone(), ty));
        self.fresh()
    }

    /// A fresh variable whose type holds no self: a field or a hypothesis of
    /// a branch of a stuck `match` that no self chooses.
    fn fresh_clean(&mut self) -> Value {
        let level = self.next;
        self.scope.insert(level, InScope::Clean);
        self.fresh()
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
        let params = store.telescope_len(
            self.kernel
                .signature
                .type_con(id)
                .ok_or_else(|| malformed.clone())?
                .own_params,
        );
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

    /// A declared former applied, an `external` or an `axiom` with no body: it
    /// is taken to be positive in its parameters of type `Type` (`lang.md`
    /// 2.4), and takes no occurrence in the others, where the parameters of
    /// a constructor are not read: typing fixes them from the arguments
    /// before.
    fn declared(&mut self, id: GlobalId, args: Vec<Item>) -> Result<bool, Refusal> {
        let store = self.kernel.store;
        let malformed = self.kernel.refuse(Origin::CHECKER, Why::Malformed);
        let ty = self
            .kernel
            .signature
            .global(id)
            .ok_or_else(|| malformed.clone())?
            .ty;
        let binders = match store.term(ty).ok_or_else(|| malformed.clone())? {
            Term::Pi(binders, _, _) => store.telescope(binders).ok_or_else(|| malformed.clone())?,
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
            let fresh = self.fresh_typed(&env, binder.ty);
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
            let fresh = self.fresh_typed(&env, binder.ty);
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

/// The environment of `count` variables at the levels `0..count`.
fn fresh_env(count: u32) -> Env {
    (0..count).fold(Env::new(), |env, level| {
        env.push(Value::new(ValueKind::Var(Lvl(level), Few::new())))
    })
}

/// A value stuck on a `match`, split: what the `match` waits on, the
/// `match`, and the environment its motive and branches are under. Nothing
/// when the last thing waiting on the value is not a `match`.
fn split_match(value: &Value) -> Option<(Value, MatchId, Env)> {
    let spine = match value.kind() {
        ValueKind::Var(_, spine)
        | ValueKind::Global(_, spine, ..)
        | ValueKind::Fix(_, _, spine)
        | ValueKind::Decided(_, spine, _) => spine,
        _ => return None,
    };
    let (Elim::Match(id, env), before) = spine.split_last()? else {
        return None;
    };
    let before: Few<Elim> = before.iter().cloned().collect();
    let kind = match value.kind() {
        ValueKind::Var(level, _) => ValueKind::Var(*level, before),
        ValueKind::Global(global, _, instance) => {
            ValueKind::Global(*global, before, instance.clone())
        }
        ValueKind::Fix(fix, made, _) => ValueKind::Fix(*fix, made.clone(), before),
        ValueKind::Decided(decided, _, at) => ValueKind::Decided(*decided, before, at.clone()),
        _ => return None,
    };
    Some((Value::new(kind), *id, env.clone()))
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
