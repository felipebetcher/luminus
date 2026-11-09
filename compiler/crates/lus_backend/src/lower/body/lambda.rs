//! A lambda that a value holds: the function of a key that is a record of
//! functions, `order.decide`, or of a constant built by a call (`lang.md`
//! 2.15 and 5).
//!
//! The value is the lambda's body and the values of the binders around it
//! where it is written, in a definition of the program. The body is lowered
//! as a lambda written there is, under those binders. Each is defined to
//! its value and typed as that definition types it: the walk down the
//! definition to the lambda evaluates the type of each binder under the
//! values of the binders before it. The kernel adds no term, so there is no
//! term to read the value back into.

use std::collections::BTreeMap;
use std::rc::Rc;

use lus_kernel::eval::{binder_type, binders, eval, whnf};
use lus_term::children::{Child, branch_fields, children};
use lus_term::error::MAX_DEPTH;
use lus_term::ids::{GlobalId, IdMap, IdSet, Origin, TelescopeId, TermId};
use lus_term::signature::GlobalKind;
use lus_term::term::Term;

use super::super::LowerError;
use super::super::erase::{Presence, Scope, core_error};
use super::super::judge::{Env, Judged, Telescope, Value, ValueKind};
use super::super::leaves::Leaves;
use super::Reads;
use super::{Closed, Lowering, internal};

/// A lambda as the store holds it: its binders and its body. The store
/// gives each lambda the checker writes a node of its own and never shares
/// one, and a closure carries the binders and the body of the node it was
/// made from, so the two name that node.
type Key = (TelescopeId, TermId);

/// How many times each lambda stands in a term, at any depth.
type Counts = BTreeMap<Key, u32>;

/// Where each lambda of the program is written. Made the first time a
/// value holds a lambda that is closed over a binder.
pub(super) struct Owners {
    /// The definition each lambda is written in, where it is written once
    /// in the whole program; `None` for one that stands at more places.
    owner: BTreeMap<Key, Option<GlobalId>>,
    /// The lambdas each term holds, for a term that holds one. A term the
    /// store shares is counted once and read here at each place that holds
    /// it, so a lambda inside it counts once for each.
    inside: IdMap<TermId, Rc<Counts>>,
}

/// One step of the walk from the body of a definition down to a lambda: a
/// term and the child of it the walk goes into.
type Step = (TermId, Child);

impl Lowering<'_, '_> {
    /// The function of the lambda whose binders are `telescope` and whose
    /// body is `body`, closed over `env`, of the type `ty`.
    pub(super) fn lambda_of_value(
        &mut self,
        leaves: &mut Leaves,
        (telescope, body): (TelescopeId, TermId),
        env: &Env,
        ty: &Value,
        origin: Origin,
        rec: u32,
    ) -> Result<Closed, LowerError> {
        // A lambda that names no binder around it is the same wherever it
        // is written, so its environment says nothing of it: a record of
        // functions a constant gives, written back at each of its calls, is
        // one term at every place.
        if env.is_empty() || !self.names_outside(telescope, body, origin)? {
            if let Some(found) = self.closed_values.get(&(telescope, body)) {
                return Ok(found.clone());
            }
            // The body mentions its binders alone, so it is lowered at any
            // depth.
            let closed = self.closed_of(leaves, (telescope, body), None, ty, origin, rec)?;
            self.closed_values.insert((telescope, body), closed.clone());
            return Ok(closed);
        }
        let scope = self.lambda_scope((telescope, body), env, origin)?;
        // The binders around the lambda are the whole scope while its body
        // is lowered: each is a key, closed, and none has leaves.
        let consts = (0..scope.depth().0).collect();
        let outer_scope = std::mem::replace(&mut self.scope, scope);
        let outer_consts = std::mem::replace(&mut self.consts, consts);
        let outer_selves = std::mem::take(&mut self.local_selves);
        let closed = self.closed_of(leaves, (telescope, body), None, ty, origin, rec);
        self.scope = outer_scope;
        self.consts = outer_consts;
        self.local_selves = outer_selves;
        closed
    }

    /// Whether the lambda whose binders are `telescope` and whose body is
    /// `body` names a binder around it: the type of a binder or the body
    /// names a local past the binders of the lambda before it.
    ///
    /// # Cost
    ///
    /// One `lus_kernel::eval::loose` of the type of each binder and of the
    /// body, each a walk of the term the first time in the run.
    fn names_outside(
        &mut self,
        telescope: TelescopeId,
        body: TermId,
        origin: Origin,
    ) -> Result<bool, LowerError> {
        let types: Vec<TermId> = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or_else(|| internal(origin, "a telescope the store does not hold"))?
            .iter()
            .map(|binder| binder.ty)
            .collect();
        for (before, ty) in (0u32..).zip(&types) {
            if lus_kernel::eval::loose(self.cx, *ty).at(origin)? > before {
                return Ok(true);
            }
        }
        let inside = u32::try_from(types.len()).unwrap_or(u32::MAX);
        Ok(lus_kernel::eval::loose(self.cx, body).at(origin)? > inside)
    }

    /// The scope of the binders around the lambda whose body is `body`, as
    /// the definition it is written in has them, each defined to its value
    /// in `env`.
    fn lambda_scope(&mut self, key: Key, env: &Env, origin: Origin) -> Result<Scope, LowerError> {
        let steps = self.steps_to(key, origin)?;
        let values = env.values();
        // The term reads the binders it is written under and none before
        // them: the values of those are the last ones of the environment,
        // which may hold more, as the scope of an instance holds its
        // placeholder first.
        let under: usize = steps.iter().map(|(_, child)| child.binders as usize).sum();
        let values = values
            .get(
                values.len().checked_sub(under).ok_or_else(|| {
                    internal(origin, "a lambda under more binders than its values")
                })?..,
            )
            .unwrap_or(&[]);
        let mut scope = Scope::new();
        for (node, child) in steps {
            let given = values.get(scope.len()..).unwrap_or(&[]);
            let types = self.binder_types(&scope, node, child, given, origin)?;
            for (ty, value) in types.into_iter().zip(given) {
                scope.define(ty, value.clone(), Presence::Erased);
            }
        }
        if scope.len() != values.len() {
            return Err(internal(
                origin,
                "a lambda under other binders than its values",
            ));
        }
        Ok(scope)
    }

    /// The types of the binders of `node` that `child` stands under, the
    /// first `values` their values, in `scope`.
    fn binder_types(
        &mut self,
        scope: &Scope,
        node: TermId,
        child: Child,
        values: &[Value],
        origin: Origin,
    ) -> Result<Vec<Value>, LowerError> {
        let count = child.binders as usize;
        if count == 0 {
            return Ok(Vec::new());
        }
        let term = self
            .cx
            .store()
            .term(node)
            .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
        let given = values
            .get(..count)
            .ok_or_else(|| internal(origin, "a lambda under more binders than its values"))?;
        match term {
            Term::Lam(telescope, _) | Term::Pi(telescope, ..) => {
                let telescope = Telescope::of_term(scope.env().clone(), telescope);
                self.telescope_types(&telescope, &[], given, origin)
            }
            Term::Let(id) => {
                let data = self
                    .cx
                    .store()
                    .let_data(id)
                    .ok_or_else(|| internal(origin, "a binding the store does not hold"))?;
                Ok(vec![eval(self.cx, scope.env(), data.ty).at(origin)?])
            }
            // The body of a local function stands under its binders and
            // then the function itself.
            Term::Fix(id) => {
                let data =
                    self.cx.store().fix_data(id).ok_or_else(|| {
                        internal(origin, "a local function the store does not hold")
                    })?;
                let telescope = Telescope::of_term(scope.env().clone(), data.telescope);
                let mut types = self.telescope_types(&telescope, &[], given, origin)?;
                if types.len() < count {
                    let own = lus_kernel::typing::self_type(self.cx, scope.cx(), id, origin)
                        .at(origin)?;
                    types.push(own);
                }
                Ok(types)
            }
            Term::Match(id) => self.branch_types(scope, id, child, given, origin),
            _ => Err(internal(
                origin,
                "a lambda under a binder of no runtime term",
            )),
        }
    }

    /// The types of the first `given.len()` binders of `telescope`, the
    /// values before them `earlier` and then `given`.
    fn telescope_types(
        &mut self,
        telescope: &Telescope,
        earlier: &[Value],
        given: &[Value],
        origin: Origin,
    ) -> Result<Vec<Value>, LowerError> {
        let list = binders(self.cx, telescope, origin).at(origin)?;
        let mut before = earlier.to_vec();
        let mut types = Vec::with_capacity(given.len());
        for (binder, value) in list.iter().skip(earlier.len()).zip(given) {
            types.push(binder_type(self.cx, telescope, binder, &before).at(origin)?);
            before.push(value.clone());
        }
        Ok(types)
    }

    /// The types of the fields and then of the hypotheses of the branch of
    /// a `match` that `child` is the body of.
    fn branch_types(
        &mut self,
        scope: &Scope,
        id: lus_term::ids::MatchId,
        child: Child,
        given: &[Value],
        origin: Origin,
    ) -> Result<Vec<Value>, LowerError> {
        let store = self.cx.store();
        let data = store
            .match_data(id)
            .ok_or_else(|| internal(origin, "a match the store does not hold"))?;
        let branch = *store
            .branches(data.branches)
            .iter()
            .find(|branch| branch.body == child.term)
            .ok_or_else(|| internal(origin, "a lambda under no branch of its match"))?;
        let fields = branch_fields(store, self.cx.signature(), &branch)
            .map_err(|error| core_error(origin, error))? as usize;
        let scrutinee =
            lus_kernel::typing::checked_type(self.cx, scope.cx(), data.scrutinee).at(origin)?;
        let scrutinee = whnf(self.cx, &scrutinee).at(origin)?;
        let (field_values, hypotheses) = given.split_at(fields.min(given.len()));
        let mut types = match (branch.ctor, scrutinee.kind()) {
            (Some(ctor), ValueKind::TypeCon(_, args, ..)) => {
                let arity = self.ctor_arity(ctor, origin)?;
                let params: Vec<Value> = args.as_slice().iter().take(arity).cloned().collect();
                let telescope = lus_kernel::typing::ctor_telescope(self.cx, ctor)
                    .ok_or_else(|| internal(origin, "a constructor the signature does not hold"))?;
                self.telescope_types(&telescope, &params, field_values, origin)?
            }
            (None, ValueKind::TupleTy(telescope, _)) => {
                let telescope = telescope.clone();
                self.telescope_types(&telescope, &[], field_values, origin)?
            }
            _ => return Err(internal(origin, "a branch of a match on no data")),
        };
        if !hypotheses.is_empty() {
            let env = scope.env().extend(field_values);
            let telescope = Telescope::of_term(env, branch.hypotheses);
            types.extend(self.telescope_types(&telescope, &[], hypotheses, origin)?);
        }
        Ok(types)
    }

    /// The steps from the body of the definition the lambda `key` is
    /// written in down to that lambda. Each step goes into the one child
    /// that holds it, so nothing is searched. A lambda that names a binder
    /// around it and stands at more than one place is refused: its places
    /// may give its binders other types, and a closure does not say which
    /// one made it.
    fn steps_to(&mut self, key: Key, origin: Origin) -> Result<Vec<Step>, LowerError> {
        if self.lambda_owners.is_none() {
            self.lambda_owners = Some(self.owners(origin)?);
        }
        let owners = self
            .lambda_owners
            .as_ref()
            .ok_or_else(|| internal(origin, "no table of the places of lambdas"))?;
        let owner = match owners.owner.get(&key) {
            Some(Some(owner)) => *owner,
            Some(None) => {
                return Err(internal(
                    origin,
                    "a lambda closed over a binder, written at more than one place",
                ));
            }
            None => return Err(internal(origin, "a lambda written in no definition")),
        };
        let mut at = self
            .cx
            .signature()
            .global(owner)
            .and_then(|decl| decl.body())
            .ok_or_else(|| internal(origin, "a definition with no body"))?;
        let store = self.cx.store();
        let mut steps = Vec::new();
        for _ in 0..MAX_DEPTH {
            let term = store
                .term(at)
                .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
            if let Term::Lam(telescope, body) = term
                && (telescope, body) == key
            {
                return Ok(steps);
            }
            let list = children(store, self.cx.signature(), term)
                .map_err(|error| core_error(origin, error))?;
            let next = list.iter().find(|child| {
                !child.default
                    && owners
                        .inside
                        .get(&child.term)
                        .is_some_and(|counts| counts.contains_key(&key))
            });
            let Some(child) = next else {
                return Err(internal(origin, "a lambda its definition does not hold"));
            };
            steps.push((at, *child));
            at = child.term;
        }
        Err(LowerError::TooDeep { origin })
    }

    /// Where each lambda of the program is written: one walk of the body of
    /// each definition, which reads a term the store shares once.
    fn owners(&self, origin: Origin) -> Result<Owners, LowerError> {
        let signature = self.cx.signature();
        let mut owners = Owners {
            owner: BTreeMap::new(),
            inside: IdMap::default(),
        };
        let mut done = IdSet::default();
        for at in 0..signature.global_count() {
            let global = GlobalId::new(at);
            let Some(decl) = signature.global(global) else {
                continue;
            };
            let (GlobalKind::Def, Some(root)) = (decl.kind, decl.body()) else {
                continue;
            };
            let Some(counts) = self.lambdas_in(root, &mut owners.inside, &mut done, 0, origin)?
            else {
                continue;
            };
            for (key, times) in counts.iter() {
                owners
                    .owner
                    .entry(*key)
                    .and_modify(|owner| *owner = None)
                    .or_insert((*times == 1).then_some(global));
            }
        }
        Ok(owners)
    }

    /// The lambdas `at` holds, each with how many times it stands there;
    /// `None` for a term that holds none. Each term is read once: `done`
    /// holds those read, and `inside` what each that holds a lambda holds.
    /// A default of a binder is passed over, as the steps down to a lambda
    /// do.
    fn lambdas_in(
        &self,
        at: TermId,
        inside: &mut IdMap<TermId, Rc<Counts>>,
        done: &mut IdSet<TermId>,
        rec: u32,
        origin: Origin,
    ) -> Result<Option<Rc<Counts>>, LowerError> {
        if !done.insert(at) {
            return Ok(inside.get(&at).cloned());
        }
        if rec >= MAX_DEPTH {
            return Err(LowerError::TooDeep { origin });
        }
        let store = self.cx.store();
        let Some(term) = store.term(at) else {
            return Ok(None);
        };
        let mut counts = Counts::new();
        if let Term::Lam(telescope, body) = term {
            counts.insert((telescope, body), 1);
        }
        let list = children(store, self.cx.signature(), term)
            .map_err(|error| core_error(origin, error))?;
        for child in list.iter().filter(|child| !child.default) {
            let Some(held) =
                self.lambdas_in(child.term, inside, done, rec.saturating_add(1), origin)?
            else {
                continue;
            };
            for (key, times) in held.iter() {
                let count = counts.entry(*key).or_insert(0);
                *count = count.saturating_add(*times);
            }
        }
        if counts.is_empty() {
            return Ok(None);
        }
        let counts = Rc::new(counts);
        inside.insert(at, Rc::clone(&counts));
        Ok(Some(counts))
    }
}
