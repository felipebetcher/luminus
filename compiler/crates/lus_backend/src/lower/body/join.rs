//! Join points: the copies of one body that the checker writes at each leaf
//! of a `match` tree its row reaches (`lang.md` 5). The first copy reached
//! makes a block that runs the body once; it and each copy after it give the
//! values of the row's names to that block by a jump, as rustc's MIR shares
//! the block of an arm and GHC a join point (Maurer et al., PLDI 2017).
//!
//! The block is lowered in the scope of the `match` where every copy
//! stands, the innermost one around them all: what one path to a copy
//! taught of a variable outside that `match` does not hold on another path.
//! A copy that names a local of its own leaf, or that is not the body of
//! the first one up to where it stands, is lowered where it stands, as any
//! other term.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::check::action::binds_a_new_value;
use lus_core::eval::Cx;
use lus_term::check::Join;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, GlobalId, Ix, LetId, Lvl, Origin, TermId};
use lus_term::term::Term;

use super::super::LowerError;
use super::super::erase::{Presence, Scope, core_error, let_presence, mark_of};
use super::{Lowering, Tail, Walk, internal};
use crate::rir::{BlockId, End, ValueId};

/// The join points of one global: the copies of each, and the `match` each
/// stands under.
#[derive(Debug, Default)]
pub(super) struct JoinTable {
    /// The innermost `match` around every copy of a join, with the joins it
    /// is that `match` of.
    roots: BTreeMap<TermId, Vec<usize>>,
    /// The join each copy is a copy of.
    copies: BTreeMap<TermId, usize>,
    /// How many `Let`s of each copy of each join are the names of its row.
    params: Vec<u32>,
}

impl JoinTable {
    /// The table of the joins `joins` of a global whose body is `body`.
    ///
    /// # Cost
    ///
    /// One walk of the body, each node once.
    fn of(cx: &Cx<'_>, body: TermId, joins: &[Join]) -> Result<JoinTable, CoreError> {
        let mut copies = BTreeMap::new();
        for (join, data) in joins.iter().enumerate() {
            for copy in &data.copies {
                copies.insert(*copy, join);
            }
        }
        // The `match`es around the copies of each join seen so far, from
        // the outermost: what the paths to them share.
        let mut shared: Vec<Option<Vec<TermId>>> = vec![None; joins.len()];
        let mut path: Vec<TermId> = Vec::new();
        let mut seen: BTreeSet<TermId> = BTreeSet::new();
        let mut todo: Vec<(TermId, bool)> = vec![(body, false)];
        let (store, signature) = (cx.store(), cx.signature());
        while let Some((term, out)) = todo.pop() {
            if out {
                path.pop();
                continue;
            }
            if path.len() >= MAX_DEPTH as usize {
                return Err(CoreError::TooDeep);
            }
            if !seen.insert(term) {
                continue;
            }
            if let Some(&join) = copies.get(&term)
                && let Some(around) = shared.get_mut(join)
            {
                *around = Some(match around.take() {
                    None => path.clone(),
                    Some(before) => before
                        .into_iter()
                        .zip(&path)
                        .take_while(|(one, other)| one == *other)
                        .map(|(one, _)| one)
                        .collect(),
                });
            }
            let node = store.term(term).ok_or(CoreError::BadId)?;
            if matches!(node, Term::Match(_)) {
                path.push(term);
                todo.push((term, true));
            }
            lus_term::children::each_child(store, signature, node, &mut |child| {
                todo.push((child.term, false));
            })?;
        }
        let mut roots: BTreeMap<TermId, Vec<usize>> = BTreeMap::new();
        for (join, around) in shared.into_iter().enumerate() {
            if let Some(root) = around.and_then(|around| around.last().copied()) {
                roots.entry(root).or_default().push(join);
            }
        }
        Ok(JoinTable {
            roots,
            copies,
            params: joins.iter().map(|join| join.params).collect(),
        })
    }
}

/// What a walk knows of one join point.
#[derive(Clone, Debug)]
pub(super) struct JoinAt<'r> {
    /// The scope where its `match` stands, and what the walk held of the
    /// variables of that scope there.
    scope: Scope<'r>,
    consts: BTreeSet<u32>,
    env: Vec<Option<Vec<ValueId>>>,
    cells: Vec<(u32, ValueId)>,
    /// Its block, once a copy made it.
    shared: Option<Shared>,
}

/// The block of a join point, and what a copy must be to jump to it.
#[derive(Clone, Debug)]
struct Shared {
    block: BlockId,
    /// The exit its value goes to.
    exit: usize,
    /// The body and the types of the names, written in the scope of the
    /// `match`.
    body: String,
    types: Vec<String>,
    /// The class and the presence of each name.
    kinds: Vec<(Class, Presence)>,
}

/// What a walk holds of the variables of a scope: the leaves of each, and
/// the cell of each that lives in one.
type HeldBelow = (Vec<Option<Vec<ValueId>>>, Vec<(u32, ValueId)>);

/// What the walk holds of the variables below `depth`: their leaves, and
/// the cell of each that lives in one.
fn held_below(walk: &Walk<'_, '_>, depth: Lvl) -> HeldBelow {
    let below = depth.0 as usize;
    let env = (0..below)
        .map(|at| walk.env.get(at).cloned().flatten())
        .collect();
    let cells = walk
        .slots
        .range(..depth.0)
        .map(|(level, (address, _))| (*level, *address))
        .collect();
    (env, cells)
}

/// `term`, standing under `depth` variables of which those from `start` on
/// are the copy's own, written under the variables below `root` and then
/// the copy's own: `None` where it names a variable between `root` and
/// `start`, a local of its leaf.
fn moved_to_root(
    cx: &mut Cx<'_>,
    term: TermId,
    depth: Lvl,
    start: Lvl,
    root: Lvl,
) -> Option<TermId> {
    let own = depth.0.checked_sub(start.0)?;
    let target = root.0.checked_add(own)?;
    let mut map = |Ix(ix): Ix| -> Result<Ix, CoreError> {
        let level = depth
            .0
            .checked_sub(ix.saturating_add(1))
            .ok_or(CoreError::BadId)?;
        let moved = if level >= start.0 {
            root.0.saturating_add(level - start.0)
        } else if level < root.0 {
            level
        } else {
            return Err(CoreError::BadId);
        };
        target
            .checked_sub(moved.saturating_add(1))
            .map(Ix)
            .ok_or(CoreError::BadId)
    };
    lus_core::weaken::rename(cx, term, depth, &mut map).ok()
}

impl<'a, 'r> Lowering<'a, 'r> {
    /// The join points of the global being lowered, read once.
    fn join_table(&mut self) -> Result<Option<Rc<JoinTable>>, LowerError> {
        let global: GlobalId = self.current;

        let Some(joins) = self.info.joins.get(global.index() as usize) else {
            return Ok(None);
        };
        if joins.is_empty() {
            return Ok(None);
        }
        if let Some(table) = self.join_tables.get(&global) {
            return Ok(Some(Rc::clone(table)));
        }
        let body = self
            .cx
            .signature()
            .global(global)
            .and_then(|decl| decl.body());
        let table = match body {
            Some(body) => JoinTable::of(self.cx, body, joins)
                .map_err(|_| internal(Origin::CHECKER, "a body whose joins cannot be read"))?,
            None => JoinTable::default(),
        };
        let table = Rc::new(table);
        self.join_tables.insert(global, Rc::clone(&table));
        Ok(Some(table))
    }

    /// Where `term` is a copy of a join point, lowers it as a jump to the
    /// join's block, made by the first copy, and gives `Some`; gives `None`
    /// where it is lowered where it stands. Where `term` is the `match`
    /// around the copies of a join, notes the scope there first.
    pub(super) fn join_point(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        tail: Tail,
        rec: u32,
    ) -> Result<Option<Vec<ValueId>>, LowerError> {
        let Some(table) = self.join_table()? else {
            return Ok(None);
        };

        if let Some(joins) = table.roots.get(&term) {
            let (env, cells) = held_below(w, self.scope.depth());
            for &join in joins {
                w.joins.insert(
                    join,
                    JoinAt {
                        scope: self.scope.clone(),
                        consts: self.consts.clone(),
                        env: env.clone(),
                        cells: cells.clone(),
                        shared: None,
                    },
                );
            }
        }
        let Some(&join) = table.copies.get(&term) else {
            return Ok(None);
        };
        let params = table.params.get(join).copied().unwrap_or(0);
        self.copy_of_join(w, term, join, params, tail, rec)
    }

    /// A copy of the join `join`, whose first `params` `Let`s bind the names
    /// of its row.
    fn copy_of_join(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        join: usize,
        params: u32,
        tail: Tail,
        rec: u32,
    ) -> Result<Option<Vec<ValueId>>, LowerError> {
        let origin = self.origin(term);
        let Tail::To(exit) = tail else {
            return Ok(None);
        };
        let Some(at) = w.joins.get(&join) else {
            return Ok(None);
        };
        let root = at.scope.depth();
        let start = self.scope.depth();
        if start < root || held_below(w, root) != (at.env.clone(), at.cells.clone()) {
            return Ok(None);
        }
        // The names of the row, and the body under them.
        let mut lets: Vec<LetId> = Vec::with_capacity(params as usize);
        let mut inner = term;
        for _ in 0..params {
            let Some(Term::Let(id)) = self.cx.store().term(inner) else {
                return Ok(None);
            };
            let data = self
                .cx
                .store()
                .let_data(id)
                .ok_or_else(|| internal(origin, "a binding the store does not hold"))?;
            lets.push(id);
            inner = data.body;
        }
        // Each written in the scope of the `match`.
        let mut types = Vec::with_capacity(lets.len());
        for (place, id) in lets.iter().enumerate() {
            let ty = self
                .cx
                .store()
                .let_data(*id)
                .ok_or_else(|| internal(origin, "a binding the store does not hold"))?
                .ty;
            let depth = Lvl(start.0.saturating_add(place as u32));
            let Some(moved) = moved_to_root(self.cx, ty, depth, start, root) else {
                return Ok(None);
            };
            types.push(moved);
        }
        let depth = Lvl(start.0.saturating_add(params));
        let Some(body) = moved_to_root(self.cx, inner, depth, start, root) else {
            return Ok(None);
        };
        let text = |cx: &Cx<'r>, term: TermId| {
            lus_core::print::print_term(
                cx.store(),
                cx.signature(),
                &|name| name.0.to_string(),
                term,
            )
        };
        let body_text = text(self.cx, body);
        let types_text: Vec<String> = types.iter().map(|ty| text(self.cx, *ty)).collect();
        if let Some(shared) = &at.shared
            && (shared.exit != exit || shared.body != body_text || shared.types != types_text)
        {
            return Ok(None);
        }
        // The values of the names, on this path.
        let len = self.scope.len();
        let mut args = Vec::new();
        let mut arg_types = Vec::new();
        let mut kinds = Vec::with_capacity(lets.len());
        for id in &lets {
            let data = self
                .cx
                .store()
                .let_data(*id)
                .ok_or_else(|| internal(origin, "a binding the store does not hold"))?;
            let ty = self.value_here(data.ty, origin)?;
            let (class, presence) =
                let_presence(self.cx, self.levels, self.info, &self.scope, *id, &ty)?;
            let new = binds_a_new_value(self.cx, self.scope.locals(), data.value, 0)
                .map_err(|error| core_error(origin, error))?;
            let leaves = match presence {
                Presence::Erased => None,
                Presence::Empty => {
                    self.lower(w, data.value, Tail::No, rec)?;
                    Some(Vec::new())
                }
                Presence::Leaves => Some(self.lower(w, data.value, Tail::No, rec)?),
            };
            if !w.live {
                self.scope.truncate(len);
                return Ok(Some(Vec::new()));
            }
            let level = if new {
                self.scope.bind(ty, mark_of(class), presence)
            } else {
                let value = self.value_here(data.value, origin)?;
                let level = self.scope.define(ty, value, presence);
                if class == Class::Tracked {
                    self.scope.track(level);
                }
                level
            };
            self.origins.insert(level.0, origin);
            self.binder_names.insert(level.0, data.name);
            if presence == Presence::Leaves {
                arg_types.extend(self.level_leaves(w.leaves, level, self.scope.depth(), origin)?);
            }
            args.extend(leaves.iter().flatten().copied());
            w.bind(level, leaves);
            kinds.push((class, presence));
        }
        let shared = w.joins.get(&join).and_then(|at| at.shared.clone());
        let fits = match &shared {
            Some(shared) => {
                shared.kinds == kinds
                    && w.body.param_types(shared.block).ok().as_ref() == Some(&arg_types)
            }
            None => args.len() == arg_types.len(),
        };
        if !fits {
            // The names are bound here: the body goes on where it stands.
            let result = self.lower(w, inner, tail, rec);
            self.scope.truncate(len);
            return result.map(Some);
        }
        self.scope.truncate(len);
        if let Some(shared) = shared {
            w.end(
                End::Jump {
                    to: shared.block,
                    args,
                },
                origin,
            )?;
            return Ok(Some(Vec::new()));
        }
        let (block, values) = w.new_block(&arg_types, origin)?;
        w.end(End::Jump { to: block, args }, origin)?;
        if let Some(at) = w.joins.get_mut(&join) {
            at.shared = Some(Shared {
                block,
                exit,
                body: body_text,
                types: types_text,
                kinds: kinds.clone(),
            });
        }
        w.resume(block, origin)?;
        self.shared_body(w, join, &types, &kinds, values, body, tail, rec)?;
        Ok(Some(Vec::new()))
    }

    /// The body of a join point in its block, in the scope of its `match`
    /// with its names bound to the parameters of the block. The scope and
    /// what the walk holds are as they were after.
    #[allow(clippy::too_many_arguments)]
    fn shared_body(
        &mut self,
        w: &mut Walk<'_, 'r>,
        join: usize,
        types: &[TermId],
        kinds: &[(Class, Presence)],
        values: Vec<ValueId>,
        body: TermId,
        tail: Tail,
        rec: u32,
    ) -> Result<(), LowerError> {
        let Some(at) = w.joins.get(&join).cloned() else {
            return Err(internal(self.origin(body), "a join point with no scope"));
        };
        let root = at.scope.depth();
        let scope = std::mem::replace(&mut self.scope, at.scope);
        let consts = std::mem::replace(&mut self.consts, at.consts);
        let local_selves = self.local_selves.clone();
        self.local_selves.retain(|own| own.level < root);
        let (env, slots, repeats, selves) = (
            w.env.clone(),
            w.slots.clone(),
            w.repeats.clone(),
            w.selves.clone(),
        );
        w.selves.retain(|(level, _)| *level < root);
        let result = self.bind_and_lower(w, types, kinds, values, body, tail, rec);
        self.scope = scope;
        self.consts = consts;
        self.local_selves = local_selves;
        (w.env, w.slots, w.repeats, w.selves) = (env, slots, repeats, selves);
        result.map(|_| ())
    }

    /// The names of a join point bound to `values`, then its body.
    #[allow(clippy::too_many_arguments)]
    fn bind_and_lower(
        &mut self,
        w: &mut Walk<'_, 'r>,
        types: &[TermId],
        kinds: &[(Class, Presence)],
        values: Vec<ValueId>,
        body: TermId,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(body);
        let mut rest = values.as_slice();
        for (ty, (class, presence)) in types.iter().zip(kinds) {
            let ty = self.value_here(*ty, origin)?;
            let level = self.scope.bind(ty, mark_of(*class), *presence);
            let leaves = match presence {
                Presence::Erased => None,
                Presence::Empty => Some(Vec::new()),
                Presence::Leaves => {
                    let count = self
                        .level_leaves(w.leaves, level, self.scope.depth(), origin)?
                        .len();
                    let (own, others) = rest
                        .split_at_checked(count)
                        .ok_or_else(|| internal(origin, "a join point given too few leaves"))?;
                    rest = others;
                    Some(own.to_vec())
                }
            };
            w.bind(level, leaves);
        }
        if !rest.is_empty() {
            return Err(internal(origin, "a join point given too many leaves"));
        }
        self.lower(w, body, tail, rec)
    }
}
