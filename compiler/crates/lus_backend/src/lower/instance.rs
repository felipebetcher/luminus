//! The instances of the program: the table of every closed instance of a
//! definition that a runtime position reaches from `main`, each lowered once,
//! and the stack of instances being lowered, which is where a definition that
//! calls itself at a larger type is found (`lang.md` 5, LUS6004).
//!
//! **The worklist** is the table in the order instances were first seen: an
//! instance is lowered once, after every instance seen before it.
//!
//! **Polymorphic recursion.** The lowering of one instance only asks for the
//! instances it calls; it lowers none of them in place. So a recursion that
//! runs through several instances is found by remembering, for each instance,
//! the one that first asked for it when both are of one cycle of forward
//! declarations (`lang.md` 2.8), and reading that chain back from the
//! instance being lowered. A call to an instance of a definition on the chain
//! whose `Type` argument strictly contains the one on the chain at the same
//! place is the error: going on would make a larger instance at every turn.
//!
//! **Names.** An instance is named `NAME` when it fixes nothing and `NAME.N`
//! otherwise, `N` its number in the order instances were first seen. The core
//! keeps no module, so two definitions may have one name; the second one seen
//! is then named `NAME.N` too. A name of the runtime IR is a letter or `_`
//! and then letters, digits and `_` (the text form), so [`rir_name`] writes
//! every other character as `_`, and puts a `_` in front of a name that would
//! start with a digit.

use std::collections::BTreeMap;

use lus_core::check::CheckInfo;
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::{CoreError, MAX_DEPTH};
use lus_core::eval::{Cx, Unfolding, close_body, eval, force, force_at_with, open_telescope};
use lus_core::ids::{GlobalId, Lvl, Mark, Name, Origin, TermId};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::store::TermStore;
use lus_core::term::{Range, Term};
use lus_core::value::{Env, Head, UnfoldHead, Value};

use super::erase::{Scope, captures, core_error, global_exists, internal, origin_of};
use super::types::TypeKeys;
use super::{ClosureKey, Instance, InstanceArg, LowerError, TypeKey};

/// One instance of the table.
struct Entry {
    instance: Instance,
    /// The instance that first asked for this one, when both are of one cycle
    /// of forward declarations.
    parent: Option<u32>,
}

/// The table of instances, the worklist, the stack of instances being
/// lowered, and the table of closed types their keys are made of.
pub struct Instances {
    table: BTreeMap<Instance, u32>,
    entries: Vec<Entry>,
    cursor: usize,
    stack: Vec<u32>,
    keys: TypeKeys,
    groups: Vec<u32>,
}

impl Instances {
    /// An empty table for the globals of `cx`, with the cycles of forward
    /// declarations found from which body mentions which global.
    pub fn new(cx: &Cx) -> Result<Instances, LowerError> {
        let groups = groups(cx).map_err(|error| core_error(Origin::CHECKER, error))?;
        Ok(Instances {
            table: BTreeMap::new(),
            entries: Vec::new(),
            cursor: 0,
            stack: Vec::new(),
            keys: TypeKeys::new(),
            groups,
        })
    }

    /// The closed types the keys of the instances are made of.
    pub fn keys(&self) -> &TypeKeys {
        &self.keys
    }

    /// The same, to intern more types.
    pub fn keys_mut(&mut self) -> &mut TypeKeys {
        &mut self.keys
    }

    /// The number of the cycle of forward declarations a global belongs to.
    /// A global in no cycle is a cycle of its own.
    pub fn group_of(&self, global: GlobalId) -> Option<u32> {
        self.groups.get(global.index() as usize).copied()
    }

    /// How many instances the table holds.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when it holds none.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The number of an instance, when the table holds it.
    pub fn number(&self, instance: &Instance) -> Option<u32> {
        self.table.get(instance).copied()
    }

    /// The instance of a number.
    pub fn instance(&self, number: u32) -> Option<&Instance> {
        self.entries
            .get(number as usize)
            .map(|entry| &entry.instance)
    }

    /// The instance of `global` that a call with these arguments asks for.
    /// `args` are the call's arguments evaluated in the caller's scope, one
    /// for each binder of the global's signature.
    ///
    /// A `Type` binder gives the key of its argument, which is closed at a
    /// closed instance. A parameter of function type at a runtime mark gives
    /// the closure of its argument (`lang.md` 5). Every other binder is
    /// `Plain`.
    pub fn instance_of(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        info: &CheckInfo,
        scope: &Scope,
        global: GlobalId,
        args: &[Value],
    ) -> Result<Instance, LowerError> {
        let decl = *cx.signature().global(global).ok_or(internal(
            Origin::CHECKER,
            "a global the signature does not hold",
        ))?;
        let origin = origin_of(cx, decl.ty);
        let fail = |error| core_error(origin, error);
        let ty = force(cx, eval(cx, &Env::empty(), decl.ty).map_err(fail)?).map_err(fail)?;
        let Value::Pi(closure) = ty else {
            if args.is_empty() {
                return Ok(Instance {
                    global,
                    args: Vec::new(),
                });
            }
            return Err(internal(origin, "a call of a global that takes nothing"));
        };
        let binders = open_telescope(cx, &closure, args, 0).map_err(fail)?;
        let mut out = Vec::with_capacity(binders.len());
        for (binder, arg) in binders.iter().zip(args.iter()) {
            let made = match force(cx, binder.ty.clone()).map_err(fail)? {
                Value::Sort(_) => InstanceArg::Type(self.type_key(cx, levels, arg, origin)?),
                Value::Pi(_) if binder.mark != Mark::Erased => {
                    InstanceArg::Closure(self.closure_key(cx, levels, info, scope, arg)?)
                }
                _ => InstanceArg::Plain,
            };
            out.push(made);
        }
        Ok(Instance { global, args: out })
    }

    /// The closure a function value is at runtime (`lang.md` 5): a lambda or
    /// a local function with runtime captures is its function and the type of
    /// each capture; a parameter passed on is the closure the instance gave
    /// it; anything else is one code address. The value is not unfolded, so a
    /// named function stays a name.
    pub fn closure_key(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        info: &CheckInfo,
        scope: &Scope,
        value: &Value,
    ) -> Result<ClosureKey, LowerError> {
        let fail = |error| core_error(Origin::CHECKER, error);
        let seen = force_at_with(cx, value.clone(), 0, Unfolding::No).map_err(fail)?;
        let (env, body, inner) = match &seen {
            Value::Lam(closure) => (
                closure.env.clone(),
                closure.body,
                cx.store().telescope_len(closure.telescope),
            ),
            Value::Unfold(UnfoldHead::Fix(id, env), spine, _)
            | Value::Rigid(Head::Fix(id, env), spine)
                if spine.is_empty() =>
            {
                let data = cx.store().fix_data(*id).ok_or(internal(
                    Origin::CHECKER,
                    "a local function the store does not hold",
                ))?;
                // The body stands under the parameters and the function itself.
                let inner = cx.store().telescope_len(data.telescope).saturating_add(1);
                (env.clone(), data.body, inner)
            }
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                return Ok(scope.closure(*level).cloned().unwrap_or(ClosureKey::Named));
            }
            _ => return Ok(ClosureKey::Named),
        };
        let origin = origin_of(cx, body);
        let found = captures(cx, info, scope, &env, body, inner)?;
        if found.is_empty() {
            return Ok(ClosureKey::Named);
        }
        let mut types = Vec::with_capacity(found.len());
        for level in found {
            let ty = scope
                .locals()
                .ty(level)
                .cloned()
                .ok_or(internal(origin, "a capture past its scope"))?;
            types.push(self.type_key(cx, levels, &ty, origin)?);
        }
        Ok(ClosureKey::Lambda {
            origin,
            captures: types,
        })
    }

    /// Takes an instance a call asks for: its number, new or known, and onto
    /// the worklist when it is new.
    ///
    /// Before that it is held against the instances being lowered and the
    /// chain of instances of their cycle that asked for them: one of the same
    /// definition whose `Type` argument is strictly inside the new one's at
    /// the same place is LUS6004, with `call` and the two instances.
    pub fn enter(&mut self, cx: &Cx, instance: Instance, call: Origin) -> Result<u32, LowerError> {
        self.check_recursion(cx, &instance, call)?;
        if let Some(number) = self.table.get(&instance) {
            return Ok(*number);
        }
        let number = u32::try_from(self.entries.len())
            .map_err(|_| internal(call, "more instances than a table holds"))?;
        let group = self.group_of(instance.global);
        let parent = self.stack.last().copied().filter(|top| {
            self.entries
                .get(*top as usize)
                .is_some_and(|entry| self.group_of(entry.instance.global) == group)
        });
        self.table.insert(instance.clone(), number);
        self.entries.push(Entry { instance, parent });
        Ok(number)
    }

    /// The next instance to lower, in the order they were first seen.
    // The worklist grows while it is read: lowering one instance enters
    // more. An `Iterator` would hold the table borrowed the whole time.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> Option<Instance> {
        let entry = self.entries.get(self.cursor)?;
        self.cursor = self.cursor.saturating_add(1);
        Some(entry.instance.clone())
    }

    /// Marks an instance of the table as being lowered.
    pub fn push_stack(&mut self, instance: &Instance) -> Result<(), LowerError> {
        let number = self.number(instance).ok_or(internal(
            Origin::CHECKER,
            "an instance the table does not hold",
        ))?;
        self.stack.push(number);
        Ok(())
    }

    /// Ends the lowering of the instance last pushed, and gives it.
    pub fn pop_stack(&mut self) -> Option<Instance> {
        let number = self.stack.pop()?;
        self.instance(number).cloned()
    }

    /// The name of an instance's function in the runtime IR, written by
    /// [`rir_name`]. An instance the table does not hold gets `NAME.?`.
    pub fn name(&self, cx: &Cx, names: &dyn Fn(Name) -> String, instance: &Instance) -> String {
        let base = global_text(cx, names, instance.global);
        let number = self.number(instance);
        let plain = instance.args.iter().all(|arg| *arg == InstanceArg::Plain);
        let shared = number.is_some_and(|number| {
            self.entries.iter().take(number as usize).any(|entry| {
                entry.instance.global != instance.global
                    && global_text(cx, names, entry.instance.global) == base
            })
        });
        let text = match number {
            Some(_) if plain && !shared => base,
            Some(number) => format!("{base}.{number}"),
            None => format!("{base}.?"),
        };
        rir_name(&text)
    }

    /// The key of a closed type, or an error of the compiler: at a closed
    /// instance every type argument and every capture's type is closed.
    fn type_key(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        ty: &Value,
        origin: Origin,
    ) -> Result<TypeKey, LowerError> {
        match self.keys.key(cx, levels, ty) {
            Ok(key) => Ok(key),
            Err(CoreError::Malformed) => {
                Err(internal(origin, "a type of an instance is not closed"))
            }
            Err(error) => Err(core_error(origin, error)),
        }
    }

    /// LUS6004: the new instance against every instance of its definition on
    /// the chains of the instances being lowered.
    fn check_recursion(&self, cx: &Cx, asked: &Instance, call: Origin) -> Result<(), LowerError> {
        let group = self.group_of(asked.global);
        for &top in self.stack.iter().rev() {
            let mut at = Some(top);
            let mut steps = 0usize;
            while let Some(number) = at {
                let Some(entry) = self.entries.get(number as usize) else {
                    break;
                };
                if self.group_of(entry.instance.global) != group {
                    break;
                }
                if entry.instance.global == asked.global
                    && self.larger(cx, asked, &entry.instance, call)?
                {
                    return Err(LowerError::PolymorphicRecursion {
                        call,
                        building: entry.instance.clone(),
                        asked: asked.clone(),
                    });
                }
                // A chain is at most as long as the table, since each link
                // points at an instance seen before.
                steps = steps.saturating_add(1);
                if steps > self.entries.len() {
                    break;
                }
                at = entry.parent;
            }
        }
        Ok(())
    }

    /// Whether some `Type` argument of `asked` strictly contains the argument
    /// of `stacked` at the same place.
    fn larger(
        &self,
        cx: &Cx,
        asked: &Instance,
        stacked: &Instance,
        call: Origin,
    ) -> Result<bool, LowerError> {
        for (new, old) in asked.args.iter().zip(stacked.args.iter()) {
            let (InstanceArg::Type(new), InstanceArg::Type(old)) = (new, old) else {
                continue;
            };
            if new == old {
                continue;
            }
            let (Some(big), Some(small)) = (self.keys.term(*new), self.keys.term(*old)) else {
                return Err(internal(call, "a type key of another table"));
            };
            if strictly_contains(cx.store(), big, small).map_err(|error| core_error(call, error))? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Checks that `main` is a definition of type `function (1 world: World) ->
/// World` (`lang.md` 5), or gives LUS6005.
///
/// `World` is found by its name, through `names`: a global called `World`
/// that is an `axiom` of type `Type`, as `effects.lus` declares it. The type
/// is compared by conversion, so an alias of it is the same type.
pub fn main_of(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    main: GlobalId,
) -> Result<(), LowerError> {
    let decl = *cx.signature().global(main).ok_or(internal(
        Origin::CHECKER,
        "a global the signature does not hold",
    ))?;
    let origin = origin_of(cx, decl.body.unwrap_or(decl.ty));
    let wrong = LowerError::WrongMain {
        origin,
        found: decl.ty,
    };
    if decl.kind != GlobalKind::Def || !global_exists(info, cx.signature(), main) {
        return Err(wrong);
    }
    let worlds = worlds(cx, names).map_err(|error| core_error(origin, error))?;
    if has_world_type(cx, levels, decl.ty, &worlds).map_err(|error| core_error(origin, error))? {
        Ok(())
    } else {
        Err(wrong)
    }
}

/// A name of the runtime IR for a text: every character that is not an ASCII
/// letter, a digit or `_` becomes `_`, and a `_` goes in front when the text
/// is empty or starts with a digit.
pub fn rir_name(text: &str) -> String {
    let mut out: String = text
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if out.chars().next().is_none_or(|c| c.is_ascii_digit()) {
        out.insert(0, '_');
    }
    out
}

// ---- main ----------------------------------------------------------------------

/// Every global called `World` that is an `axiom` of type `Type`.
fn worlds(cx: &Cx, names: &dyn Fn(Name) -> String) -> Result<Vec<GlobalId>, CoreError> {
    let mut out = Vec::new();
    for index in 0..cx.signature().global_count() {
        let id = GlobalId::new(index);
        let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
        if decl.kind != GlobalKind::Axiom || names(decl.name) != "World" {
            continue;
        }
        let ty = force(cx, eval(cx, &Env::empty(), decl.ty)?)?;
        if matches!(ty, Value::Sort(_)) {
            out.push(id);
        }
    }
    Ok(out)
}

/// Whether a closed type is `function (1 world: W) -> W` for one `W` of
/// `worlds`.
fn has_world_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    ty: TermId,
    worlds: &[GlobalId],
) -> Result<bool, CoreError> {
    let Value::Pi(closure) = force(cx, eval(cx, &Env::empty(), ty)?)? else {
        return Ok(false);
    };
    let param = Value::var(Lvl(0));
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    let [binder] = binders else {
        return Ok(false);
    };
    if binder.mark != Mark::One || binder.implicit {
        return Ok(false);
    }
    let open = open_telescope(cx, &closure, std::slice::from_ref(&param), 0)?;
    let Some(param_ty) = open.first().map(|binder| binder.ty.clone()) else {
        return Ok(false);
    };
    let result = close_body(cx, &closure, &[param], 0)?;
    for &world in worlds {
        let world = Value::Rigid(Head::Global(world), Vec::new());
        if same(cx, levels, Lvl(0), &param_ty, &world)?
            && same(cx, levels, Lvl(1), &result, &world)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether two values are one by conversion, with nothing solved.
fn same(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    one: &Value,
    other: &Value,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    Ok(convert(cx, levels, at, one, other, &mut NoSolving)?.is_equal())
}

/// The text of a global's name.
fn global_text(cx: &Cx, names: &dyn Fn(Name) -> String, global: GlobalId) -> String {
    match cx.signature().global(global) {
        Some(decl) => names(decl.name),
        None => "?".to_string(),
    }
}

// ---- the cycles ------------------------------------------------------------------

/// The cycle of forward declarations of each global, by `GlobalId`: the
/// strongly connected components of "the body of `a` mentions `b`"
/// (`lang.md` 2.8), numbered callees first.
fn groups(cx: &Cx) -> Result<Vec<u32>, CoreError> {
    let count = cx.signature().global_count() as usize;
    let mut edges = Vec::with_capacity(count);
    for index in 0..count {
        let id = GlobalId::new(u32::try_from(index).map_err(|_| CoreError::TooDeep)?);
        let body = cx.signature().global(id).ok_or(CoreError::BadId)?.body;
        edges.push(match body {
            Some(body) => mentions(cx.store(), body)?,
            None => Vec::new(),
        });
    }
    let mut out = vec![0u32; count];
    for (number, group) in components(count, &edges).iter().enumerate() {
        let number = u32::try_from(number).map_err(|_| CoreError::TooDeep)?;
        for &member in group {
            if let Some(slot) = out.get_mut(member) {
                *slot = number;
            }
        }
    }
    Ok(out)
}

/// The globals a term mentions, each once, in order of their ids.
fn mentions(store: &TermStore, root: TermId) -> Result<Vec<usize>, CoreError> {
    let mut seen = vec![false; store.term_count() as usize];
    let mut todo = vec![root];
    let mut out = Vec::new();
    while let Some(id) = todo.pop() {
        let Some(slot) = seen.get_mut(id.index() as usize) else {
            return Err(CoreError::BadId);
        };
        if *slot {
            continue;
        }
        *slot = true;
        let term = store.term(id).ok_or(CoreError::BadId)?;
        if let Term::Global(global) = term {
            out.push(global.index() as usize);
        }
        children(store, &term, &mut todo)?;
    }
    out.sort_unstable();
    out.dedup();
    Ok(out)
}

/// The terms one node holds, in the order they are written.
fn children(store: &TermStore, term: &Term, todo: &mut Vec<TermId>) -> Result<(), CoreError> {
    let telescope = |id, todo: &mut Vec<TermId>| -> Result<(), CoreError> {
        let binders = store.telescope(id).ok_or(CoreError::BadId)?;
        todo.extend(binders.iter().map(|binder| binder.ty));
        Ok(())
    };
    let terms = |range: Range<TermId>, todo: &mut Vec<TermId>| {
        todo.extend_from_slice(store.terms(range));
    };
    match *term {
        Term::Var(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(_)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Str(_) => {}
        Term::Pi(id, body) | Term::Lam(id, body) => {
            telescope(id, todo)?;
            todo.push(body);
        }
        Term::App(fun, args) => {
            todo.push(fun);
            terms(args, todo);
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            todo.extend([data.ty, data.value, data.body]);
        }
        Term::TupleTy(id, _) => telescope(id, todo)?,
        Term::Tuple(ty, fields) => {
            todo.push(ty);
            terms(fields, todo);
        }
        Term::Proj(base, _, _) => todo.push(base),
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            todo.extend([data.scrutinee, data.motive]);
            todo.extend(store.branches(data.branches).iter().map(|one| one.body));
            todo.extend(data.default);
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            telescope(data.telescope, todo)?;
            todo.extend([data.result, data.body]);
        }
        Term::Decided(id) => {
            let data = store.decided(id).ok_or(CoreError::BadId)?;
            todo.push(data.goal);
        }
        Term::Join(id) => {
            let data = store.join_data(id).ok_or(CoreError::BadId)?;
            todo.extend([data.record, data.ptr, data.state]);
            terms(data.perms, todo);
        }
    }
    Ok(())
}

/// The strongly connected components of a graph over `0..count`, callees
/// first. This is Tarjan's algorithm with a stack of its own, so thousands of
/// definitions never go deep on the machine stack.
fn components(count: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut index: Vec<Option<usize>> = vec![None; count];
    let mut low = vec![0usize; count];
    let mut on_stack = vec![false; count];
    let mut stack: Vec<usize> = Vec::new();
    let mut next = 0usize;
    let mut out = Vec::new();
    for start in 0..count {
        if index.get(start).copied().flatten().is_some() {
            continue;
        }
        let mut work: Vec<(usize, usize)> = vec![(start, 0)];
        open(
            start,
            &mut index,
            &mut low,
            &mut on_stack,
            &mut stack,
            &mut next,
        );
        while let Some((node, at)) = work.pop() {
            let neighbours = edges.get(node).map(Vec::as_slice).unwrap_or(&[]);
            if let Some(&to) = neighbours.get(at) {
                work.push((node, at.saturating_add(1)));
                match index.get(to).copied().flatten() {
                    None if to < count => {
                        open(
                            to,
                            &mut index,
                            &mut low,
                            &mut on_stack,
                            &mut stack,
                            &mut next,
                        );
                        work.push((to, 0));
                    }
                    None => {}
                    Some(number) if on_stack.get(to).copied().unwrap_or(false) => {
                        lower(&mut low, node, number);
                    }
                    Some(_) => {}
                }
                continue;
            }
            let node_low = low.get(node).copied().unwrap_or(0);
            if index.get(node).copied().flatten() == Some(node_low) {
                let mut group = Vec::new();
                while let Some(top) = stack.pop() {
                    if let Some(flag) = on_stack.get_mut(top) {
                        *flag = false;
                    }
                    group.push(top);
                    if top == node {
                        break;
                    }
                }
                group.sort_unstable();
                out.push(group);
            }
            if let Some(&(parent, _)) = work.last() {
                lower(&mut low, parent, node_low);
            }
        }
    }
    out
}

/// Gives a node its number and puts it on the stack of the walk above.
fn open(
    node: usize,
    index: &mut [Option<usize>],
    low: &mut [usize],
    on_stack: &mut [bool],
    stack: &mut Vec<usize>,
    next: &mut usize,
) {
    if let Some(slot) = index.get_mut(node) {
        *slot = Some(*next);
    }
    if let Some(slot) = low.get_mut(node) {
        *slot = *next;
    }
    if let Some(slot) = on_stack.get_mut(node) {
        *slot = true;
    }
    stack.push(node);
    *next = next.saturating_add(1);
}

/// Lowers the low link of a node to `value` when that is lower.
fn lower(low: &mut [usize], node: usize, value: usize) {
    if let Some(slot) = low.get_mut(node) {
        *slot = (*slot).min(value);
    }
}

// ---- subterms --------------------------------------------------------------------

/// Whether `small` is a strict subterm of `big`, both closed terms in normal
/// form: equal in structure to a term strictly inside `big`.
fn strictly_contains(store: &TermStore, big: TermId, small: TermId) -> Result<bool, CoreError> {
    let mut seen = vec![false; store.term_count() as usize];
    let first = store.term(big).ok_or(CoreError::BadId)?;
    let mut todo = Vec::new();
    children(store, &first, &mut todo)?;
    while let Some(id) = todo.pop() {
        let Some(slot) = seen.get_mut(id.index() as usize) else {
            return Err(CoreError::BadId);
        };
        if *slot {
            continue;
        }
        *slot = true;
        if same_term(store, id, small, 0)? {
            return Ok(true);
        }
        let term = store.term(id).ok_or(CoreError::BadId)?;
        children(store, &term, &mut todo)?;
    }
    Ok(false)
}

/// Whether two terms are the same in structure. The shapes a closed type in
/// normal form is made of are compared part by part; the rest only when they
/// are one node.
fn same_term(store: &TermStore, one: TermId, other: TermId, rec: u32) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    if one == other {
        return Ok(true);
    }
    let next = rec.saturating_add(1);
    let left = store.term(one).ok_or(CoreError::BadId)?;
    let right = store.term(other).ok_or(CoreError::BadId)?;
    Ok(match (left, right) {
        (Term::Var(a), Term::Var(b)) => a == b,
        (Term::Global(a), Term::Global(b)) => a == b,
        (Term::TypeCon(a), Term::TypeCon(b)) => a == b,
        (Term::Ctor(a), Term::Ctor(b)) => a == b,
        (Term::Sort(a), Term::Sort(b)) => a == b,
        (Term::U64(a), Term::U64(b)) => a == b,
        (Term::Nat(a), Term::Nat(b)) => store.nat(a) == store.nat(b),
        (Term::Str(a), Term::Str(b)) => store.str_bytes(a) == store.str_bytes(b),
        (Term::Pi(a, x), Term::Pi(b, y)) | (Term::Lam(a, x), Term::Lam(b, y)) => {
            same_binders(store, a, b, next)? && same_term(store, x, y, next)?
        }
        (Term::TupleTy(a, _), Term::TupleTy(b, _)) => same_binders(store, a, b, next)?,
        (Term::App(f, xs), Term::App(g, ys)) => {
            same_term(store, f, g, next)? && same_terms(store, xs, ys, next)?
        }
        (Term::Tuple(_, xs), Term::Tuple(_, ys)) => same_terms(store, xs, ys, next)?,
        (Term::Proj(x, i, _), Term::Proj(y, j, _)) => i == j && same_term(store, x, y, next)?,
        _ => false,
    })
}

/// Whether two telescopes have the same binders, mark and type.
fn same_binders(
    store: &TermStore,
    one: lus_core::ids::TelescopeId,
    other: lus_core::ids::TelescopeId,
    rec: u32,
) -> Result<bool, CoreError> {
    let left = store.telescope(one).ok_or(CoreError::BadId)?;
    let right = store.telescope(other).ok_or(CoreError::BadId)?;
    if left.len() != right.len() {
        return Ok(false);
    }
    for (a, b) in left.iter().zip(right.iter()) {
        if a.mark != b.mark || a.implicit != b.implicit || !same_term(store, a.ty, b.ty, rec)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether two runs of terms are the same, term by term.
fn same_terms(
    store: &TermStore,
    one: Range<TermId>,
    other: Range<TermId>,
    rec: u32,
) -> Result<bool, CoreError> {
    let left = store.terms(one);
    let right = store.terms(other);
    if left.len() != right.len() {
        return Ok(false);
    }
    for (a, b) in left.iter().zip(right.iter()) {
        if !same_term(store, *a, *b, rec)? {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_keeps_letters_digits_and_underscores() {
        assert_eq!(rir_name("new"), "new");
        assert_eq!(rir_name("new.3"), "new_3");
        assert_eq!(rir_name("Option(u64)"), "Option_u64_");
        assert_eq!(rir_name("3d"), "_3d");
        assert_eq!(rir_name(""), "_");
    }

    #[test]
    fn the_components_come_callees_first() {
        // 0 -> 1 -> 2 -> 1, and 3 alone.
        let edges = vec![vec![1], vec![2], vec![1], vec![]];
        let found = components(4, &edges);
        assert_eq!(found, vec![vec![1, 2], vec![0], vec![3]]);
    }

    #[test]
    fn an_edge_past_the_graph_is_left_out() {
        let edges = vec![vec![7]];
        assert_eq!(components(1, &edges), vec![vec![0]]);
    }
}
