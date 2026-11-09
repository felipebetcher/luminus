//! The types of a program, each interned to a [`TypeKey`].
//!
//! **A key folds the variables of its scope.** A type written in a body may
//! name variables of that body: `ArrayList(u64, items)`, or the family of a `cast`
//! built over the fields of a branch. Each such variable stands for an erased
//! value, and a layout cannot depend on an erased value (`lang.md` 5), so
//! the key replaces every one of them by one placeholder: the key is the type
//! under a single binder, the placeholder, at level [`PLACEHOLDER`].
//! `ArrayList(u64, items)` and `ArrayList(u64, other)` are then one key. A variable bound
//! inside the type, a binder of a function type or a field of a tuple type,
//! is not of the scope and stays.
//!
//! **Two types are one key when they are convertible**, which the kernel's
//! conversion decides on their values. Two that conversion cannot tell apart
//! within its limits are two keys: a key shares a layout and an instance, so
//! that is a copy and never a wrong one. The value is kept as the type was
//! written too, a call at its head not unfolded, so that a message and an
//! instance see `u8` where the source wrote it.
//!
//! **A variable of class `ghost` keeps its class.** The placeholder stands for
//! values of any type, so a type that is the placeholder is of unknown class,
//! which counts as `linear`. A variable whose sort is `ghost Type`, a branch field
//! `P: ghost Type` of an existential, is of class `ghost`, and everything of it is
//! erased (`lang.md` 1.3 rule 3). Before a type of such a scope is keyed or
//! laid out, each such variable is replaced by one closed type of class `ghost`,
//! `Type` itself (`lang.md` 1.3 rule 3): no layout reads it, so one stands
//! for all of them, and the class is kept. A family into `ghost Type` is
//! replaced by a function that gives `Type`. Both are values: nothing is
//! added to the store.
//!
//! **Larger** is read on the values, as `lang.md` 5 reads it for a type that
//! holds itself at a larger type: one list of keys is larger than another
//! when at every place it is the same key or strictly contains the other's
//! type, and at one place strictly contains it.

use std::collections::BTreeMap;

use lus_kernel::conv;
use lus_kernel::eval::{self, whnf};
use lus_kernel::level::Level;
use lus_kernel::value::Made;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Lvl, Name, Origin, TermId};
use lus_term::store::TermStore;
use lus_term::term::{Binder, Range, SortClass, Term, Written};

use super::LowerError;
use super::TypeKey;
use super::erase::internal;
use super::judge::{Closure, Context, Elim, Judge, Judged, Telescope, Value, ValueKind};

/// The level of the placeholder in the value of a key: the one variable a
/// key's value may mention. A scope that uses the value of a key holds the
/// placeholder at this level.
pub const PLACEHOLDER: Lvl = Lvl(0);

/// One interned type, under the one binder of the placeholder: unfolded at
/// its head, and as the caller wrote it.
///
/// The unfolded value is what is compared, so that `u8` and
/// `FixedInteger(.Unsigned, .Bits8)` are one key. The written value keeps the
/// call at the head as it is, `u8`: it is what an instance binds its type
/// parameter to, so that the types it asks for are written with it too.
struct Entry {
    value: Value,
    written: Value,
}

/// The table of keys, numbered in the order they were first seen, so that the
/// numbering does not depend on anything but the walk that asks.
#[derive(Default)]
pub struct TypeKeys {
    entries: Vec<Entry>,
}

impl TypeKeys {
    /// A table that holds no type.
    pub fn new() -> Self {
        TypeKeys {
            entries: Vec::new(),
        }
    }

    /// A type that stands in `cx`, with every variable of `cx` whose sort is
    /// `ghost Type`, or a family into `ghost Type`, replaced by one closed type
    /// of class `ghost` (see the module's header). A defined local is left as
    /// it is: its value is what a type sees. A context with no such variable
    /// gives the type back unchanged.
    pub fn close_erased(
        &mut self,
        judge: &mut Judge<'_>,
        cx: &Context,
        ty: &Value,
    ) -> Result<Value, LowerError> {
        let mut map = BTreeMap::new();
        for level in 0..cx.depth().0 {
            let at = Lvl(level);
            let Some(local) = cx.at_level(at) else {
                continue;
            };
            if local.definition.is_some() {
                continue;
            }
            let sort = local.ty.clone();
            if let Some(arities) = zero_sort_arities(judge, &sort, cx.depth())? {
                map.insert(at, stand_in(judge, &arities)?);
            }
        }
        if map.is_empty() {
            return Ok(ty.clone());
        }
        eval::substitute(judge, ty, &map).at(Origin::CHECKER)
    }

    /// The key of a type that stands under `depth` variables of its scope,
    /// every one of them folded into the placeholder: the one it already has
    /// when a convertible type was interned before. A type that names a
    /// variable past `depth` is no type of this scope, and an error of the
    /// compiler.
    pub fn key(
        &mut self,
        judge: &mut Judge<'_>,
        depth: Lvl,
        ty: &Value,
    ) -> Result<TypeKey, LowerError> {
        let origin = Origin::CHECKER;
        if ty.reach().context_end() > depth {
            return Err(internal(
                origin,
                "a type that names a variable past its scope",
            ));
        }
        let folded: BTreeMap<Lvl, Value> = (0..depth.0)
            .map(|level| (Lvl(level), Value::var(PLACEHOLDER)))
            .collect();
        let written = eval::substitute(judge, ty, &folded).at(origin)?;
        let value = whnf(judge, &written).at(origin)?;
        for (index, entry) in self.entries.iter().enumerate() {
            // A key shares a layout and an instance, and nothing else: two
            // types that conversion cannot tell apart within its limits are
            // two keys, a copy and never a wrong one. Such types differ in
            // what no layout reads, a fact that computes with large numbers.
            let same = match conv::conv(judge, Lvl(1), &entry.value, &value) {
                Ok(same) => same,
                Err(refusal) if refusal.why == lus_kernel::Why::Limit => false,
                Err(refusal) => return Err(super::judge::refused(origin, &refusal)),
            };
            if same {
                return Ok(TypeKey(number(index)?));
            }
        }
        let key = TypeKey(number(self.entries.len())?);
        self.entries.push(Entry { value, written });
        Ok(key)
    }

    /// The value of the type a key was given for, unfolded at its head, the
    /// placeholder at level [`PLACEHOLDER`], or `None` for a key of another
    /// table.
    pub fn value(&self, key: TypeKey) -> Option<&Value> {
        self.entry(key).map(|entry| &entry.value)
    }

    /// The same, as it was written: `u8`, which unfolds to the value.
    pub fn written(&self, key: TypeKey) -> Option<&Value> {
        self.entry(key).map(|entry| &entry.written)
    }

    /// How many types the table holds.
    pub fn len(&self) -> u32 {
        // The table never holds more than `u32::MAX` types, since `key`
        // refuses the one past it.
        u32::try_from(self.entries.len()).unwrap_or(u32::MAX)
    }

    /// True when it holds none.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Whether `new` is larger than `old`, place by place: at every place
    /// where both hold a key, the same key or a type that strictly contains
    /// the other's, and at one place strictly. A place where either holds no
    /// key is not compared. The old key is looked for both unfolded at its
    /// head and as it was written: an instance binds its parameter as it was
    /// written, so `Pair(u8)` holds the `u8` the source wrote.
    pub fn larger(
        &self,
        judge: &mut Judge<'_>,
        new: &[Option<TypeKey>],
        old: &[Option<TypeKey>],
    ) -> Result<bool, LowerError> {
        let mut strictly = false;
        for (new, old) in new.iter().zip(old.iter()) {
            let (Some(new), Some(old)) = (new, old) else {
                continue;
            };
            if new == old {
                continue;
            }
            let (Some(big), Some(small)) = (self.entry(*new), self.entry(*old)) else {
                return Err(internal(Origin::CHECKER, "a type key of another table"));
            };
            let (big, value, written) = (
                big.value.clone(),
                small.value.clone(),
                small.written.clone(),
            );
            let contains = strictly_contains(judge, &big, &value)?
                || (!written.same(&value) && strictly_contains(judge, &big, &written)?);
            if !contains {
                return Ok(false);
            }
            strictly = true;
        }
        Ok(strictly)
    }

    fn entry(&self, key: TypeKey) -> Option<&Entry> {
        self.entries.get(key.0 as usize)
    }
}

/// The closed type of class `ghost`, `Type`, or for a family of these
/// arities a function that gives it whatever it is applied to: a value made
/// of no term.
fn stand_in(judge: &mut Judge<'_>, arities: &[u32]) -> Result<Value, LowerError> {
    let origin = Origin::CHECKER;
    let mut made = Value::new(ValueKind::Sort(Level(0), SortClass::Any));
    for &arity in arities.iter().rev() {
        let first = eval::placeholders(judge, arity, origin).at(origin)?;
        let binders = (0..arity)
            .map(|_| Binder::new(Name(u32::MAX), TermId::new(u32::MAX), Written::None, false))
            .collect();
        let types = (0..arity)
            .map(|_| Value::new(ValueKind::Sort(Level(0), SortClass::Any)))
            .collect();
        let telescope = Telescope::of_made(Made {
            binders,
            first,
            types,
            some: false,
        });
        let body = Closure::Value {
            first,
            count: arity,
            value: made,
        };
        made = Value::new(ValueKind::Lam(telescope, body));
    }
    Ok(made)
}

/// The arities of the function types a type goes through before it ends in
/// `ghost Type`: empty for `ghost Type` itself, one for each layer of a family into
/// it, and `None` for any other type. Fresh variables start at `depth`.
fn zero_sort_arities(
    judge: &mut Judge<'_>,
    ty: &Value,
    depth: Lvl,
) -> Result<Option<Vec<u32>>, LowerError> {
    let origin = Origin::CHECKER;
    let mut current = whnf(judge, ty).at(origin)?;
    let mut depth = depth;
    let mut arities = Vec::new();
    for _ in 0..MAX_DEPTH {
        match current.kind() {
            ValueKind::Sort(_, SortClass::Zero) => return Ok(Some(arities)),
            ValueKind::Pi(telescope, closure, _) => {
                let arity = count(eval::binders(judge, telescope, origin).at(origin)?.len());
                let fresh = eval::fresh(depth, arity as usize);
                depth = Lvl(depth.0.saturating_add(arity));
                arities.push(arity);
                let body = eval::open(judge, closure, &fresh, origin).at(origin)?;
                current = whnf(judge, &body).at(origin)?;
            }
            _ => return Ok(None),
        }
    }
    Err(LowerError::TooDeep { origin })
}

/// Whether `small` stands strictly inside `big`: convertible with a part of
/// it, an argument of a type, a constructor or a call at any depth, read at
/// the one binder of the placeholder.
fn strictly_contains(
    judge: &mut Judge<'_>,
    big: &Value,
    small: &Value,
) -> Result<bool, LowerError> {
    let origin = Origin::CHECKER;
    let mut todo = parts(big);
    let mut seen = 0usize;
    while let Some(part) = todo.pop() {
        seen = seen.saturating_add(1);
        if seen > MAX_DEPTH as usize {
            return Err(LowerError::TooDeep { origin });
        }
        let part = whnf(judge, &part).at(origin)?;
        let same = match conv::conv(judge, Lvl(1), &part, small) {
            Ok(same) => same,
            Err(refusal) if refusal.why == lus_kernel::Why::Limit => false,
            Err(refusal) => return Err(super::judge::refused(origin, &refusal)),
        };
        if same {
            return Ok(true);
        }
        todo.extend(parts(&part));
    }
    Ok(false)
}

/// The values a type is made of, one layer down: the arguments of a type, a
/// constructor, a call or a variable, the parts of a tuple, the element and
/// the length of an array.
fn parts(value: &Value) -> Vec<Value> {
    let spine_args = |spine: &[Elim]| -> Vec<Value> {
        spine
            .iter()
            .flat_map(|elim| match elim {
                Elim::App(args) => args.to_vec(),
                _ => Vec::new(),
            })
            .collect()
    };
    match value.kind() {
        ValueKind::TypeCon(_, args, _) | ValueKind::Ctor(_, args, _) => args.to_vec(),
        ValueKind::Tuple(parts) => parts.to_vec(),
        ValueKind::Var(_, spine) | ValueKind::Global(_, spine, _) => spine_args(spine),
        ValueKind::Array(element, length) => vec![element.clone(), length.clone()],
        _ => Vec::new(),
    }
}

/// The number of the entry at `index`.
fn number(index: usize) -> Result<u32, LowerError> {
    u32::try_from(index).map_err(|_| LowerError::TooDeep {
        origin: Origin::CHECKER,
    })
}

// ---- the variables of a term -------------------------------------------------

/// The variables of the scope a term names, as levels, each once and in
/// order. The term stands under `depth` variables; a variable bound inside
/// the term is not one of them.
pub fn free_levels(judge: &Judge<'_>, term: TermId, depth: Lvl) -> Result<Vec<Lvl>, CoreError> {
    let mut found = Vec::new();
    free_in(judge, term, 0, &mut found, 0)?;
    let mut levels: Vec<Lvl> = found
        .into_iter()
        .filter_map(|outer| depth.0.checked_sub(outer)?.checked_sub(1).map(Lvl))
        .collect();
    levels.sort_unstable();
    levels.dedup();
    Ok(levels)
}

/// Gathers into `found` the index, past the `bound` binders inside the term,
/// of each variable the term names.
fn free_in(
    judge: &Judge<'_>,
    term: TermId,
    bound: u32,
    found: &mut Vec<u32>,
    rec: u32,
) -> Result<(), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let store = judge.store;
    let telescope = |id, bound: u32, found: &mut Vec<u32>| -> Result<u32, CoreError> {
        let binders = store.telescope(id).ok_or(CoreError::BadId)?;
        let mut inner = bound;
        for binder in binders {
            free_in(judge, binder.ty, inner, found, next)?;
            inner = inner.saturating_add(1);
        }
        Ok(inner)
    };
    let terms = |range: Range<TermId>, found: &mut Vec<u32>| -> Result<(), CoreError> {
        for one in store.terms(range) {
            free_in(judge, *one, bound, found, next)?;
        }
        Ok(())
    };
    match store.term(term).ok_or(CoreError::BadId)? {
        // No part of a form stands under a binder of the form.
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            for part in store.form_parts(form) {
                free_in(judge, part, bound, found, next)?;
            }
            Ok(())
        }
        Term::Array(elem, len) => {
            free_in(judge, elem, bound, found, next)?;
            free_in(judge, len, bound, found, next)
        }
        Term::List(elem, items) => {
            free_in(judge, elem, bound, found, next)?;
            terms(items, found)
        }
        Term::Repeat(elem, item, count) => {
            for one in [elem, item, count] {
                free_in(judge, one, bound, found, next)?;
            }
            Ok(())
        }
        // The term written and its value form name the same variables; both
        // are walked so that neither is missed.
        Term::Const(written, value) => {
            free_in(judge, written, bound, found, next)?;
            free_in(judge, value, bound, found, next)
        }
        Term::Cast(parts) | Term::Ap(parts) => terms(parts, found),
        Term::Var(ix) => {
            if let Some(outer) = ix.0.checked_sub(bound) {
                found.push(outer);
            }
            Ok(())
        }
        Term::Global(..)
        | Term::TypeCon(..)
        | Term::Ctor(..)
        | Term::Meta(_)
        | Term::MetaIn(..)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_)
        // A decided hole's goal is closed (`lus_term::term::DecidedData`).
        | Term::Decided(_) => Ok(()),
        Term::Pi(id, body, _) | Term::Lam(id, body) => {
            let inner = telescope(id, bound, found)?;
            free_in(judge, body, inner, found, next)
        }
        Term::TupleTy(id, _) => telescope(id, bound, found).map(|_| ()),
        Term::App(fun, args) => {
            free_in(judge, fun, bound, found, next)?;
            terms(args, found)
        }
        Term::Tuple(ty, fields) => {
            free_in(judge, ty, bound, found, next)?;
            terms(fields, found)
        }
        Term::Proj(base, _, _) => free_in(judge, base, bound, found, next),
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            free_in(judge, data.ty, bound, found, next)?;
            free_in(judge, data.value, bound, found, next)?;
            free_in(judge, data.body, bound.saturating_add(1), found, next)
        }
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            free_in(judge, data.scrutinee, bound, found, next)?;
            free_in(judge, data.motive, bound.saturating_add(1), found, next)?;
            // The cell of a `match` on an address stands where the `match`
            // does (`lang.md` 2.6).
            if let Some(place) = data.place {
                free_in(judge, place.at, bound, found, next)?;
                free_in(judge, place.access, bound, found, next)?;
            }
            for branch in store.branches(data.branches) {
                // A constructor's branch binds every field it declares; a
                // tuple's binds every field too, one name for each.
                let fields = match branch.ctor {
                    Some(ctor) => {
                        let decl = judge.signature.ctor(ctor).ok_or(CoreError::BadId)?;
                        store.telescope_len(decl.own_fields)
                    }
                    None => count(store.names(branch.names).len()),
                };
                // Its hypotheses stand under the fields, and the body under
                // both (`lang.md` 2.6).
                let inner = telescope(branch.hypotheses, bound.saturating_add(fields), found)?;
                free_in(judge, branch.body, inner, found, next)?;
            }
            match data.default {
                Some(body) => free_in(judge, body, bound, found, next),
                None => Ok(()),
            }
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let inner = telescope(data.telescope, bound, found)?;
            free_in(judge, data.result, inner, found, next)?;
            free_in(judge, data.body, inner.saturating_add(1), found, next)
        }
    }
}

/// A length as a `u32`. A term never has more binders than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

// ---- subterms --------------------------------------------------------------------

/// The terms one node holds, in the order they are written.
pub(crate) fn children(
    store: &TermStore,
    term: &Term,
    todo: &mut Vec<TermId>,
) -> Result<(), CoreError> {
    let telescope = |id, todo: &mut Vec<TermId>| -> Result<(), CoreError> {
        let binders = store.telescope(id).ok_or(CoreError::BadId)?;
        todo.extend(binders.iter().map(|binder| binder.ty));
        Ok(())
    };
    let terms = |range: Range<TermId>, todo: &mut Vec<TermId>| {
        todo.extend_from_slice(store.terms(range));
    };
    match *term {
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            todo.extend(store.form_parts(form));
        }
        Term::Array(elem, len) => todo.extend([elem, len]),
        Term::List(elem, items) => {
            todo.push(elem);
            terms(items, todo);
        }
        Term::Repeat(elem, item, count) => todo.extend([elem, item, count]),
        Term::Const(written, value) => todo.extend([written, value]),
        Term::Cast(parts) | Term::Ap(parts) => terms(parts, todo),
        Term::Var(_)
        | Term::Global(..)
        | Term::TypeCon(..)
        | Term::Ctor(..)
        | Term::Meta(_)
        | Term::MetaIn(..)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::Integer(..)
        | Term::Str(_) => {}
        Term::Pi(id, body, _) | Term::Lam(id, body) => {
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
            for branch in store.branches(data.branches) {
                telescope(branch.hypotheses, todo)?;
                todo.push(branch.body);
            }
            todo.extend(data.default);
            if let Some(place) = data.place {
                todo.extend([place.at, place.access]);
            }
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
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_core::testing::Prelude;
    use lus_kernel::Kernel;
    use lus_term::check::CheckInfo;
    use lus_term::ids::Mark;
    use lus_term::signature::GlobalKind;
    use lus_term::term::Unfold;

    use super::super::judge::Env;
    use super::super::shown::shown;

    /// The value, or a test that fails saying what the lowering said.
    fn ok<T, E: std::fmt::Debug>(result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("the lowering said: {error:?}"),
        }
    }

    /// The fixture with `u64`, `List(T)` and `Vec(T, xs: List(T))`, and the
    /// terms `u64`, `Natural`, `Vec(u64, nil)` and `Words`, an alias of
    /// `Vec(u64, nil)`.
    struct Fixture {
        p: Prelude,
        list: lus_term::ids::TypeConId,
        vec: lus_term::ids::TypeConId,
        u64_ty: TermId,
        vec_nil: TermId,
        alias: TermId,
    }

    fn fixture() -> Fixture {
        let mut p = Prelude::new(true);
        let sort = p.b.sort();
        let u64_global =
            p.b.declare_global("u64", sort, None, Unfold::Transparent, GlobalKind::Extern);
        let u64_ty = p.b.global(u64_global);

        // List = type List(T: Type) { nil; cons(free head: T, free tail: List(T)); };
        let sort = p.b.sort();
        let t = p.b.erased("T", sort);
        let list = p.b.declare_type("List", &[t], &[]);
        let nil = p.b.declare_ctor(list, "nil", &[], &[]);
        let head_ty = p.b.var(0);
        let head = p.b.binder(Mark::Many, "head", head_ty);
        let list_head = p.b.type_con(list);
        let t_var = p.b.var(1);
        let tail_ty = p.b.app(list_head, &[t_var]);
        let tail = p.b.binder(Mark::Many, "tail", tail_ty);
        p.b.declare_ctor(list, "cons", &[head, tail], &[]);

        // Vec = type Vec(T: Type)(xs: List(T)) { }; the indices stand under T.
        let sort = p.b.sort();
        let t = p.b.erased("T", sort);
        let list_head = p.b.type_con(list);
        let t_var = p.b.var(0);
        let xs_ty = p.b.app(list_head, &[t_var]);
        let xs = p.b.erased("xs", xs_ty);
        let vec = p.b.declare_type("Vec", &[t], &[xs]);

        let vec_nil = vec_of_nil(&mut p, vec, nil, u64_ty);
        let body = vec_of_nil(&mut p, vec, nil, u64_ty);
        let sort = p.b.sort();
        let words = p.b.define("Words", sort, body);
        let alias = p.b.global(words);
        Fixture {
            p,
            list,
            vec,
            u64_ty,
            vec_nil,
            alias,
        }
    }

    /// `Vec(u64, nil)`, with the parameter of `nil` written out.
    fn vec_of_nil(
        p: &mut Prelude,
        vec: lus_term::ids::TypeConId,
        nil: lus_term::ids::CtorId,
        u64_ty: TermId,
    ) -> TermId {
        let nil_head = p.b.ctor(nil);
        let nil_term = p.b.app(nil_head, &[u64_ty]);
        let vec_head = p.b.type_con(vec);
        p.b.app(vec_head, &[u64_ty, nil_term])
    }

    /// The value of a closed term of the fixture.
    fn value_of(judge: &mut Judge<'_>, term: TermId) -> Value {
        ok(eval::eval(judge, &Env::new(), term))
    }

    /// The text of a key's value as it was written, the placeholder `_`.
    fn text(judge: &mut Judge<'_>, p: &Prelude, keys: &TypeKeys, key: TypeKey) -> String {
        let written = keys.written(key).cloned();
        written.map_or_else(
            || "?".to_string(),
            |value| shown(judge, &|name| p.b.text(name), &[], &value),
        )
    }

    #[test]
    fn one_type_twice_is_one_key() {
        let f = fixture();
        let info = CheckInfo::default();
        let mut judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        let mut keys = TypeKeys::new();
        let first = value_of(&mut judge, f.u64_ty);
        let second = value_of(&mut judge, f.u64_ty);
        let a = ok(keys.key(&mut judge, Lvl(0), &first));
        let b = ok(keys.key(&mut judge, Lvl(0), &second));
        assert_eq!(a, b);
        assert_eq!(a.index(), 0);
        assert_eq!(keys.len(), 1);
        assert_eq!(text(&mut judge, &f.p, &keys, a), "u64");
    }

    #[test]
    fn a_type_through_an_alias_is_the_same_key() {
        let f = fixture();
        let info = CheckInfo::default();
        let mut judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        let mut keys = TypeKeys::new();
        let written = value_of(&mut judge, f.vec_nil);
        let aliased = value_of(&mut judge, f.alias);
        let a = ok(keys.key(&mut judge, Lvl(0), &written));
        let b = ok(keys.key(&mut judge, Lvl(0), &aliased));
        assert_eq!(a, b);
        assert_eq!(keys.len(), 1);
        assert_eq!(text(&mut judge, &f.p, &keys, a), "Vec(u64, .nil)");
    }

    #[test]
    fn different_types_are_different_keys_in_the_order_seen() {
        let f = fixture();
        let nat = f.p.nat_ty;
        let info = CheckInfo::default();
        let mut judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        let mut keys = TypeKeys::new();
        let nat_value = value_of(&mut judge, nat);
        let u64_value = value_of(&mut judge, f.u64_ty);
        let a = ok(keys.key(&mut judge, Lvl(0), &u64_value));
        let b = ok(keys.key(&mut judge, Lvl(0), &nat_value));
        assert_ne!(a, b);
        assert_eq!((a.index(), b.index()), (0, 1));
        assert!(keys.value(b).is_some());
        assert_eq!(text(&mut judge, &f.p, &keys, b), "Natural");
    }

    #[test]
    fn a_type_with_a_variable_past_its_scope_is_refused() {
        let f = fixture();
        let info = CheckInfo::default();
        let mut judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        let mut keys = TypeKeys::new();
        let free = Value::var(Lvl(0));
        assert!(matches!(
            keys.key(&mut judge, Lvl(0), &free),
            Err(LowerError::Internal { .. })
        ));
        assert!(keys.is_empty());
    }

    #[test]
    fn the_variables_of_the_scope_are_one_placeholder() {
        let mut f = fixture();
        let vec = f.vec;
        // `Vec(u64, items)` and `Vec(u64, other)`, two variables of a scope
        // of three, and `Vec(u64, items)` again in a scope of five.
        let u64_ty = f.u64_ty;
        let vec_head = f.p.b.type_con(vec);
        let var = f.p.b.var(0);
        let at = f.p.b.app(vec_head, &[u64_ty, var]);
        let info = CheckInfo::default();
        let mut judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        let mut keys = TypeKeys::new();
        let mut under = |judge: &mut Judge<'_>, level: u32| {
            ok(eval::eval(
                judge,
                &Env::new().extend(&[Value::var(Lvl(level))]),
                at,
            ))
        };
        let items = under(&mut judge, 1);
        let other = under(&mut judge, 2);
        let deeper = under(&mut judge, 4);
        let items = ok(keys.key(&mut judge, Lvl(3), &items));
        let other = ok(keys.key(&mut judge, Lvl(3), &other));
        let deeper = ok(keys.key(&mut judge, Lvl(5), &deeper));
        assert_eq!(items, other);
        assert_eq!(items, deeper);
        let closed = value_of(&mut judge, f.vec_nil);
        let nil = ok(keys.key(&mut judge, Lvl(3), &closed));
        assert_ne!(items, nil);
        assert_eq!(keys.len(), 2);
        assert_eq!(text(&mut judge, &f.p, &keys, items), "Vec(u64, _)");
        let _ = vec;
    }

    #[test]
    fn a_variable_bound_inside_the_type_stays() {
        let mut f = fixture();
        // `function (x: u64) -> Vec(u64, x)` is not `function (x: u64) ->
        // Vec(u64, y)` for a `y` of the scope.
        let u64_ty = f.u64_ty;
        let x = f.p.b.binder(Mark::Many, "x", u64_ty);
        let vec_head = f.p.b.type_con(f.vec);
        let bound = f.p.b.var(0);
        let own = f.p.b.app(vec_head, &[u64_ty, bound]);
        let own = f.p.b.pi(&[x], own);
        let x = f.p.b.binder(Mark::Many, "x", u64_ty);
        let vec_head = f.p.b.type_con(f.vec);
        let outer = f.p.b.var(1);
        let scoped = f.p.b.app(vec_head, &[u64_ty, outer]);
        let scoped = f.p.b.pi(&[x], scoped);
        let info = CheckInfo::default();
        let mut judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        let mut keys = TypeKeys::new();
        let scope = Env::new().extend(&[Value::var(Lvl(0))]);
        let own = ok(eval::eval(&mut judge, &scope, own));
        let scoped = ok(eval::eval(&mut judge, &scope, scoped));
        let a = ok(keys.key(&mut judge, Lvl(1), &own));
        let b = ok(keys.key(&mut judge, Lvl(1), &scoped));
        assert_ne!(a, b);
    }

    #[test]
    fn a_list_of_keys_is_larger_place_by_place() {
        let mut f = fixture();
        let list_head = f.p.b.type_con(f.list);
        let u64_ty = f.u64_ty;
        let list_u64 = f.p.b.app(list_head, &[u64_ty]);
        let array = {
            let two = f.p.b.nat_lit(2);
            f.p.b.array(list_u64, two)
        };
        let nat = f.p.nat_ty;
        let info = CheckInfo::default();
        let mut judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        let mut keys = TypeKeys::new();
        let mut key = |judge: &mut Judge<'_>, term| {
            let value = value_of(judge, term);
            ok(keys.key(judge, Lvl(0), &value))
        };
        let word = Some(key(&mut judge, u64_ty));
        let list = Some(key(&mut judge, list_u64));
        let number = Some(key(&mut judge, nat));
        let array = Some(key(&mut judge, array));
        let mut larger = |new: &[Option<TypeKey>], old: &[Option<TypeKey>]| {
            ok(keys.larger(&mut judge, new, old))
        };
        assert!(larger(&[list], &[word]));
        assert!(!larger(&[word], &[list]));
        assert!(!larger(&[word], &[word]));
        assert!(larger(&[list, number], &[word, number]));
        // An array contains its element.
        assert!(larger(&[array], &[list]));
        assert!(!larger(&[list], &[array]));
        // A swap is not larger, and neither is growth at one place with a
        // change at another.
        assert!(!larger(&[number, word], &[word, number]));
        assert!(!larger(&[list, number], &[word, word]));
        assert!(larger(&[list, None], &[word, number]));
    }

    #[test]
    fn the_variables_of_a_term_are_found_past_its_binders() {
        let mut f = fixture();
        // Under three variables: `function (x: u64) -> Vec(#1, x)`, where
        // `#1` is the variable at level 1 of the scope.
        let u64_ty = f.u64_ty;
        let x = f.p.b.binder(Mark::Many, "x", u64_ty);
        let vec_head = f.p.b.type_con(f.vec);
        let outer = f.p.b.var(2);
        let bound = f.p.b.var(0);
        let body = f.p.b.app(vec_head, &[outer, bound]);
        let term = f.p.b.pi(&[x], body);
        let info = CheckInfo::default();
        let judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        assert_eq!(free_levels(&judge, term, Lvl(3)), Ok(vec![Lvl(1)]));
        assert_eq!(free_levels(&judge, u64_ty, Lvl(3)), Ok(vec![]));
    }

    #[test]
    fn the_variables_of_an_array_type_are_found_in_its_length() {
        let mut f = fixture();
        // Under three variables `n`, `p` and `i`: `Array(u64, n)`.
        let u64_ty = f.u64_ty;
        let n = f.p.b.var(2);
        let array = f.p.b.array(u64_ty, n);
        let info = CheckInfo::default();
        let judge = Kernel::new(&f.p.b.store, &f.p.b.signature, &info);
        assert_eq!(free_levels(&judge, array, Lvl(3)), Ok(vec![Lvl(0)]));
    }

    #[test]
    fn a_key_of_another_table_has_nothing() {
        let keys = TypeKeys::new();
        assert!(keys.value(TypeKey(3)).is_none());
        assert!(keys.written(TypeKey(3)).is_none());
    }
}
