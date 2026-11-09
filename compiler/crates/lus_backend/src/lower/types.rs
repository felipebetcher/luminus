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
//! **Two types are one key when they are convertible**, which conversion
//! decides on their values. Two that conversion cannot tell apart within its
//! limits are two keys: a key shares a layout and an instance, so that is a
//! copy and never a wrong one. The type is quoted without unfolding any call,
//! so a stuck call of a recursive definition (`half(natural(x))`) stays as it
//! was written and the key always ends. The printed text is kept only for
//! messages: two types can print alike and differ, or print apart and be
//! convertible, so it is never what decides.
//!
//! **A variable of class `ghost` keeps its class.** The placeholder stands for
//! values of any type, so a type that is the placeholder is of unknown class,
//! which counts as `linear`. A variable whose sort is `ghost Type`, a branch field
//! `P: ghost Type` of an existential, is of class `ghost`, and everything of it is
//! erased (`lang.md` 1.3 rule 3). Before a type of such a scope is keyed or
//! laid out, each such variable is replaced by one closed type of class `ghost`,
//! `ghost function (T: Type) -> T` (`lang.md` 2.5): no layout reads it, so one
//! stands for all of them, and the class is kept. A family into `ghost Type` is
//! replaced by a function that gives that type.
//!
//! **Larger** is read on the quoted terms, as `lang.md` 5 reads it for a
//! type that holds itself at a larger type: one list of keys is larger than
//! another when at every place it is the same key or strictly contains the
//! other's term, and at one place strictly contains it.

use lus_core::check::typing::Locals;
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::eval::{Cx, close_body, eval, force};
use lus_core::level::LevelGraph;
use lus_core::print::print_term;
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::{Env, UnfoldHead, Value};
use lus_core::zonk::has_unsolved_meta;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Ix, Lvl, Name, Origin, TermId};
use lus_term::store::TermStore;
use lus_term::term::{Binder, PiClass, Range, SortClass, Term, Written};

use super::TypeKey;

/// The level of the placeholder in the value of a key: the one variable a
/// key's value may mention. A scope that uses the value of a key holds the
/// placeholder at this level.
pub const PLACEHOLDER: Lvl = Lvl(0);

/// How many calls one comparison of two keys may evaluate before the two are
/// taken as different keys. A limit of the compiler, as the depth is; past
/// it the cost is a copy of an instance, never a wrong one.
const MOST_WORK: u64 = 100_000;

/// One interned type: its value and its term, both under the one binder of
/// the placeholder, and the same as the caller wrote it.
///
/// The term is quoted from the type unfolded at its head, so that `u8` and
/// `FixedInteger(.Unsigned, .Bits8)` read alike to [`TypeKeys::larger`]. The written
/// form keeps the call at the head as it is, `u8`: it is what a message
/// shows, and what an instance binds its type parameter to, so that the
/// types it asks for are written with it too.
struct Entry<'r> {
    value: Value<'r>,
    term: TermId,
    written: Value<'r>,
    written_term: TermId,
}

/// The table of keys, numbered in the order they were first seen, so that the
/// numbering does not depend on anything but the walk that asks.
#[derive(Default)]
pub struct TypeKeys<'r> {
    entries: Vec<Entry<'r>>,
    /// The closed type of class `ghost` that a variable of class `ghost` is replaced
    /// by, made the first time one is met.
    erased: Option<TermId>,
}

impl<'r> TypeKeys<'r> {
    /// A table that holds no type.
    pub fn new() -> Self {
        TypeKeys {
            entries: Vec::new(),
            erased: None,
        }
    }

    /// A type that stands under the binders of `locals` and then under
    /// variables up to `depth`, with every variable of `locals` whose sort
    /// is `ghost Type`, or a family into `ghost Type`, replaced by one closed type
    /// of class `ghost` (see the module's header). A defined binder is left as
    /// it is: its value is what a type sees. A scope with no such variable
    /// gives the type back unchanged.
    pub fn close_erased(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        locals: &Locals<'r>,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<Value<'r>, CoreError> {
        let outer = locals.depth().0;
        let mut stand_ins: Vec<Option<Value>> = Vec::new();
        for level in 0..outer {
            let at = Lvl(level);
            let found = match (locals.ty(at), locals.definition(at)) {
                (Some(sort), None) => match zero_sort_arities(cx, sort, locals.depth())? {
                    Some(arities) => Some(self.stand_in(cx, levels, &arities)?),
                    None => None,
                },
                _ => None,
            };
            stand_ins.push(found);
        }
        if stand_ins.iter().all(Option::is_none) {
            return Ok(*ty);
        }
        let forced = force(cx, *ty)?;
        let written = quote(cx, depth, &forced, QuoteMode::Folded)?;
        let mut env = Env::empty();
        for level in 0..depth.0 {
            let value = match stand_ins.get(level as usize) {
                Some(Some(stand_in)) => *stand_in,
                Some(None) => {
                    let ix = Ix(outer.saturating_sub(level).saturating_sub(1));
                    locals
                        .env()
                        .lookup(ix)
                        .cloned()
                        .unwrap_or(Value::var(Lvl(level)))
                }
                None => Value::var(Lvl(level)),
            };
            env = env.push(cx.region(), value);
        }
        eval(cx, &env, written)
    }

    /// The closed type of class `ghost`, or for a family of these arities a
    /// function that gives it whatever it is applied to.
    fn stand_in(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        arities: &[u32],
    ) -> Result<Value<'r>, CoreError> {
        let erased = match self.erased {
            Some(term) => term,
            None => {
                let level = levels.fresh();
                let store = cx.store_mut();
                let sort = store.add(Term::Sort(level, SortClass::Any), Origin::CHECKER);
                // The printer has no text for this name and writes `_`.
                let binder = Binder::new(Name(u32::MAX), sort, Written::None, false);
                let telescope = store.add_telescope(&[binder]);
                let var = store.add(Term::Var(Ix(0)), Origin::CHECKER);
                let term = store.add(Term::Pi(telescope, var, PiClass::Zero), Origin::CHECKER);
                self.erased = Some(term);
                term
            }
        };
        let mut term = erased;
        for arity in arities.iter().rev() {
            let binders: Vec<Binder> = (0..*arity)
                .map(|_| Binder::new(Name(u32::MAX), erased, Written::None, false))
                .collect();
            let store = cx.store_mut();
            let telescope = store.add_telescope(&binders);
            term = store.add(Term::Lam(telescope, term), Origin::CHECKER);
        }
        eval(cx, &Env::empty(), term)
    }

    /// The key of a type that stands under `depth` variables of its scope,
    /// every one of them folded into the placeholder: the one it already has
    /// when a convertible type was interned before. A type with an unsolved
    /// unknown, or with a variable past `depth`, is `CoreError::Malformed`.
    pub fn key(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> Result<TypeKey, CoreError> {
        let forced = force(cx, *ty)?;
        // A variable at or past `depth` has no index at this depth, so
        // quoting refuses it with `BadId`: the type is not of this scope.
        let quoted =
            |cx: &mut Cx<'r>, value: &Value<'r>| match quote(cx, depth, value, QuoteMode::Folded) {
                Err(CoreError::BadId) => Err(CoreError::Malformed),
                other => other,
            };
        let written = quoted(cx, &forced)?;
        if has_unsolved_meta(cx, written).is_some() {
            return Err(CoreError::Malformed);
        }
        // Only a call of a global is kept at the head: a global has no
        // environment of its own, so the call reads the same under the
        // placeholder as what it unfolds to.
        let as_written = match ty {
            Value::Unfold(UnfoldHead::Global(..), ..) => quoted(cx, ty)?,
            _ => written,
        };
        // The placeholder is a variable nothing defines. A local definition
        // of the caller's branch could name its level, so none is in force
        // while the key is made and compared.
        let saved = cx.save_defs();
        cx.truncate_defs(0);
        let found = self.intern(cx, levels, depth, (written, as_written));
        cx.swap_defs(saved);
        found
    }

    /// The key of a quoted type, unfolded at its head and as it was written,
    /// every variable of the scope read as the placeholder.
    fn intern(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        depth: Lvl,
        (unfolded, as_written): (TermId, TermId),
    ) -> Result<TypeKey, CoreError> {
        let folded =
            Env::empty().extend(cx.region(), (0..depth.0).map(|_| Value::var(PLACEHOLDER)));
        let value = eval(cx, &folded, unfolded)?;
        let term = quote(cx, Lvl(1), &value, QuoteMode::Folded)?;
        let at = ConvAt {
            depth: Lvl(1),
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        for (index, entry) in self.entries.iter().enumerate() {
            // A key shares a layout and an instance, and nothing else: two
            // types that conversion cannot tell apart within its limits are
            // two keys, a copy and never a wrong one. Such types differ in
            // what no layout reads, a fact that computes with large numbers.
            // Depth alone does not end such a comparison: a definition that
            // calls itself twice at each step is shallow and never ends, so
            // each comparison has its own work too.
            let allowed = cx.work_left().min(MOST_WORK);
            let before = cx.set_work(allowed);
            let compared = convert(cx, levels, at, &entry.value, &value, &mut NoSolving);
            let spent = allowed.saturating_sub(cx.work_left());
            cx.set_work(match before {
                u64::MAX => u64::MAX,
                left => left.saturating_sub(spent),
            });
            let answer = match compared {
                Ok(answer) => answer.is_equal(),
                Err(CoreError::TooDeep) => false,
                Err(error) => return Err(error),
            };
            if answer {
                return Ok(TypeKey(number(index)?));
            }
        }
        let key = TypeKey(number(self.entries.len())?);
        let (written, written_term) = match as_written == unfolded {
            true => (value, term),
            false => {
                let written = eval(cx, &folded, as_written)?;
                let written_term = quote(cx, Lvl(1), &written, QuoteMode::Folded)?;
                (written, written_term)
            }
        };
        self.entries.push(Entry {
            value,
            term,
            written,
            written_term,
        });
        Ok(key)
    }

    /// The value of the type a key was given for, the placeholder at level
    /// [`PLACEHOLDER`], or `None` for a key of another table.
    pub fn value(&self, key: TypeKey) -> Option<&Value<'r>> {
        self.entry(key).map(|entry| &entry.value)
    }

    /// The same, as it was written: `u8`, glued to what it unfolds to.
    pub fn written(&self, key: TypeKey) -> Option<&Value<'r>> {
        self.entry(key).map(|entry| &entry.written)
    }

    /// The type of a key as a term under the one binder of the placeholder.
    pub fn term(&self, key: TypeKey) -> Option<TermId> {
        self.entry(key).map(|entry| entry.term)
    }

    /// The type of a key in the surface syntax, as it was written, `u8` and
    /// not what it unfolds to, the placeholder written `#0`. `names` gives
    /// the text of a name, which the core does not hold. A key of another
    /// table gives `?`.
    pub fn text(&self, cx: &Cx<'r>, names: &dyn Fn(Name) -> String, key: TypeKey) -> String {
        match self.entry(key) {
            Some(entry) => print_term(cx.store(), cx.signature(), names, entry.written_term),
            None => "?".to_string(),
        }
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
    /// where both hold a key, the same key or a term that strictly contains
    /// the other's, and at one place strictly. A place where either holds no
    /// key is not compared. The old key is looked for both unfolded at its
    /// head and as it was written: an instance binds its parameter as it was
    /// written, so `Pair(u8)` holds the `u8` the source wrote.
    pub fn larger(
        &self,
        cx: &Cx<'r>,
        new: &[Option<TypeKey>],
        old: &[Option<TypeKey>],
    ) -> Result<bool, CoreError> {
        let mut strictly = false;
        for (new, old) in new.iter().zip(old.iter()) {
            let (Some(new), Some(old)) = (new, old) else {
                continue;
            };
            if new == old {
                continue;
            }
            let (Some(big), Some(small)) = (self.term(*new), self.entry(*old)) else {
                return Err(CoreError::BadId);
            };
            let contains = strictly_contains(cx.store(), big, small.term)?
                || (small.written_term != small.term
                    && strictly_contains(cx.store(), big, small.written_term)?);
            if !contains {
                return Ok(false);
            }
            strictly = true;
        }
        Ok(strictly)
    }

    fn entry(&self, key: TypeKey) -> Option<&Entry<'r>> {
        self.entries.get(key.0 as usize)
    }
}

/// The arities of the function types a type goes through before it ends in
/// `ghost Type`: empty for `ghost Type` itself, one for each layer of a family into
/// it, and `None` for any other type. Fresh variables start at `depth`.
fn zero_sort_arities<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    depth: Lvl,
) -> Result<Option<Vec<u32>>, CoreError> {
    let mut current = force(cx, *ty)?;
    let mut depth = depth;
    let mut arities = Vec::new();
    for _ in 0..MAX_DEPTH {
        match current {
            Value::Sort(_, SortClass::Zero) => return Ok(Some(arities)),
            Value::Pi(closure, _) => {
                let arity = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..arity)
                    .map(|place| Value::var(Lvl(depth.0.saturating_add(place))))
                    .collect();
                depth = Lvl(depth.0.saturating_add(arity));
                arities.push(arity);
                current = force(cx, close_body(cx, &closure, &fresh, 0)?)?;
            }
            _ => return Ok(None),
        }
    }
    Err(CoreError::TooDeep)
}

/// The number of the entry at `index`.
fn number(index: usize) -> Result<u32, CoreError> {
    u32::try_from(index).map_err(|_| CoreError::TooDeep)
}

// ---- the variables of a term -------------------------------------------------

/// The variables of the scope a term names, as levels, each once and in
/// order. The term stands under `depth` variables; a variable bound inside
/// the term is not one of them.
pub fn free_levels<'r>(cx: &Cx<'r>, term: TermId, depth: Lvl) -> Result<Vec<Lvl>, CoreError> {
    let mut found = Vec::new();
    free_in(cx, term, 0, &mut found, 0)?;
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
fn free_in<'r>(
    cx: &Cx<'r>,
    term: TermId,
    bound: u32,
    found: &mut Vec<u32>,
    rec: u32,
) -> Result<(), CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    let store = cx.store();
    let telescope = |id, bound: u32, found: &mut Vec<u32>| -> Result<u32, CoreError> {
        let binders = store.telescope(id).ok_or(CoreError::BadId)?;
        let mut inner = bound;
        for binder in binders {
            free_in(cx, binder.ty, inner, found, next)?;
            inner = inner.saturating_add(1);
        }
        Ok(inner)
    };
    let terms = |range: Range<TermId>, found: &mut Vec<u32>| -> Result<(), CoreError> {
        for one in store.terms(range) {
            free_in(cx, *one, bound, found, next)?;
        }
        Ok(())
    };
    match store.term(term).ok_or(CoreError::BadId)? {
        // No part of a form stands under a binder of the form.
        Term::Form(id) => {
            let form = store.form(id).ok_or(CoreError::BadId)?;
            for part in store.form_parts(form) {
                free_in(cx, part, bound, found, next)?;
            }
            Ok(())
        }
        Term::Array(elem, len) => {
            free_in(cx, elem, bound, found, next)?;
            free_in(cx, len, bound, found, next)
        }
        Term::List(elem, items) => {
            free_in(cx, elem, bound, found, next)?;
            terms(items, found)
        }
        Term::Repeat(elem, item, count) => {
            for one in [elem, item, count] {
                free_in(cx, one, bound, found, next)?;
            }
            Ok(())
        }
        // The term written and its value form name the same variables; both
        // are walked so that neither is missed.
        Term::Const(written, value) => {
            free_in(cx, written, bound, found, next)?;
            free_in(cx, value, bound, found, next)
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
            free_in(cx, body, inner, found, next)
        }
        Term::TupleTy(id, _) => telescope(id, bound, found).map(|_| ()),
        Term::App(fun, args) => {
            free_in(cx, fun, bound, found, next)?;
            terms(args, found)
        }
        Term::Tuple(ty, fields) => {
            free_in(cx, ty, bound, found, next)?;
            terms(fields, found)
        }
        Term::Proj(base, _, _) => free_in(cx, base, bound, found, next),
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            free_in(cx, data.ty, bound, found, next)?;
            free_in(cx, data.value, bound, found, next)?;
            free_in(cx, data.body, bound.saturating_add(1), found, next)
        }
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            free_in(cx, data.scrutinee, bound, found, next)?;
            free_in(cx, data.motive, bound.saturating_add(1), found, next)?;
            // The cell of a `match` on an address stands where the `match`
            // does (`lang.md` 2.6).
            if let Some(place) = data.place {
                free_in(cx, place.at, bound, found, next)?;
                free_in(cx, place.access, bound, found, next)?;
            }
            for branch in store.branches(data.branches) {
                // A constructor's branch binds every field it declares; a
                // tuple's binds every field too, one name for each.
                let fields = match branch.ctor {
                    Some(ctor) => {
                        let decl = cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
                        store.telescope_len(decl.own_fields)
                    }
                    None => count(store.names(branch.names).len()),
                };
                // Its hypotheses stand under the fields, and the body under
                // both (`lang.md` 2.6).
                let inner = telescope(branch.hypotheses, bound.saturating_add(fields), found)?;
                free_in(cx, branch.body, inner, found, next)?;
            }
            match data.default {
                Some(body) => free_in(cx, body, bound, found, next),
                None => Ok(()),
            }
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            let inner = telescope(data.telescope, bound, found)?;
            free_in(cx, data.result, inner, found, next)?;
            free_in(cx, data.body, inner.saturating_add(1), found, next)
        }
    }
}

/// A length as a `u32`. A term never has more binders than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}

// ---- subterms --------------------------------------------------------------------

/// Whether `small` is a strict subterm of `big`: equal in structure to a term
/// strictly inside `big`. Both are terms in the same scope.
pub fn strictly_contains(store: &TermStore, big: TermId, small: TermId) -> Result<bool, CoreError> {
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

/// Whether two terms are the same in structure. The shapes a type is made of
/// are compared part by part; the rest only when they are one node.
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
        (Term::Global(a, ..), Term::Global(b, ..)) => a == b,
        (Term::TypeCon(a, ..), Term::TypeCon(b, ..)) => a == b,
        (Term::Ctor(a, ..), Term::Ctor(b, ..)) => a == b,
        (Term::Sort(a, _), Term::Sort(b, _)) => a == b,
        (Term::Integer(t, a), Term::Integer(u, b)) => t == u && a == b,
        (Term::Nat(a), Term::Nat(b)) => store.nat(a) == store.nat(b),
        (Term::Str(a), Term::Str(b)) => store.str_bytes(a) == store.str_bytes(b),
        (Term::Pi(a, x, _), Term::Pi(b, y, _)) | (Term::Lam(a, x), Term::Lam(b, y)) => {
            same_binders(store, a, b, next)? && same_term(store, x, y, next)?
        }
        (Term::TupleTy(a, _), Term::TupleTy(b, _)) => same_binders(store, a, b, next)?,
        (Term::App(f, xs), Term::App(g, ys)) => {
            same_term(store, f, g, next)? && same_terms(store, xs, ys, next)?
        }
        (Term::Tuple(_, xs), Term::Tuple(_, ys)) => same_terms(store, xs, ys, next)?,
        (Term::Proj(x, i, _), Term::Proj(y, j, _)) => i == j && same_term(store, x, y, next)?,
        (Term::Array(t, n), Term::Array(u, m)) => {
            same_term(store, t, u, next)? && same_term(store, n, m, next)?
        }
        // A key is compared by its value form, which is what a call reads.
        (Term::Const(_, x), Term::Const(_, y)) => same_term(store, x, y, next)?,
        _ => false,
    })
}

/// Whether two telescopes have the same binders: the same written mark,
/// the same key and implicit flags, and the same type, as conversion compares
/// them.
fn same_binders(
    store: &TermStore,
    one: lus_term::ids::TelescopeId,
    other: lus_term::ids::TelescopeId,
    rec: u32,
) -> Result<bool, CoreError> {
    let left = store.telescope(one).ok_or(CoreError::BadId)?;
    let right = store.telescope(other).ok_or(CoreError::BadId)?;
    if left.len() != right.len() {
        return Ok(false);
    }
    for (a, b) in left.iter().zip(right.iter()) {
        if a.written != b.written
            || a.key != b.key
            || a.is_implicit() != b.is_implicit()
            || !same_term(store, a.ty, b.ty, rec)?
        {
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
    use lus_core::eval::eval;
    use lus_core::meta::MetaMode;
    use lus_core::region::Region;
    use lus_core::testing::Prelude;
    use lus_core::value::{Env, Spine};
    use lus_term::ids::{Mark, MetaId};
    use lus_term::signature::GlobalKind;
    use lus_term::term::Unfold;

    /// The value, or a test that fails saying what the core said.
    fn ok<T>(result: Result<T, CoreError>) -> T {
        match result {
            Ok(value) => value,
            Err(error) => panic!("the core said: {error}"),
        }
    }

    /// The fixture with `u64`, `List(T)` and `ArrayList(T, xs: List(T))`, and the
    /// terms `u64`, `Natural`, `ArrayList(u64, nil)` and `Words`, an alias of
    /// `ArrayList(u64, nil)`.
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

        // ArrayList = type ArrayList(T: Type)(xs: List(T)) { }; the indices stand under T.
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

    /// `ArrayList(u64, nil)`, with the parameter of `nil` written out.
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
    fn value_of<'r>(cx: &Cx<'r>, term: TermId) -> Value<'r> {
        ok(eval(cx, &Env::empty(), term))
    }

    #[test]
    fn one_type_twice_is_one_key() {
        let region = Region::new();
        let mut f = fixture();
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx(&region);
        let mut keys = TypeKeys::new();
        let first = value_of(&cx, f.u64_ty);
        let second = value_of(&cx, f.u64_ty);
        let a = ok(keys.key(&mut cx, &mut levels, Lvl(0), &first));
        let b = ok(keys.key(&mut cx, &mut levels, Lvl(0), &second));
        assert_eq!(a, b);
        assert_eq!(a.index(), 0);
        assert_eq!(keys.len(), 1);
        assert_eq!(keys.text(&cx, &|name| f.p.b.text(name), a), "u64");
    }

    #[test]
    fn a_type_through_an_alias_is_the_same_key() {
        let region = Region::new();
        let mut f = fixture();
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx(&region);
        let mut keys = TypeKeys::new();
        let written = value_of(&cx, f.vec_nil);
        let aliased = value_of(&cx, f.alias);
        let a = ok(keys.key(&mut cx, &mut levels, Lvl(0), &written));
        let b = ok(keys.key(&mut cx, &mut levels, Lvl(0), &aliased));
        assert_eq!(a, b);
        assert_eq!(keys.len(), 1);
        assert_eq!(keys.text(&cx, &|name| f.p.b.text(name), a), "Vec(u64, nil)");
    }

    #[test]
    fn different_types_are_different_keys_in_the_order_seen() {
        let region = Region::new();
        let mut f = fixture();
        let nat = f.p.nat_ty;
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx(&region);
        let mut keys = TypeKeys::new();
        let nat_value = value_of(&cx, nat);
        let u64_value = value_of(&cx, f.u64_ty);
        let a = ok(keys.key(&mut cx, &mut levels, Lvl(0), &u64_value));
        let b = ok(keys.key(&mut cx, &mut levels, Lvl(0), &nat_value));
        assert_ne!(a, b);
        assert_eq!((a.index(), b.index()), (0, 1));
        assert!(keys.value(b).is_some());
        assert!(keys.term(a).is_some());
        assert_eq!(keys.text(&cx, &|name| f.p.b.text(name), b), "Natural");
    }

    #[test]
    fn a_type_with_a_variable_past_its_scope_is_refused() {
        let region = Region::new();
        let mut f = fixture();
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx(&region);
        let mut keys = TypeKeys::new();
        let free = Value::var(Lvl(0));
        assert_eq!(
            keys.key(&mut cx, &mut levels, Lvl(0), &free).err(),
            Some(CoreError::Malformed)
        );
        assert!(keys.is_empty());
    }

    #[test]
    fn a_type_with_an_unsolved_unknown_is_refused() {
        let region = Region::new();
        let mut f = fixture();
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx(&region);
        let mut keys = TypeKeys::new();
        let sort = value_of(&cx, f.u64_ty);
        let meta: MetaId = cx
            .metas_mut()
            .fresh(sort, MetaMode::Erased, Origin::CHECKER);
        let open = Value::Flex(meta, Spine::new());
        assert_eq!(
            keys.key(&mut cx, &mut levels, Lvl(0), &open).err(),
            Some(CoreError::Malformed)
        );
        assert!(keys.is_empty());
    }

    #[test]
    fn the_variables_of_the_scope_are_one_placeholder() {
        let region = Region::new();
        let mut f = fixture();
        let vec = f.vec;
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx(&region);
        let mut keys = TypeKeys::new();
        let u64_value = value_of(&cx, f.u64_ty);
        // `ArrayList(u64, items)` and `ArrayList(u64, other)`, two variables of a scope of
        // three, and `ArrayList(u64, items)` again in a scope of five.
        let at =
            |level: u32| Value::own_type_con(vec, region.run([u64_value, Value::var(Lvl(level))]));
        let items = ok(keys.key(&mut cx, &mut levels, Lvl(3), &at(1)));
        let other = ok(keys.key(&mut cx, &mut levels, Lvl(3), &at(2)));
        let deeper = ok(keys.key(&mut cx, &mut levels, Lvl(5), &at(4)));
        assert_eq!(items, other);
        assert_eq!(items, deeper);
        let closed = value_of(&cx, f.vec_nil);
        let nil = ok(keys.key(&mut cx, &mut levels, Lvl(3), &closed));
        assert_ne!(items, nil);
        assert_eq!(keys.len(), 2);
        assert_eq!(
            keys.text(&cx, &|name| f.p.b.text(name), items),
            "Vec(u64, #0)"
        );
    }

    #[test]
    fn a_variable_bound_inside_the_type_stays() {
        let region = Region::new();
        let mut f = fixture();
        // `function (x: u64) -> ArrayList(u64, x)` is not `function (x: u64) ->
        // ArrayList(u64, y)` for a `y` of the scope.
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
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx(&region);
        let mut keys = TypeKeys::new();
        let scope = Env::empty().push(&region, Value::var(Lvl(0)));
        let own = ok(eval(&cx, &scope, own));
        let scoped = ok(eval(&cx, &scope, scoped));
        let a = ok(keys.key(&mut cx, &mut levels, Lvl(1), &own));
        let b = ok(keys.key(&mut cx, &mut levels, Lvl(1), &scoped));
        assert_ne!(a, b);
    }

    #[test]
    fn a_list_of_keys_is_larger_place_by_place() {
        let region = Region::new();
        let mut f = fixture();
        let list_head = f.p.b.type_con(f.list);
        let u64_ty = f.u64_ty;
        let list_u64 = f.p.b.app(list_head, &[u64_ty]);
        let nat = f.p.nat_ty;
        let mut levels = f.p.b.level_graph();
        let mut cx = f.p.b.take_cx(&region);
        let mut keys = TypeKeys::new();
        let mut key = |term| {
            let value = value_of(&cx, term);
            ok(keys.key(&mut cx, &mut levels, Lvl(0), &value))
        };
        let word = Some(key(u64_ty));
        let list = Some(key(list_u64));
        let number = Some(key(nat));
        let larger =
            |new: &[Option<TypeKey>], old: &[Option<TypeKey>]| ok(keys.larger(&cx, new, old));
        assert!(larger(&[list], &[word]));
        assert!(!larger(&[word], &[list]));
        assert!(!larger(&[word], &[word]));
        assert!(larger(&[list, number], &[word, number]));
        // A swap is not larger, and neither is growth at one place with a
        // change at another.
        assert!(!larger(&[number, word], &[word, number]));
        assert!(!larger(&[list, number], &[word, word]));
        assert!(larger(&[list, None], &[word, number]));
    }

    #[test]
    fn the_variables_of_a_term_are_found_past_its_binders() {
        let region = Region::new();
        let mut f = fixture();
        // Under three variables: `function (x: u64) -> ArrayList(#1, x)`, where
        // `#1` is the variable at level 1 of the scope.
        let u64_ty = f.u64_ty;
        let x = f.p.b.binder(Mark::Many, "x", u64_ty);
        let vec_head = f.p.b.type_con(f.vec);
        let outer = f.p.b.var(2);
        let bound = f.p.b.var(0);
        let body = f.p.b.app(vec_head, &[outer, bound]);
        let term = f.p.b.pi(&[x], body);
        let cx = f.p.b.take_cx(&region);
        assert_eq!(free_levels(&cx, term, Lvl(3)), Ok(vec![Lvl(1)]));
        assert_eq!(free_levels(&cx, u64_ty, Lvl(3)), Ok(vec![]));
    }

    #[test]
    fn the_variables_of_an_array_type_are_found_in_its_length() {
        let region = Region::new();
        let mut f = fixture();
        // Under three variables `n`, `p` and `i`: `Array(u64, n)`.
        let u64_ty = f.u64_ty;
        let n = f.p.b.var(2);
        let array = f.p.b.array(u64_ty, n);
        let cx = f.p.b.take_cx(&region);
        assert_eq!(free_levels(&cx, array, Lvl(3)), Ok(vec![Lvl(0)]));
    }

    #[test]
    fn an_array_contains_its_element() {
        let region = Region::new();
        let mut f = fixture();
        let u64_ty = f.u64_ty;
        let list_head = f.p.b.type_con(f.list);
        let list = f.p.b.app(list_head, &[u64_ty]);
        let two = f.p.b.nat_lit(2);
        let array = f.p.b.array(list, two);
        let cx = f.p.b.take_cx(&region);
        let store = cx.store();
        assert_eq!(strictly_contains(store, array, list), Ok(true));
        assert_eq!(strictly_contains(store, list, array), Ok(false));
    }

    #[test]
    fn a_literal_of_an_integer_type_is_the_same_at_one_type_and_one_number() {
        let region = Region::new();
        use lus_term::integer::{IntegerType, Sign, Width};
        let mut f = fixture();
        let byte = IntegerType {
            sign: Sign::Unsigned,
            width: Width::W8,
        };
        let signed = IntegerType {
            sign: Sign::Signed,
            width: Width::W8,
        };
        // `ArrayList(3)` holds another `3` of `u8`, and no `3` of `i8` and no `4`.
        let inside = f.p.b.add(Term::Integer(byte, 3));
        let head = f.p.b.type_con(f.vec);
        let big = f.p.b.app(head, &[inside]);
        let same = f.p.b.add(Term::Integer(byte, 3));
        let other_type = f.p.b.add(Term::Integer(signed, 3));
        let other_number = f.p.b.add(Term::Integer(byte, 4));
        let cx = f.p.b.take_cx(&region);
        let store = cx.store();
        assert_eq!(strictly_contains(store, big, same), Ok(true));
        assert_eq!(strictly_contains(store, big, other_type), Ok(false));
        assert_eq!(strictly_contains(store, big, other_number), Ok(false));
    }

    #[test]
    fn a_key_of_another_table_has_nothing() {
        let region = Region::new();
        let keys = TypeKeys::new();
        let cx = Cx::empty(&region);
        assert!(keys.value(TypeKey(3)).is_none());
        assert_eq!(keys.text(&cx, &|_| String::new(), TypeKey(3)), "?");
    }
}
